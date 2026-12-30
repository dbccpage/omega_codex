import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.SelfProduct
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Valuations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} (S : Square X)

structure IsGauss (η : ValuationSubring X.Ω) (V : ValuationSubring S.Ω) : Prop where
  isPlace : IsPlace X.k η
  left_mem : ∀ a, S.left a ∈ V ↔ a ∈ η
  right_mem : ∀ a, S.right a ∈ V

theorem exists_isGauss {η : ValuationSubring X.Ω} (hη : IsPlace X.k η) : ∃ V, S.IsGauss η V := by
  obtain ⟨t, ht⟩ : ∃ t, t ∉ η := not_forall.1 fun h => hη.ne (top_unique fun t _ => h t)
  have tr : Transcendental X.k t := mt hη.mem_of_isAlgebraic ht
  obtain ⟨V, hV, htV⟩ := Gauss.exists_pole (t := S.left t) S.right fun ⟨b, e⟩ =>
    tr (S.independent t b e.symm)
  have : Normal X.k⟮t⟯ X.Ω :=
    { toIsAlgebraic := X.isCurve.isAlgebraic_adjoin tr, splits' := fun _ => IsAlgClosed.splits _ }
  obtain ⟨δ, hδ⟩ := exists_conj (F := X.k⟮t⟯) (w := η) (w' := V.comap S.left) fun a =>
    Gauss.mem_iff_of_pole hη.mem (fun c => by
      rw [ValuationSubring.mem_comap, S.agree _ (isAlgebraic_algebraMap c)]
      exact hV _) ht htV a.2
  obtain ⟨g, h₁, h₂⟩ := S.exists_ringEquiv (δ.restrictScalars X.k) _ fun _ _ => rfl
  exact ⟨V.comap (g : S.Ω →+* S.Ω), hη, fun a => by simpa [h₁] using hδ a, fun a => by simp [h₂, hV]⟩

def bothFactors : IntermediateField S.F S.Ω :=
  (Subfield.closure (Set.range S.left ∪ Set.range S.right)).toIntermediateField fun a =>
    Subfield.closure_mono
      (Set.union_subset_union (Set.image_subset_range _ _) (Set.image_subset_range _ _))
      (S.range.le ⟨a, rfl⟩)

def HasLeadingTerm (η : ValuationSubring X.Ω) (f : S.Ω) : Prop :=
  ∃ a b u, b ≠ 0 ∧ f = S.left a * u ∧ ∀ V, S.IsGauss η V → V.valuation (u - S.right b) < 1

variable {S} {η : ValuationSubring X.Ω} {V V' : ValuationSubring S.Ω} {g g' : S.Galois}

theorem IsGauss.valuation_left_lt (hV : S.IsGauss η V) {a : X.Ω} (ha : a ∈ η.nonunits) :
    V.valuation (S.left a) < 1 := by
  rwa [← V.mem_nonunits_iff, V.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀, hV.left_mem,
    ← η.mem_nonunits_iff_or]

theorem IsGauss.valuation_mul_right_lt (hV : S.IsGauss η V) {f : S.Ω} (hf : V.valuation f < 1)
    (b : X.Ω) : V.valuation (f * S.right b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (hV.right_mem b))).trans_lt hf

theorem IsGauss.valuation_eq_one_of_residue (hV : S.IsGauss η V) {u : S.Ω} {b : X.Ω} (hb : b ≠ 0)
    (h : V.valuation (u - S.right b) < 1) : V.valuation u = 1 := by
  rw [← Tame.valuation_eq_one S.right hV.right_mem hb] at h ⊢
  exact V.valuation.map_eq_of_sub_lt h

theorem hasLeadingTerm_sum (hη : IsPlace X.k η) (s : Finset X.Ω) (a : X.Ω → X.Ω) :
    S.HasLeadingTerm η (∑ b ∈ s, S.left (a b) * S.right b) := by
  classical
  induction s using Finset.strongInduction generalizing a with | H s ih
  by_cases! h0 : ∀ b ∈ s, a b = 0
  · exact ⟨0, 1, 1, one_ne_zero, by simp +contextual [h0], by simp⟩
  obtain ⟨i, hi, hi0⟩ := h0
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun b => η.valuation (a b)) ⟨i, hi⟩
  have hj0 : a j ≠ 0 := fun h => by simpa [h, hi0] using hmax i hi
  choose! c hc hac using fun b hb => exists_value (f := a b / a j) hη <|
    (η.valuation_le_one_iff _).1 <| (map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (hmax b hb) zero_le)
  have split : ∑ b ∈ s, S.left (a b) * S.right b = S.left (a j) *
      (∑ b ∈ s, S.left (a b / a j - c b) * S.right b + S.right (∑ b ∈ s, c b * b)) := by
    rw [map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_mul, ← S.agree _ (hc b hb), ← add_mul, ← map_add, sub_add_cancel, ← mul_assoc,
      ← map_mul, mul_div_cancel₀ _ hj0]
  by_cases hres : ∑ b ∈ s, c b * b = 0
  · have hcj : c j = 1 := value_unique hη (hc j hj) isAlgebraic_one (hac j hj) (by simp [hj0])
    obtain ⟨a', b, u, hb, e, hu⟩ := ih _ (s.erase_ssubset hj) fun b => a b / a j - c b
    rw [s.sum_erase (by simp [hcj, hj0])] at e
    exact ⟨a j * a', b, u, hb, by rw [split, hres, e, map_zero, add_zero, map_mul, mul_assoc], hu⟩
  refine ⟨_, _, _, hres, split, fun V hV => ?_⟩
  rw [add_sub_cancel_right]
  exact V.valuation.map_sum_lt one_ne_zero fun b hb =>
    hV.valuation_mul_right_lt (hV.valuation_left_lt (hac b hb)) b

theorem hasLeadingTerm_of_mem (hη : IsPlace X.k η) {f : S.Ω} (hf : f ∈ S.bothFactors) :
    S.HasLeadingTerm η f := by
  have key (x) (hx : x ∈ Subring.closure (Set.range S.left ∪ Set.range S.right)) :
      S.HasLeadingTerm η x := by
    let := S.left.toAlgebra
    have hx : x ∈ Subalgebra.toSubmodule (Algebra.adjoin X.Ω (Set.range S.right)) :=
      Algebra.mem_adjoin_iff.2 hx
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at hx
    obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := S.right)).1 hx
    exact hasLeadingTerm_sum hη a.support a
  obtain ⟨x, hx, y, hy, rfl⟩ := Subfield.mem_closure_iff.1 hf
  obtain ⟨a, b, u, hb, rfl, hu⟩ := key x hx
  obtain ⟨a', b', u', hb', rfl, hu'⟩ := key y hy
  refine ⟨a / a', b / b', u / u', div_ne_zero hb hb', by rw [map_div₀, mul_div_mul_comm], fun V hV => ?_⟩
  have h1 := hV.valuation_eq_one_of_residue hb' (hu' V hV)
  have h0 : u' ≠ 0 := fun h => by simp [h] at h1
  have : u / u' - S.right (b / b') = (u - S.right b - (u' - S.right b') * S.right (b / b')) / u' := by
    have := (map_ne_zero S.right).2 hb'
    rw [map_div₀]
    field_simp
    ring
  rw [this, map_div₀, h1, div_one]
  exact V.valuation.map_sub_lt (hu V hV) (hV.valuation_mul_right_lt (hu' V hV) _)

theorem exists_forall_valuation_eq (hη : IsPlace X.k η) {f : S.Ω} (hf : f ∈ S.bothFactors) :
    ∃ a, ∀ V, S.IsGauss η V → V.valuation f = V.valuation (S.left a) := by
  obtain ⟨a, b, u, hb, rfl, hu⟩ := hasLeadingTerm_of_mem hη hf
  exact ⟨a, fun V hV => by rw [map_mul, hV.valuation_eq_one_of_residue hb (hu V hV), mul_one]⟩

namespace IsGauss
variable (hV : S.IsGauss η V)
include hV

theorem smul (g : S.Galois) : S.IsGauss (S.fst g • η) (g • V) where
  isPlace := (isPlace_smul_iff _).2 hV.isPlace
  left_mem := (S.fst g).surjective.forall.2 fun a => by
    rw [left_fst, Tame.smul_eq_iff.1 rfl, apply_mem_smul, hV.left_mem]
  right_mem := (S.snd g).surjective.forall.2 fun a => by
    rw [right_snd, Tame.smul_eq_iff.1 rfl]
    exact hV.right_mem a

theorem fst_smul (h : g • V = V) : S.fst g • η = η :=
  SetLike.ext fun a => by rw [← (hV.smul g).left_mem, h, hV.left_mem]

theorem exists_valuation_eq_left (f : S.Ω) : ∃ a, V.valuation f = V.valuation (S.left a) := by
  obtain ⟨n, c, hn, hc⟩ := Gauss.exists_valuation_pow_eq V (Algebra.IsAlgebraic.isAlgebraic (R := S.F) f)
  obtain ⟨a, ha⟩ := exists_forall_valuation_eq hV.isPlace (S.bothFactors.algebraMap_mem c)
  obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  rw [ha V hV, map_pow, map_pow] at hc
  exact ⟨a, (pow_left_inj₀ zero_le zero_le hn.ne').1 hc⟩

theorem exists_residue {f : S.Ω} (hf : f ∈ V) : ∃ a, f - S.right a ∈ V.nonunits := by
  refine Gauss.exists_residue_of_isAlgebraic (K := S.F) S.right hV.right_mem (fun x hx => ?_)
    (Algebra.IsAlgebraic.isAlgebraic f) hf
  obtain ⟨a, b, u, hb, e, hu⟩ := hasLeadingTerm_of_mem hV.isPlace (S.bothFactors.algebraMap_mem x)
  have h1 := hV.valuation_eq_one_of_residue hb (hu V hV)
  rw [← V.valuation_le_one_iff, e, map_mul, h1, mul_one, V.valuation_le_one_iff, hV.left_mem] at hx
  obtain ⟨c, hc, hac⟩ := exists_value hV.isPlace hx
  have : S.left a * u - S.right (c * b) = S.left (a - c) * u + (u - S.right b) * S.right c := by
    rw [map_mul, map_sub, S.agree c hc]
    ring
  refine ⟨c * b, ?_⟩
  rw [e, this]
  refine V.valuation.map_add_lt ?_ (hV.valuation_mul_right_lt (hu V hV) c)
  rw [map_mul, h1, mul_one]
  exact hV.valuation_left_lt hac

theorem exists_smul_eq (hV' : S.IsGauss η V') : ∃ g, S.fst g = 1 ∧ S.snd g = 1 ∧ g • V = V' := by
  obtain ⟨g, hg⟩ := exists_conj (F := S.bothFactors) (w := V) (w' := V') fun f => by
    obtain ⟨a, ha⟩ := exists_forall_valuation_eq hV.isPlace f.2
    have key {V} (hV : S.IsGauss η V) : f.1 ∈ V ↔ a ∈ η := by
      rw [← V.valuation_le_one_iff, ha V hV, V.valuation_le_one_iff, hV.left_mem]
    exact (key hV).trans (key hV').symm
  refine ⟨g.restrictScalars S.F, AlgEquiv.ext fun a => S.left.injective ?_,
    AlgEquiv.ext fun a => S.right.injective ?_, Tame.smul_eq_iff.2 hg⟩
  · exact (S.left_fst _ a).trans (g.commutes ⟨_, Subfield.subset_closure (.inl ⟨a, rfl⟩)⟩)
  · exact (S.right_snd _ a).trans (g.commutes ⟨_, Subfield.subset_closure (.inr ⟨a, rfl⟩)⟩)

theorem exists_lift {δ γ : X.Galois} (hδ : δ • η = η) (h : ∀ a, IsAlgebraic X.k a → γ a = δ a) :
    ∃ g : S.Galois, g • V = V ∧ S.fst g = δ ∧ S.snd g = γ := by
  obtain ⟨g, rfl, rfl⟩ := S.exists_fst_snd δ γ h
  obtain ⟨g', h₁, h₂, e⟩ := (hV.smul g).exists_smul_eq (hδ.symm ▸ hV)
  exact ⟨g' * g, by rw [mul_smul, e], by rw [map_mul, h₁, one_mul], by rw [map_mul, h₂, one_mul]⟩

theorem inertial_iff : Inertial V g ↔ g • V = V ∧ S.snd g = 1 := by
  rw [Inertial, ← Tame.smul_eq_iff]
  refine and_congr_right fun hg => ⟨fun h => AlgEquiv.ext fun a => ?_, fun h f hf => ?_⟩
  · have := V.mem_nonunits_iff.1 (h _ (hV.right_mem a))
    rw [← right_snd, ← map_sub] at this
    exact by_contra fun hne => this.ne (Tame.valuation_eq_one _ hV.right_mem (sub_ne_zero.2 hne))
  · obtain ⟨a, ha⟩ := hV.exists_residue hf
    have := V.valuation.map_sub_lt ((valuation_apply hg _).trans_lt ha) ha
    rwa [map_sub g, ← right_snd, h, AlgEquiv.one_apply, sub_sub_sub_cancel_right] at this

theorem eq_of_fst_snd (h : g • V = V) (h' : g' • V = V) (h₁ : S.fst g = S.fst g')
    (h₂ : S.snd g = S.snd g') : g = g' := by
  obtain ⟨σ, rfl⟩ := mul_right_surjective g g'
  rw [map_mul, right_eq_mul] at h₁ h₂
  rw [mul_smul, h] at h'
  refine right_eq_mul.2 <| eq_one_of_wild (w := V) (fun q => by simpa using hV.right_mem q) fun f hf => ?_
  obtain ⟨a, ha⟩ := hV.exists_valuation_eq_left f
  have ha0 : S.left a ≠ 0 := fun h => by simp [h, hf] at ha
  have := (hV.inertial_iff.2 ⟨h', h₂⟩).2 (f / S.left a) <| by
    rw [← V.valuation_le_one_iff, map_div₀, ha]
    exact div_self_le_one _
  rwa [map_div₀, ← left_fst, h₁, AlgEquiv.one_apply, ← sub_div, V.mem_nonunits_iff, map_div₀, ← ha,
    ← map_div₀, sub_div, div_self hf] at this

theorem isInducing_fst_snd :
    Topology.IsInducing fun g : MulAction.stabilizer S.Galois V => (S.fst g, S.snd g) :=
  have : CompactSpace (MulAction.stabilizer S.Galois V) :=
    isCompact_iff_compactSpace.1 (isClosed_decomposition V).isCompact
  (((S.continuous_fst.prodMk S.continuous_snd).comp continuous_subtype_val).isClosedEmbedding
    fun (g g' : MulAction.stabilizer S.Galois V) e => Subtype.ext <|
      hV.eq_of_fst_snd g.2 g'.2 (congrArg Prod.fst e) (congrArg Prod.snd e)).isInducing

theorem exists_section : ∃ s : X.geometric.fixingSubgroup →* S.Galois, Continuous s ∧
    ∀ γ, s γ • V = V ∧ S.fst (s γ) = 1 ∧ S.snd (s γ) = γ := by
  choose s h h₁ h₂ using fun γ : X.geometric.fixingSubgroup =>
    hV.exists_lift (one_smul _ η) (mem_fixingSubgroup_geometric.1 γ.2)
  have hs : Continuous fun γ => (⟨s γ, h γ⟩ : MulAction.stabilizer S.Galois V) := by
    simp only [hV.isInducing_fst_snd.continuous_iff, Function.comp_def, h₁, h₂]
    fun_prop
  exact ⟨.mk' s fun γ γ' => hV.eq_of_fst_snd (h _) (by rw [mul_smul, h, h]) (by simp [h₁])
    (by simp [h₂]), hs.subtype_val, fun γ => ⟨h γ, h₁ γ, h₂ γ⟩⟩

theorem isProElement {l : ℕ} (h : g • V = V) (h₁ : IsProElement l (S.fst g))
    (h₂ : IsProElement l (S.snd g)) : IsProElement l g := by
  have : IsProElement l (⟨g, h⟩ : MulAction.stabilizer S.Galois V) :=
    hV.isInducing_fst_snd.tendsto_nhds_iff.2 <| by
      simpa [Function.comp_def] using Filter.Tendsto.prodMk_nhds h₁ h₂
  exact tendsto_subtype_rng.1 this

end IsGauss

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
