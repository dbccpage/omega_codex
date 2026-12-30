import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.RegularDifferentials
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.CompletionGoodReduction
open scoped IntermediateField TensorProduct
open Polynomial KaehlerDifferential

theorem exists_denominator {F E : Type} [Field F] [Field E] [Algebra F E] (v : ValuationSubring F) (w : ValuationSubring E)
    {x : E} (hx : x ∈ w) (ha : IsAlgebraic F x) : ∃ s ∉ w.nonunits,
      ∀ V : ValuationSubring E, (∀ a ∈ v, algebraMap F E a ∈ V) → s ∈ V ∧ s * x ∈ V := by
  obtain ⟨q, hq, hqx⟩ := ha
  obtain ⟨j, hj, hmax⟩ := q.support.exists_max_image (fun i => v.valuation (q.coeff i)) (support_nonempty.2 hq)
  have h0 : q.coeff j ≠ 0 := mem_support_iff.1 hj
  let p := C (q.coeff j)⁻¹ * q
  have hp (i) : p.coeff i ∈ v := by
    rw [coeff_C_mul, ← v.valuation_le_one_iff, map_mul, map_inv₀]
    refine inv_mul_le_one_of_le₀ ?_ zero_le
    by_cases hi : i ∈ q.support
    · exact hmax i hi
    · simp [notMem_support_iff.1 hi]
  have hc (n i) : (divX^[n] p).coeff i = p.coeff (i + n) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', coeff_divX, ih, add_assoc, add_comm 1]
  let s (n : ℕ) : E := aeval x (divX^[n] p)
  have s0 : s 0 = 0 := by simp [s, p, hqx]
  have hs (n) : s (n + 1) * x = s n - algebraMap F E (p.coeff n) := by
    have := congrArg (aeval x) (divX_mul_X_add (divX^[n] p))
    rw [map_add, map_mul, aeval_X, aeval_C, hc, zero_add] at this
    simp only [s, Function.iterate_succ_apply', ← this, add_sub_cancel_right]
  have hV (V : ValuationSubring E) (h : ∀ a ∈ v, algebraMap F E a ∈ V) (n) : s n ∈ V := by
    by_cases hx : x ∈ V
    · simp only [s, aeval_eq_sum_range, Algebra.smul_def, hc]
      exact sum_mem fun i _ => mul_mem (h _ (hp _)) (pow_mem hx _)
    · induction n with
      | zero => exact s0 ▸ V.zero_mem
      | succ n ih =>
        rw [(eq_mul_inv_iff_mul_eq₀ (by rintro rfl; exact hx V.zero_mem)).2 (hs n)]
        exact mul_mem (sub_mem ih (h _ (hp _))) ((V.mem_or_inv_mem x).resolve_left hx)
  obtain ⟨n, hn⟩ : ∃ n, s n ∉ w.nonunits := by
    by_contra! h
    have h1 : s (j + 1) * x ∈ w.nonunits := by
      rw [w.mem_nonunits_iff, map_mul]
      exact (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 hx)).trans_lt (w.mem_nonunits_iff.1 (h _))
    have := sub_mem (h j) h1
    rw [hs, sub_sub_cancel, coeff_C_mul, inv_mul_cancel₀ h0, w.mem_nonunits_iff] at this
    simp at this
  refine ⟨s n, hn, fun V h => ⟨hV V h n, ?_⟩⟩
  cases n with
  | zero => rw [s0, zero_mul]; exact V.zero_mem
  | succ n => exact hs n ▸ sub_mem (hV V h n) (h _ (hp _))

variable {κ₀ Φ₀ κ Φ : Type} [Field κ₀] [Field Φ₀] [Field κ] [Field Φ] [Algebra κ₀ Φ₀] [Algebra κ₀ κ] [Algebra κ Φ] [Algebra Φ₀ Φ]
  [Algebra κ₀ Φ] [IsScalarTower κ₀ Φ₀ Φ] [IsScalarTower κ₀ κ Φ] [Algebra.IsSeparable κ₀ κ]

variable (κ₀ Φ) in
theorem exists_primitive (s : Finset κ) : ∃ e : κ, ∀ c ∈ s, algebraMap κ Φ c ∈ κ₀⟮algebraMap κ Φ e⟯ := by
  let L := IntermediateField.adjoin κ₀ (s : Set κ)
  have : FiniteDimensional κ₀ L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨e, he⟩ := Field.exists_primitive_element κ₀ L
  refine ⟨e, fun c hc => ?_⟩
  have h := IntermediateField.adjoin_map κ₀ {e} ((IsScalarTower.toAlgHom κ₀ κ Φ).comp L.val)
  rw [he, Set.image_singleton] at h
  exact h.le ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, trivial, rfl⟩

variable (κ₀) in
theorem isSeparable_const (e : κ) : IsSeparable κ₀ (algebraMap κ Φ e) :=
  (Algebra.IsSeparable.isSeparable κ₀ e).map (IsScalarTower.toAlgHom κ₀ κ Φ) (RingHom.injective _)

variable (top : IntermediateField.adjoin Φ₀ (Set.range (algebraMap κ Φ)) = ⊤)
include top

variable (κ₀) in
include κ₀ in
theorem exists_mem_adjoin (z : Φ) : ∃ e : κ, z ∈ Φ₀⟮algebraMap κ Φ e⟯ := by
  classical
  obtain ⟨T, hT, hz⟩ := IntermediateField.exists_finset_of_mem_adjoin (top.ge (IntermediateField.mem_top (x := z)))
  rw [← Set.image_univ] at hT
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 hT
  obtain ⟨e, he⟩ := exists_primitive κ₀ Φ s
  refine ⟨e, IntermediateField.adjoin_le_iff.2 (fun x hx => ?_) hz⟩
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  have : κ₀⟮algebraMap κ Φ e⟯ ≤ Φ₀⟮algebraMap κ Φ e⟯.restrictScalars κ₀ :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self Φ₀ _)
  exact this (he c hc)

theorem isPushout (hc : ∀ a : Φ₀, IsAlgebraic κ₀ a → a ∈ (algebraMap κ₀ Φ₀).range) : Algebra.IsPushout κ₀ κ Φ₀ Φ := by
  classical
  have H : ConstantExtensionPlaces.IsLinearlyDisjointIn κ₀ Φ₀ κ Φ := fun ι b hb => linearIndependent_iff'.2 fun s g hg i hi => by
    obtain ⟨e, he⟩ := exists_primitive κ₀ Φ (s.image g)
    have h := (ConstantExtensionPlaces.linearDisjoint_adjoin_simple₂ hc (isSeparable_const κ₀ (Φ := Φ) e).isIntegral).linearIndependent_right' hb
    have := linearIndependent_iff'.1 h s (fun i => if hi : i ∈ s then ⟨_, he _ (Finset.mem_image_of_mem g hi)⟩ else 0)
      (hg ▸ Finset.sum_congr rfl fun i hi => by rw [dite_eq_left hi, Algebra.smul_def (g i)]; rfl) i hi
    rw [dite_eq_left hi] at this
    exact (map_eq_zero _).1 (congrArg Subtype.val this)
  refine ⟨.of_equiv (.ofBijective (ConstantExtensionPlaces.mu κ₀ Φ₀ κ Φ).toLinearMap ⟨H.injective, fun z => ?_⟩) fun a =>
    (ConstantExtensionPlaces.mu_tmul κ₀ Φ₀ κ Φ 1 a).trans (by simp)⟩
  obtain ⟨e, he⟩ := exists_mem_adjoin κ₀ top z
  have h : z ∈ Algebra.adjoin Φ₀ {algebraMap κ Φ e} := (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((isSeparable_const κ₀ e).isIntegral.tower_top (A := Φ₀)).isAlgebraic).le he
  change z ∈ (ConstantExtensionPlaces.mu κ₀ Φ₀ κ Φ).range
  clear he
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ Subalgebra.algebraMap_mem _ e
  | algebraMap a => exact ⟨1 ⊗ₜ a, by simp⟩
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

theorem mem_adjoin {v : ValuationSubring Φ₀} (hv : IsPlace κ₀ v) {z : Φ}
    (hz : ∀ V : ValuationSubring Φ, (∀ a ∈ v, algebraMap Φ₀ Φ a ∈ V) → z ∈ V) : z ∈ Algebra.adjoin κ (algebraMap Φ₀ Φ '' v) := by
  have hi : IsIntegral v z := by
    let A := Subring.closure (Set.range (algebraMap v Φ))
    have h : IsIntegral A z := iInf_valuationSubring_superset.le (Subring.mem_iInf.2 fun V => hz V.1 fun a ha => V.2 ⟨⟨a, ha⟩, rfl⟩)
    let : Algebra v A := ((algebraMap v Φ).codRestrict A fun a => Subring.subset_closure ⟨a, rfl⟩).toAlgebra
    have : IsScalarTower v A Φ := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsIntegral v A := Algebra.isIntegral_of_surjective fun a => by
      obtain ⟨b, hb⟩ := (Subring.closure_le (t := (algebraMap v Φ).range)).2 le_rfl a.2
      exact ⟨b, Subtype.ext hb⟩
    exact isIntegral_trans z h
  obtain ⟨e, he⟩ := exists_mem_adjoin κ₀ top z
  have hs := isSeparable_const κ₀ (Φ := Φ) e
  set β := algebraMap κ Φ e
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable Φ₀ Φ).2 (hs.tower_top Φ₀)
  let B := IntermediateField.adjoin.powerBasis (hs.isIntegral.tower_top (A := Φ₀))
  have := B.finite
  have hg : IsIntegral κ₀ B.gen := (isIntegral_algHom_iff (Φ₀⟮β⟯.val.restrictScalars κ₀) Subtype.val_injective).1 hs.isIntegral
  let : Algebra κ₀ v := ((algebraMap κ₀ Φ₀).codRestrict v hv.mem).toAlgebra
  have : IsScalarTower κ₀ v Φ₀⟮β⟯ := .of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply κ₀ Φ₀ _ a
  have h := Algebra.discr_mul_isIntegral_mem_adjoin Φ₀ (R := v) (B := B) hg.tower_top (z := ⟨z, he⟩)
    ((isIntegral_algHom_iff (Φ₀⟮β⟯.val.restrictScalars v) Subtype.val_injective).1 hi)
  have hd : IsIntegral κ₀ (Algebra.discr Φ₀ B.basis) := Algebra.discr_isIntegral Φ₀ fun i => by
    rw [B.basis_eq_pow]; exact hg.pow _
  have h1 (y : Φ₀⟮β⟯) (hy : y ∈ Algebra.adjoin v {B.gen}) : y.1 ∈ Algebra.adjoin κ (algebraMap Φ₀ Φ '' v) := by
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hx ▸ Subalgebra.algebraMap_mem _ e
    | algebraMap a => exact Algebra.subset_adjoin ⟨a, a.2, rfl⟩
    | add _ _ _ _ h h' => exact add_mem h h'
    | mul _ _ _ _ h h' => exact mul_mem h h'
  have := mul_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (hv.mem_of_isAlgebraic hd.isAlgebraic.inv))) (h1 _ h)
  rwa [IntermediateField.coe_smul, ← Algebra.smul_def, inv_smul_smul₀ (Algebra.discr_not_zero_of_basis Φ₀ B.basis)] at this

theorem mem_span {v : ValuationSubring Φ₀} (hv : IsPlace κ₀ v) {ω : Ω[Φ⁄κ]} (hω : ω ∈ regular κ Φ) :
    ω ∈ Submodule.span κ (KaehlerDifferential.map κ₀ κ Φ₀ Φ '' {η | ∃ a ∈ v, ∃ b ∈ v, η = a • D κ₀ Φ₀ b}) := by
  set M := Submodule.span κ (KaehlerDifferential.map κ₀ κ Φ₀ Φ '' {η | ∃ a ∈ v, ∃ b ∈ v, η = a • D κ₀ Φ₀ b})
  let R := Algebra.adjoin κ (algebraMap Φ₀ Φ '' v)
  have hm (r) (hr : r ∈ R) : ∀ η ∈ M, r • η ∈ M := by
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      intro η hη
      induction hη using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := h
        exact Submodule.subset_span ⟨_, ⟨c * a, mul_mem hc ha, b, hb, rfl⟩, by rw [mul_smul, map_smul, algebraMap_smul]⟩
      | zero => simp
      | add _ _ _ _ h h' => rw [smul_add]; exact add_mem h h'
      | smul a _ _ h => rw [smul_comm]; exact M.smul_mem a h
    | algebraMap a => exact fun η hη => by rw [algebraMap_smul]; exact M.smul_mem a hη
    | add _ _ _ _ h h' => exact fun η hη => by rw [add_smul]; exact add_mem (h η hη) (h' η hη)
    | mul _ _ _ _ h h' => exact fun η hη => by rw [mul_smul]; exact h _ (h' η hη)
  have hD (r) (hr : r ∈ R) : D κ Φ r ∈ M := by
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, ⟨1, one_mem _, c, hc, rfl⟩, by rw [one_smul, map_D]⟩
    | algebraMap a => simp
    | add _ _ _ _ h h' => exact map_add (D κ Φ) _ _ ▸ add_mem h h'
    | mul _ _ hx hy h h' => rw [Derivation.leibniz]; exact add_mem (hm _ hx _ h') (hm _ hy _ h)
  let I : Ideal R.toSubring :=
    { carrier := {r | r.1 • ω ∈ M}
      add_mem' h h' := by simpa [add_smul] using add_mem h h'
      zero_mem' := by simp
      smul_mem' r _ h := by simpa [mul_smul] using hm _ r.2 _ h }
  by_contra hn
  obtain ⟨w, hw, hI⟩ := I.image_subset_nonunits_valuationSubring fun h => hn (by simpa [I] using (Ideal.eq_top_iff_one I).1 h)
  have h1 : ω ∈ Submodule.span κ {ω | ∃ a ∈ w, ∃ b ∈ w, ω = a • D κ Φ b} := by
    by_cases h : w = ⊤
    · subst h
      obtain ⟨x, rfl⟩ := tensorProductTo_surjective κ Φ ω
      clear_value I
      clear hω hn
      induction x with
      | tmul a b => exact Submodule.subset_span ⟨a, trivial, b, trivial, Derivation.tensorProductTo_tmul ..⟩
      | add _ _ h h' => exact map_add (D κ Φ).tensorProductTo _ _ ▸ add_mem h h'
    · exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hω w) ⟨h, fun a => hw (R.algebraMap_mem a)⟩
  have hden (x) (hx : x ∈ w) : ∃ s ∈ R, ¬ w.valuation s < 1 ∧ s * x ∈ R := by
    obtain ⟨e, he⟩ := exists_mem_adjoin κ₀ top x
    have := IntermediateField.isAlgebraic_adjoin_simple ((isSeparable_const κ₀ (Φ := Φ) e).isIntegral.tower_top (A := Φ₀))
    obtain ⟨s, hs, h⟩ := exists_denominator v w hx ((this.isAlgebraic ⟨x, he⟩).algHom (IntermediateField.val _))
    exact ⟨s, mem_adjoin top hv fun V hV => (h V hV).1, mt w.mem_nonunits_iff.2 hs, mem_adjoin top hv fun V hV => (h V hV).2⟩
  have hu {s u : Φ} (hs : ¬ w.valuation s < 1) (hu : ¬ w.valuation u < 1) : ¬ w.valuation (s * u) < 1 := by
    rw [map_mul]; exact not_lt.2 (one_le_mul (not_lt.1 hs) (not_lt.1 hu))
  have h2 (η) (hη : η ∈ Submodule.span κ {ω | ∃ a ∈ w, ∃ b ∈ w, ω = a • D κ Φ b}) : ∃ s ∈ R, ¬ w.valuation s < 1 ∧ s • η ∈ M := by
    induction hη using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      obtain ⟨s, hs, hs', hsa⟩ := hden a ha
      obtain ⟨u, hu₁, hu', hub⟩ := hden b hb
      refine ⟨s * (u * u), mul_mem hs (mul_mem hu₁ hu₁), hu hs' (hu hu' hu'), ?_⟩
      convert hm _ hsa _ (sub_mem (hm _ hu₁ _ (hD _ hub)) (hm _ hub _ (hD _ hu₁))) using 1
      rw [Derivation.leibniz]; module
    | zero => exact ⟨1, one_mem _, by simp, by simp⟩
    | add x y _ _ h h' =>
      obtain ⟨s, hs, hs', h⟩ := h
      obtain ⟨u, hu₁, hu', h'⟩ := h'
      refine ⟨s * u, mul_mem hs hu₁, hu hs' hu', ?_⟩
      convert add_mem (hm _ hu₁ _ h) (hm _ hs _ h') using 1
      module
    | smul a _ _ h =>
      obtain ⟨s, hs, hs', h⟩ := h
      exact ⟨s, hs, hs', by rw [smul_comm]; exact M.smul_mem a h⟩
  obtain ⟨s, hs, hs', h⟩ := h2 ω h1
  exact hs' (w.mem_nonunits_iff.1 (hI ⟨⟨s, hs⟩, h, rfl⟩))

omit top in
theorem genus_le_of_isSeparable (hc : ∀ a : Φ₀, IsAlgebraic κ₀ a → a ∈ (algebraMap κ₀ Φ₀).range)
    (top : IntermediateField.adjoin Φ₀ (Set.range (algebraMap κ Φ)) = ⊤) : genus κ Φ ≤ genus κ₀ Φ₀ := by
  classical
  have := isPushout top hc
  let c := Module.Basis.ofVectorSpace κ₀ κ
  let e := tensorKaehlerEquivBase κ₀ κ Φ₀ Φ
  let b := Module.Basis.ofVectorSpace κ₀ (regular κ₀ Φ₀)
  let f := (KaehlerDifferential.map κ₀ κ Φ₀ Φ).restrictScalars κ₀ ∘ₗ (regular κ₀ Φ₀).subtype
  have h : regular κ Φ ≤ .span κ (Set.range (f ∘ b)) := fun ω hω => by
    have h1 (j) : TensorProduct.equivFinsuppOfBasisLeft c (e.symm ω) j ∈ regular κ₀ Φ₀ := by
      refine (Submodule.mem_iInf _).2 fun v => (Submodule.mem_iInf _).2 fun hv => ?_
      obtain ⟨n, a, η, rfl⟩ := Submodule.mem_span_set'.1 (mem_span top hv hω)
      rw [map_sum, map_sum, Finsupp.finsetSum_apply]
      refine sum_mem fun i _ => ?_
      obtain ⟨x, hx, hη⟩ := (η i).2
      rw [← hη, ← tensorKaehlerEquivBase_tmul, e.symm_apply_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    rw [← e.apply_symm_apply ω, ← (TensorProduct.equivFinsuppOfBasisLeft c).symm_apply_apply (e.symm ω),
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum]
    refine sum_mem fun j _ => ?_
    rw [tensorKaehlerEquivBase_tmul]
    refine Submodule.smul_mem _ _ (Submodule.span_le_restrictScalars κ₀ κ _ ?_)
    rw [Set.range_comp, Submodule.span_image, b.span_eq]
    exact ⟨⟨_, h1 j⟩, trivial, rfl⟩
  exact (Submodule.rank_mono h).trans ((rank_span_le _).trans (Cardinal.mk_range_le.trans b.mk_eq_rank''.le))

end SectionsAndComplements.FunctionField₂.CompletionGoodReduction
