import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistProportionality.CharacterSeparation
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistProportionality.FreeProfiniteAction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct Classical Pointwise
namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Loc (IsCc)

variable {p : ℕ} [Fact p.Prime] {Z X ι B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X]
  [CommRing B] [Algebra (Z2 p) B]

@[instance_reducible] def quotFintype (Z' : OpenSubgroup Z) : Fintype (Z ⧸ (Z' : Subgroup Z)) :=
  have := Subgroup.quotient_finite_of_isOpen (Z' : Subgroup Z) Z'.isOpen
  Fintype.ofFinite _

attribute [local instance] quotFintype

def IsFixedByOpenSubgroup₂ (Z' : OpenSubgroup Z) (g : X → B) : Prop := ∀ z ∈ Z', ∀ x, g (z • x) = g x

def MM (Z' : OpenSubgroup Z) (m : (X → B) → ι → B) (g : X → B) (i : ι) : MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z)) :=
  ∑ c, MonoidAlgebra.single c⁻¹ (m (fun x => g ((Quotient.out c : Z) • x)) i)

variable {Z' : OpenSubgroup Z}

theorem translate_eq_of_isFixedByOpenSubgroup {g : X → B} (hg : IsFixedByOpenSubgroup₂ Z' g) {a b : Z} (h : (a : Z ⧸ (Z' : Subgroup Z)) = b) :
    (fun x => g (a • x)) = (fun x => g (b • x)) := by
  have hw := QuotientGroup.eq.1 h
  funext x
  have : b • x = (a⁻¹ * b) • (a • x) := by rw [← mul_smul, mul_comm (a⁻¹ * b) a, mul_inv_cancel_left]
  rw [this, hg _ hw]

theorem isFixedByOpenSubgroup_translate {g : X → B} (hg : IsFixedByOpenSubgroup₂ Z' g) (z : Z) : IsFixedByOpenSubgroup₂ Z' (fun x => g (z • x)) := fun w hw x => by
  simp only
  rw [← mul_smul, mul_comm, mul_smul, hg w hw]

theorem isCc_act {g : X → B} (hg : IsCc g) (z : Z) : IsCc (fun x => g (z • x)) :=
  ⟨hg.smooth.comp_continuous (continuous_const_smul z), hg.compact.comp_homeomorph (Homeomorph.smul z)⟩

theorem coeff_translateGroupAlgebraElement (m : (X → B) → ι → B) (g : X → B) (i : ι) (e : Z ⧸ (Z' : Subgroup Z)) :
    (MM Z' m g i).coeff e = m (fun x => g ((Quotient.out (e⁻¹ : Z ⧸ (Z' : Subgroup Z)) : Z) • x)) i := by
  rw [MM, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply, inv_eq_iff_eq_inv]
  rw [Finset.sum_ite_eq' Finset.univ e⁻¹]
  simp

theorem characterMap_translateGroupAlgebraElement (ξ : Z ⧸ (Z' : Subgroup Z) →* ℂ_[p]ˣ) (m : (X → B) → ι → B) (g : X → B) (i : ι) :
    chiMap ξ (MM Z' m g i) = ∑ᶠ c : Z ⧸ (Z' : Subgroup Z), m (fun x => g ((Quotient.out c : Z) • x)) i ⊗ₜ[Z2 p]
      (((ξ.comp (QuotientGroup.mk' (Z' : Subgroup Z))) (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val := by
  rw [finsum_eq_sum_of_fintype, MM, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [chiMap_single]
  simp [QuotientGroup.out_eq']

end ArtinAllFieldsProofs.GroupRingCharacterSeparation

namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Loc (IsCc)
attribute [local instance] quotFintype
variable {p : ℕ} [Fact p.Prime] {Z X ι B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X]
  [CommRing B] [Algebra (Z2 p) B]

def tw (Z' : OpenSubgroup Z) (χ : Z →* ℂ_[p]ˣ) (m : (X → B) → ι → B) (f : X → B) (i : ι) : B ⊗[Z2 p] ℂ_[p] :=
  ∑ᶠ c : Z ⧸ (Z' : Subgroup Z), m (fun x => f ((Quotient.out c : Z) • x)) i ⊗ₜ[Z2 p] ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val

theorem translateGroupAlgebraElement_proportional [Module.Flat (Z2 p) B] (m m' : (X → B) → ι → B)
    (prop : ∀ (Z' : OpenSubgroup Z) (χ : Z →* ℂ_[p]ˣ), (Z' : Subgroup Z) ≤ χ.ker → ∀ f g : X → B, IsCc f → IsCc g →
      (∀ z ∈ Z', ∀ x, f (z • x) = f x) → (∀ z ∈ Z', ∀ x, g (z • x) = g x) → ∀ i j,
        tw Z' χ m f i * tw Z' χ m' g j = tw Z' χ m' f i * tw Z' χ m g j)
    {Z' : OpenSubgroup Z} {f g : X → B} (hf : IsCc f) (hg : IsCc g) (hfi : IsFixedByOpenSubgroup₂ Z' f) (hgi : IsFixedByOpenSubgroup₂ Z' g) (i j : ι) :
    MM Z' m f i * MM Z' m' g j = MM Z' m' f i * MM Z' m g j := by
  rw [← sub_eq_zero]
  apply chi_sep (p := p)
  intro ξ
  rw [map_sub, map_mul, map_mul, characterMap_translateGroupAlgebraElement, characterMap_translateGroupAlgebraElement, characterMap_translateGroupAlgebraElement, characterMap_translateGroupAlgebraElement, sub_eq_zero]
  refine prop Z' (ξ.comp (QuotientGroup.mk' _)) (fun z hz => ?_) f g hf hg hfi hgi i j
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz, map_one]

theorem isCc_zero : IsCc (0 : X → B) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩

theorem isCc_add {f g : X → B} (hf : IsCc f) (hg : IsCc g) : IsCc (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact⟩

theorem isCc_smul (w : Z2 p) {f : X → B} (hf : IsCc f) : IsCc (w • f) :=
  ⟨hf.smooth.comp (w • ·), hf.compact.mono (Function.support_const_smul_subset w f)⟩

theorem isCc_indicator {f : X → B} (hf : IsCc f) {A : Set X} (hA : IsClopen A) : IsCc (A.indicator f) :=
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    by_cases hx : x ∈ A
    · filter_upwards [hA.2.mem_nhds hx, hf.smooth.eventually_eq x] with y hy e
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx, e]
    · filter_upwards [hA.1.isOpen_compl.mem_nhds hx] with y hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx],
   hf.compact.mono (by rw [Set.support_indicator]; exact Set.inter_subset_right)⟩

theorem m_sum (m : (X → B) → ι → B) (add : ∀ f g : X → B, IsCc f → IsCc g → m (f + g) = m f + m g)
    (smul : ∀ (w : Z2 p) (f : X → B), IsCc f → m (w • f) = w • m f) {α : Type} (s : Finset α) (w : α → Z2 p)
    (h : α → X → B) (hh : ∀ a, IsCc (h a)) (i : ι) : m (∑ a ∈ s, w a • h a) i = ∑ a ∈ s, w a • m (h a) i := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 := add 0 0 isCc_zero isCc_zero
    rw [add_zero, left_eq_add] at h0
    simp [h0]
  | insert a s ha ih =>
    have hs : IsCc (∑ a ∈ s, w a • h a) := by
      clear ih ha
      induction s using Finset.induction_on with
      | empty => simpa using (isCc_zero (X := X) (B := B))
      | insert b t hb iht => rw [Finset.sum_insert hb]; exact isCc_add (isCc_smul _ (hh b)) iht
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add _ _ (isCc_smul _ (hh a)) hs, Pi.add_apply, smul _ _ (hh a), Pi.smul_apply, ih]

end ArtinAllFieldsProofs.GroupRingCharacterSeparation

namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Loc (IsCc)
attribute [local instance] quotFintype
variable {p : ℕ} [Fact p.Prime] {Z X ι B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X]
  [CommRing B] [Algebra (Z2 p) B]

theorem indicator_eq_sum {Z' : OpenSubgroup Z} (ψ : Z ⧸ (Z' : Subgroup Z) →* (Z2 p)ˣ) {f : X → B}
    (heig : ∀ z x, f (z • x) = ((ψ.comp (QuotientGroup.mk' (Z' : Subgroup Z)) z : (Z2 p)ˣ) : Z2 p) • f x) {V : Set X}
    (hV2 : ∀ z ∈ Z', ∀ v ∈ V, z • v ∈ V) (hV3 : ∀ v ∈ V, ∀ c : Z, c • v ∈ V → c ∈ Z') :
    ((Set.univ : Set Z) • V).indicator f =
      ∑ c : Z ⧸ (Z' : Subgroup Z), (((ψ c)⁻¹ : (Z2 p)ˣ) : Z2 p) • (fun x => V.indicator f ((Quotient.out c : Z) • x)) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply]
  have term : ∀ c : Z ⧸ (Z' : Subgroup Z), (((ψ c)⁻¹ : (Z2 p)ˣ) : Z2 p) • V.indicator f ((Quotient.out c : Z) • x) =
      if (Quotient.out c : Z) • x ∈ V then f x else 0 := by
    intro c
    split_ifs with h
    · rw [Set.indicator_of_mem h, heig, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.out_eq', smul_smul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    · rw [Set.indicator_of_notMem h, smul_zero]
  simp_rw [term]
  by_cases hx : x ∈ (Set.univ : Set Z) • V
  · rw [Set.indicator_of_mem hx]
    obtain ⟨z, -, v, hv, rfl⟩ := hx
    set c₀ : Z ⧸ (Z' : Subgroup Z) := ((z⁻¹ : Z) : Z ⧸ (Z' : Subgroup Z))
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (Z' : Subgroup Z) z⁻¹
    have h0 : (Quotient.out c₀ : Z) • z • v ∈ V := by
      have : (Quotient.out c₀ : Z) = z⁻¹ * w := hw
      rw [this, smul_smul, mul_comm z⁻¹ (w : Z), mul_assoc, inv_mul_cancel, mul_one]
      exact hV2 _ w.2 v hv
    rw [Finset.sum_eq_single c₀ (fun c _ hc => if_neg fun h => hc ?_) (by simp), if_pos h0]
    have hmem := hV3 _ h0 ((Quotient.out c : Z) * (Quotient.out c₀ : Z)⁻¹) (by
      rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one]; exact h)
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c₀, QuotientGroup.eq]
    have := Z'.inv_mem hmem
    simpa [mul_comm] using this
  · rw [Set.indicator_of_notMem hx]
    symm
    refine Finset.sum_eq_zero fun c _ => if_neg fun h => hx ?_
    exact ⟨(Quotient.out c : Z)⁻¹, Set.mem_univ _, _, h, by simp only; rw [smul_smul, inv_mul_cancel, one_smul]⟩

end ArtinAllFieldsProofs.GroupRingCharacterSeparation

namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Loc (IsCc)
attribute [local instance] quotFintype
variable {p : ℕ} [Fact p.Prime] {Z X ι B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X]
  [CommRing B] [Algebra (Z2 p) B]

theorem smul_univ_clopen [T2Space X] {V : Set X} (hVo : IsOpen V) (hVc : IsCompact V) : IsClopen ((Set.univ : Set Z) • V) := by
  refine ⟨IsCompact.isClosed ?_, hVo.smul_left⟩
  rw [← Set.image2_smul, ← Set.image_prod]; exact (isCompact_univ.prod hVc).image continuous_smul

theorem span_eq_top [ArtinSoluble.PComplete p B] [ArtinAllFields.EF.Op.IsCentre p Z] [T2Space X] [TotallyDisconnectedSpace X] [LocallyCompactSpace X]
    (free : ∀ (z : Z) (x : X), z • x = x → z = 1) (m : (X → B) → ι → B)
    (add : ∀ f g : X → B, IsCc f → IsCc g → m (f + g) = m f + m g)
    (smul : ∀ (w : Z2 p) (f : X → B), IsCc f → m (w • f) = w • m f)
    (unit : ∀ χ : Z →* (Z2 p)ˣ, IsLocallyConstant χ → χ ^ (p ^ 2 - 1) = 1 →
      ∃ f : X → B, IsCc f ∧ (∀ z x, f (z • x) = (χ z : Z2 p) • f x) ∧ ∃ i, IsUnit (m f i))
    (Z' : OpenSubgroup Z) : Ideal.span {y | ∃ g i, IsCc g ∧ IsFixedByOpenSubgroup₂ Z' g ∧ y = MM Z' m g i} = ⊤ := by
  by_contra hJ
  obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal _ hJ
  let R := MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z))
  letI : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let σ : R →+* R ⧸ 𝔪 := Ideal.Quotient.mk 𝔪
  have hp : σ (p : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (p_mem_maximal 𝔪)
  obtain ⟨ψ, hψpow, hψ⟩ := exists_lift₂ Z' σ hp
  let χ := ψ.comp (QuotientGroup.mk' (Z' : Subgroup Z))
  have hχ1 : ∀ z ∈ Z', χ z = 1 := fun z hz => by
    simp only [χ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz, map_one]
  have hlc : IsLocallyConstant χ := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    refine ⟨(fun w => z⁻¹ * w) ⁻¹' (Z' : Set Z), Z'.isOpen.preimage (continuous_const.mul continuous_id), by simp, ?_⟩
    intro w hw
    simp only [χ, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    congr 1
    rw [QuotientGroup.eq]
    have hw' := (Z' : Subgroup Z).inv_mem hw
    simpa [mul_inv_rev] using hw'
  have hpow : χ ^ (p ^ 2 - 1) = 1 := MonoidHom.ext fun z => by
    have := congrArg (fun φ => φ (QuotientGroup.mk' (Z' : Subgroup Z) z)) hψpow
    simpa [χ] using this
  obtain ⟨f, hf, heig, i, hu⟩ := unit χ hlc hpow
  have hM : ∀ g, IsCc g → IsFixedByOpenSubgroup₂ Z' g → σ (MM Z' m g i) = 0 := fun g hg hgi =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hJ𝔪 (Ideal.subset_span ⟨g, i, hg, hgi, rfl⟩))
  have halg : ∀ b : B, algebraMap B R b = MonoidAlgebra.single 1 b := fun b => rfl
  have hsingle : ∀ (c : Z ⧸ (Z' : Subgroup Z)) (b : B), σ (MonoidAlgebra.single c⁻¹ b) =
      σ (algebraMap B R ((((ψ c)⁻¹ : (Z2 p)ˣ) : Z2 p) • b)) := by
    intro c b
    have e1 : MonoidAlgebra.single c⁻¹ b = algebraMap B R b * MonoidAlgebra.single c⁻¹ 1 := by
      rw [halg, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    rw [e1, map_mul, ← hψ c⁻¹, Algebra.smul_def, map_mul, map_mul, mul_comm, map_inv]
  have hMM : ∀ g : X → B, σ (MM Z' m g i) = σ (algebraMap B R (∑ c, (((ψ c)⁻¹ : (Z2 p)ˣ) : Z2 p) •
      m (fun x => g ((Quotient.out c : Z) • x)) i)) := by
    intro g; rw [MM, map_sum, map_sum, map_sum]; exact Finset.sum_congr rfl fun c _ => hsingle c _
  have hm0 : m 0 = 0 := by
    have h0 := add 0 0 isCc_zero isCc_zero
    rwa [add_zero, left_eq_add] at h0
  let Good : Set X → Prop := fun V => IsOpen V ∧ IsCompact V ∧ (∀ z ∈ Z', ∀ v ∈ V, z • v ∈ V) ∧
    ∀ v ∈ V, ∀ c : Z, c • v ∈ V → c ∈ Z'
  have key : ∀ V, Good V → σ (algebraMap B R (m (((Set.univ : Set Z) • V).indicator f) i)) = 0 := by
    rintro V ⟨hVo, hVc, hV2, hV3⟩
    have hg : IsCc (V.indicator f) := isCc_indicator hf ⟨hVc.isClosed, hVo⟩
    have hgi : IsFixedByOpenSubgroup₂ Z' (V.indicator f) := fun z hz x => by
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem (hV2 z hz x hx), Set.indicator_of_mem hx, heig, hχ1 z hz, Units.val_one, one_smul]
      · have hzx : z • x ∉ V := fun h => hx (by
          have := hV2 z⁻¹ (Z'.inv_mem hz) _ h
          rwa [smul_smul, inv_mul_cancel, one_smul] at this)
        rw [Set.indicator_of_notMem hzx, Set.indicator_of_notMem hx]
    rw [indicator_eq_sum ψ heig hV2 hV3, m_sum m add smul Finset.univ _ _ (fun c => isCc_act hg _) i, ← hMM, hM _ hg hgi]
  have ind : ∀ s : Finset (Set X), (∀ V ∈ s, Good V) →
      IsClopen (⋃ V ∈ s, (Set.univ : Set Z) • V) ∧ (∀ z : Z, ∀ x ∈ ⋃ V ∈ s, (Set.univ : Set Z) • V, z • x ∈ ⋃ V ∈ s, (Set.univ : Set Z) • V) ∧
      σ (algebraMap B R (m ((⋃ V ∈ s, (Set.univ : Set Z) • V).indicator f) i)) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.indicator_empty, isClopen_empty, Set.mem_empty_iff_false, imp_false, true_and]
      refine ⟨fun _ _ h => h, ?_⟩
      rw [show (fun _ : X => (0 : B)) = 0 from rfl, hm0, Pi.zero_apply, map_zero, map_zero]
    | insert V s hVs ih =>
      intro hs
      obtain ⟨hAc, hAi, hA⟩ := ih fun W hW => hs W (Finset.mem_insert_of_mem hW)
      obtain ⟨hVo, hVc, hV2, hV3⟩ := hs V (Finset.mem_insert_self V s)
      set A := ⋃ V ∈ s, (Set.univ : Set Z) • V
      rw [Finset.set_biUnion_insert]
      have hV' : Good (V \ A) := ⟨hVo.sdiff hAc.1, hVc.diff hAc.2, fun z hz v hv => ⟨hV2 z hz v hv.1, fun h => hv.2 (by
          have := hAi z⁻¹ _ h; rwa [smul_smul, inv_mul_cancel, one_smul] at this)⟩, fun v hv c hc => hV3 v hv.1 c hc.1⟩
      have hsplit : (Set.univ : Set Z) • V ∪ A = (Set.univ : Set Z) • (V \ A) ∪ A := by
        ext x; constructor
        · rintro (⟨z, -, v, hv, rfl⟩ | hx)
          · by_cases hvA : v ∈ A
            · exact Or.inr (hAi z v hvA)
            · exact Or.inl ⟨z, Set.mem_univ _, v, ⟨hv, hvA⟩, rfl⟩
          · exact Or.inr hx
        · rintro (⟨z, -, v, hv, rfl⟩ | hx)
          · exact Or.inl ⟨z, Set.mem_univ _, v, hv.1, rfl⟩
          · exact Or.inr hx
      have hdisj : Disjoint ((Set.univ : Set Z) • (V \ A)) A := by
        rw [Set.disjoint_left]
        rintro _ ⟨z, -, v, hv, rfl⟩ hx
        exact hv.2 (by have := hAi z⁻¹ _ hx; rwa [smul_smul, inv_mul_cancel, one_smul] at this)
      have hVc' : IsClopen ((Set.univ : Set Z) • (V \ A)) := smul_univ_clopen hV'.1 hV'.2.1
      refine ⟨?_, ?_, ?_⟩
      · rw [hsplit]; exact hVc'.union hAc
      · rintro z x (⟨w, -, v, hv, rfl⟩ | hx)
        · exact Or.inl ⟨z * w, Set.mem_univ _, v, hv, (mul_smul z w v)⟩
        · exact Or.inr (hAi z x hx)
      · rw [hsplit, Set.indicator_union_of_disjoint hdisj]
        have e : (fun a => ((Set.univ : Set Z) • (V \ A)).indicator f a + A.indicator f a) =
          ((Set.univ : Set Z) • (V \ A)).indicator f + A.indicator f := rfl
        rw [e, add _ _ (isCc_indicator hf hVc') (isCc_indicator hf hAc), Pi.add_apply, map_add, map_add, key _ hV', hA, add_zero]
  have hgood : ∀ x : X, ∃ V, x ∈ V ∧ Good V := fun x => by
    obtain ⟨V, hx, h1, h2, h3, h4⟩ := exists_good free Z' x
    exact ⟨V, hx, h1, h2, h3, h4⟩
  choose V hxV hVg using hgood
  obtain ⟨t, ht⟩ := hf.compact.elim_finite_subcover V (fun x => (hVg x).1) (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  obtain ⟨-, -, hfin⟩ := ind (t.image V) (fun W hW => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hW; exact hVg x)
  have hsupp : Function.support f ⊆ ⋃ W ∈ t.image V, (Set.univ : Set Z) • W := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (subset_tsupport f hx))
    exact Set.mem_iUnion₂.2 ⟨V y, Finset.mem_image_of_mem V hy, 1, Set.mem_univ _, x, hxy, one_smul Z x⟩
  rw [Set.indicator_eq_self.2 hsupp] at hfin
  exact ((hu.map (algebraMap B R)).map σ).ne_zero hfin

end ArtinAllFieldsProofs.GroupRingCharacterSeparation

namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Loc (IsCc)
attribute [local instance] quotFintype
variable {p : ℕ} [Fact p.Prime] {Z X ι B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X]
  [CommRing B] [Algebra (Z2 p) B]

def IsGood (Z' : OpenSubgroup Z) (m m' : (X → B) → ι → B) (k : Z ⧸ (Z' : Subgroup Z) → B) : Prop :=
  ∀ g : X → B, IsCc g → IsFixedByOpenSubgroup₂ Z' g → ∀ i, m' g i = ∑ c, k c * m (fun x => g ((Quotient.out c : Z) • x)) i

def QuotientGroupAlgebraSum (Z' : OpenSubgroup Z) (k : Z ⧸ (Z' : Subgroup Z) → B) : MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z)) :=
  ∑ c, MonoidAlgebra.single c (k c)

theorem coeff_quotientGroupAlgebraSum (Z' : OpenSubgroup Z) (k : Z ⧸ (Z' : Subgroup Z) → B) (e : Z ⧸ (Z' : Subgroup Z)) : (QuotientGroupAlgebraSum Z' k).coeff e = k e := by
  rw [QuotientGroupAlgebraSum, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ e]; simp

theorem coeff_mul_translateGroupAlgebraElement (Z' : OpenSubgroup Z) (u : MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z))) (m : (X → B) → ι → B) (g : X → B) (i : ι)
    (e : Z ⧸ (Z' : Subgroup Z)) : (u * MM Z' m g i).coeff e =
      ∑ h, u.coeff h * m (fun x => g ((Quotient.out ((h⁻¹ * e)⁻¹ : Z ⧸ (Z' : Subgroup Z)) : Z) • x)) i := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun h _ => by rw [coeff_translateGroupAlgebraElement]

theorem good_mul {Z' : OpenSubgroup Z} {m m' : (X → B) → ι → B} {k : Z ⧸ (Z' : Subgroup Z) → B} (hk : IsGood Z' m m' k)
    {g : X → B} (hg : IsCc g) (hgi : IsFixedByOpenSubgroup₂ Z' g) (i : ι) : QuotientGroupAlgebraSum Z' k * MM Z' m g i = MM Z' m' g i := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun e => ?_)
  rw [coeff_mul_translateGroupAlgebraElement, coeff_translateGroupAlgebraElement, hk _ (isCc_act hg _) (isFixedByOpenSubgroup_translate hgi _)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [coeff_quotientGroupAlgebraSum]
  congr 2
  have e1 : (fun x => g ((Quotient.out (e⁻¹ : Z ⧸ (Z' : Subgroup Z)) : Z) • (Quotient.out h : Z) • x)) =
      fun x => g (((Quotient.out (e⁻¹ : Z ⧸ (Z' : Subgroup Z)) : Z) * (Quotient.out h : Z)) • x) := by
    funext x; rw [mul_smul]
  rw [e1]
  refine translate_eq_of_isFixedByOpenSubgroup hgi ?_
  rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', mul_inv_rev, inv_inv, mul_comm]

theorem existsUnique_good [Module.Flat (Z2 p) B] [ArtinSoluble.PComplete p B] [ArtinAllFields.EF.Op.IsCentre p Z] [T2Space X] [TotallyDisconnectedSpace X] [LocallyCompactSpace X]
    (free : ∀ (z : Z) (x : X), z • x = x → z = 1) (m m' : (X → B) → ι → B)
    (add : ∀ f g : X → B, IsCc f → IsCc g → m (f + g) = m f + m g)
    (smul : ∀ (w : Z2 p) (f : X → B), IsCc f → m (w • f) = w • m f)
    (prop : ∀ (Z' : OpenSubgroup Z) (χ : Z →* ℂ_[p]ˣ), (Z' : Subgroup Z) ≤ χ.ker → ∀ f g : X → B, IsCc f → IsCc g →
      (∀ z ∈ Z', ∀ x, f (z • x) = f x) → (∀ z ∈ Z', ∀ x, g (z • x) = g x) → ∀ i j,
        tw Z' χ m f i * tw Z' χ m' g j = tw Z' χ m' f i * tw Z' χ m g j)
    (unit : ∀ χ : Z →* (Z2 p)ˣ, IsLocallyConstant χ → χ ^ (p ^ 2 - 1) = 1 →
      ∃ f : X → B, IsCc f ∧ (∀ z x, f (z • x) = (χ z : Z2 p) • f x) ∧ ∃ i, IsUnit (m f i))
    (Z' : OpenSubgroup Z) : ∃! k, IsGood Z' m m' k := by
  have hJ := span_eq_top free m add smul unit Z'
  have h1 : (1 : MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z))) ∈ Ideal.span {y | ∃ g i, IsCc g ∧ IsFixedByOpenSubgroup₂ Z' g ∧ y = MM Z' m g i} := by
    rw [hJ]; exact Submodule.mem_top
  have hQ : ∀ y ∈ Ideal.span {y | ∃ g i, IsCc g ∧ IsFixedByOpenSubgroup₂ Z' g ∧ y = MM Z' m g i}, ∃ k : MonoidAlgebra B (Z ⧸ (Z' : Subgroup Z)),
      ∀ g i, IsCc g → IsFixedByOpenSubgroup₂ Z' g → y * MM Z' m' g i = k * MM Z' m g i := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g0, j, hg0, hg0i, rfl⟩ := hx
      exact ⟨MM Z' m' g0 j, fun g i hg hgi => translateGroupAlgebraElement_proportional m m' prop hg0 hg hg0i hgi j i⟩
    | zero => exact ⟨0, fun _ _ _ _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k1, h1⟩ := hx; obtain ⟨k2, h2⟩ := hy
      exact ⟨k1 + k2, fun g i hg hgi => by rw [add_mul, add_mul, h1 g i hg hgi, h2 g i hg hgi]⟩
    | smul a x _ hx =>
      obtain ⟨k, h⟩ := hx
      exact ⟨a * k, fun g i hg hgi => by rw [smul_eq_mul, mul_assoc, h g i hg hgi, mul_assoc]⟩
  obtain ⟨k0, hk0⟩ := hQ 1 h1
  refine ⟨fun c => k0.coeff c, fun g hg hgi i => ?_, fun k hk => ?_⟩
  · have e := congrArg (fun u => u.coeff 1) (hk0 g i hg hgi)
    simp only [one_mul] at e
    rw [coeff_translateGroupAlgebraElement, coeff_mul_translateGroupAlgebraElement] at e
    have e2 : (fun x => g ((Quotient.out (((1 : Z ⧸ (Z' : Subgroup Z))⁻¹ : Z ⧸ (Z' : Subgroup Z))) : Z) • x)) = g := by
      rw [translate_eq_of_isFixedByOpenSubgroup hgi (b := 1) (by rw [QuotientGroup.out_eq', inv_one]; rfl)]
      funext x; rw [one_smul]
    rw [e2] at e
    rw [e]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_one, inv_inv]
  ·
    have hann : ∀ y ∈ Ideal.span {y | ∃ g i, IsCc g ∧ IsFixedByOpenSubgroup₂ Z' g ∧ y = MM Z' m g i},
        (QuotientGroupAlgebraSum Z' k - QuotientGroupAlgebraSum Z' (fun c => k0.coeff c)) * y = 0 := by
      have hk' : IsGood Z' m m' (fun c => k0.coeff c) := by
        intro g hg hgi i
        have e := congrArg (fun u => u.coeff 1) (hk0 g i hg hgi)
        simp only [one_mul] at e
        rw [coeff_translateGroupAlgebraElement, coeff_mul_translateGroupAlgebraElement] at e
        have e2 : (fun x => g ((Quotient.out (((1 : Z ⧸ (Z' : Subgroup Z))⁻¹ : Z ⧸ (Z' : Subgroup Z))) : Z) • x)) = g := by
          rw [translate_eq_of_isFixedByOpenSubgroup hgi (b := 1) (by rw [QuotientGroup.out_eq', inv_one]; rfl)]
          funext x; rw [one_smul]
        rw [e2] at e
        rw [e]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [mul_one, inv_inv]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g0, j, hg0, hg0i, rfl⟩ := hx
        rw [sub_mul, good_mul hk hg0 hg0i, good_mul hk' hg0 hg0i, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
    have := hann 1 h1
    rw [mul_one, sub_eq_zero] at this
    funext c
    have := congrArg (fun u => u.coeff c) this
    simpa only [coeff_quotientGroupAlgebraSum] using this

end ArtinAllFieldsProofs.GroupRingCharacterSeparation
