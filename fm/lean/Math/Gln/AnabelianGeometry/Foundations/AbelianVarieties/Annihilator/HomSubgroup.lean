import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.RationalTateSpace
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.MatrixLemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.VanishingCombination

noncomputable section

open Classical

namespace PadicSections.G.HomSubgroup₂

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.ClassMapAdditivity Matrix

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def homAddSubgroup {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) : AddSubgroup (ThetaQuotientGroup T →+ ThetaQuotientGroup T) where
  carrier := Hom k T T
  zero_mem' := hom_zero T hT
  add_mem' := fun ha hb => hom_add hT ha hb
  neg_mem' := fun ha => hom_neg hT ha

theorem representing_matrix_unique {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n] {ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T}
    (h1 : ∀ x, ι₀ x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T} {A B : Matrix n n ℚ_[l]}
    (hA : Mx ι₀ ι₀ u A) (hB : Mx ι₀ ι₀ u B) : A = B := by
  have : A - B = 0 := by
    apply PadicSections.G.HomMatrixVanishing.mx0
    intro x i
    have e : ι₀ ((A - B) *ᵥ x) = 0 := by
      rw [Matrix.sub_mulVec, map_sub, ← hA x, ← hB x, sub_self]
    exact (h1 _).1 e i
  exact sub_eq_zero.mp this

theorem representing_matrix_add {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n] {ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T}
    {u w : ThetaQuotientGroup T →+ ThetaQuotientGroup T} {A B : Matrix n n ℚ_[l]} (hA : Mx ι₀ ι₀ u A) (hB : Mx ι₀ ι₀ w B) :
    Mx ι₀ ι₀ (u + w) (A + B) := by
  intro x
  rw [AddMonoidHom.add_apply, hA x, hB x, Matrix.add_mulVec, map_add]

theorem representing_matrix_zero {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T) :
    Mx ι₀ ι₀ (0 : ThetaQuotientGroup T →+ ThetaQuotientGroup T) 0 := by
  intro x; simp

theorem anE (hRk : PadicSections.G.ZarhinThetaJacobians.HomFinitelyGeneratedIntegral) (hMx1 : TorsionMapsHaveIntegralMatrices) : PadicSections.G.RationalTateSpace.IntegralMatrixCombination := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ ζ n _ ι₀ Ψ hl hZt hTl r E z hGc β hβ hβint
  have hR := hRk p K k Ω hp hU h h T T hT hT l ζ n n ι₀ ι₀ Ψ Ψ r E z hl hGc hTl hTl
  obtain ⟨S₀, hS₀H, hH₀cl⟩ := hR.1
  choose mat hmat using fun u : ThetaQuotientGroup T →+ ThetaQuotientGroup T => PadicSections.G.TorsionMatrixExistence.exists_padic_matrix_of_addMonoidHom hMx1 ι₀ ι₀ hTl.1 hTl.1 hTl.2.1 u
  have huniq : ∀ u A, Mx ι₀ ι₀ u A → A = mat u := fun u A hA => representing_matrix_unique hTl.1 hA (hmat u)
  let φ : (ThetaQuotientGroup T →+ ThetaQuotientGroup T) →+ Matrix n n ℚ_[l] :=
    AddMonoidHom.mk' mat (fun u w => (huniq _ _ (representing_matrix_add (hmat u) (hmat w))).symm)
  have hφ : ∀ u, φ u = mat u := fun u => rfl
  set Λ₀ : AddSubgroup (ThetaQuotientGroup T →+ ThetaQuotientGroup T) := AddSubgroup.closure (S₀ : Set (ThetaQuotientGroup T →+ ThetaQuotientGroup T)) with hΛ₀
  have hΛH : Λ₀ ≤ homAddSubgroup hT := (AddSubgroup.closure_le _).mpr (fun u hu => (hS₀H hu).1)
  haveI : Module.IsTorsionFree ℤ Λ₀ := by
    refine ⟨fun m hm u w huw => ?_⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact not_isRegular_zero hm
    have e1 : m • ((u : ThetaQuotientGroup T →+ ThetaQuotientGroup T) - w) = 0 := by
      have := congrArg Subtype.val huw
      simp only [AddSubgroup.coe_zsmul] at this
      rw [smul_sub, this, sub_self]
    have e2 : φ ((u : ThetaQuotientGroup T →+ ThetaQuotientGroup T) - w) = 0 := by
      have e3 : m • φ ((u : ThetaQuotientGroup T →+ ThetaQuotientGroup T) - w) = 0 := by rw [← map_zsmul, e1, map_zero]
      rw [← Int.cast_smul_eq_zsmul ℚ_[l]] at e3
      exact (smul_eq_zero.mp e3).resolve_left (Int.cast_ne_zero.mpr hm0)
    have hMx0 : Mx ι₀ ι₀ ((u : ThetaQuotientGroup T →+ ThetaQuotientGroup T) - w) 0 := by
      have := hmat ((u : ThetaQuotientGroup T →+ ThetaQuotientGroup T) - w); rw [← hφ, e2] at this; exact this
    have huw' := hR.2.1 _ (hΛH (Λ₀.sub_mem u.2 w.2)) hMx0
    exact Subtype.ext (sub_eq_zero.mp huw')
  haveI : Module.Finite ℤ Λ₀ := Module.Finite.iff_addGroup_fg.mpr inferInstance
  haveI : Module.Free ℤ Λ₀ := Module.free_of_finite_type_torsion_free'
  set b := Module.finBasis ℤ Λ₀ with hb
  have hspan : β ∈ Submodule.span ℤ_[l] (Set.range fun i => mat (b i : ThetaQuotientGroup T →+ ThetaQuotientGroup T)) := by
    have hmem : β ∈ {a | a ∈ Submodule.span ℚ_[l] {a | ∃ u ∈ Hom k T T, Mx ι₀ ι₀ u a} ∧ ∀ i j, ‖a i j‖ ≤ 1} := by
      refine ⟨Submodule.span_mono ?_ hβ, hβint⟩
      rintro a ⟨u, ⟨u', hAd⟩, hMx⟩
      exact ⟨u, hAd.1, hMx⟩
    rw [← hR.2.2.1] at hmem
    refine Submodule.span_le.mpr ?_ hmem
    rintro a ⟨u, hu, hMx⟩
    have huΛ : u ∈ Λ₀ := hH₀cl hu
    have ha : a = φ u := huniq u a hMx
    have hsum := b.sum_repr ⟨u, huΛ⟩
    have hsum' : u = ∑ i, (b.repr ⟨u, huΛ⟩ i) • (b i : ThetaQuotientGroup T →+ ThetaQuotientGroup T) := by
      have := congrArg Subtype.val hsum
      simp only [AddSubgroup.val_finset_sum, AddSubgroup.coe_zsmul] at this
      exact this.symm
    rw [ha, hsum', map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[l]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).mp hspan
  refine ⟨Module.finrank ℤ Λ₀, fun i => (b i : ThetaQuotientGroup T →+ ThetaQuotientGroup T), cc, fun i => mat (b i), 0,
    fun i => ⟨hΛH (b i).2, hmat _⟩, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ j, g j • b j = 0 := by
      apply Subtype.ext
      simp only [AddSubgroup.val_finset_sum, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero]
      exact hg
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) g h0 i
  · rw [pow_zero, one_smul, ← hcc]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ext x y
    simp only [Matrix.smul_apply]
    rw [Algebra.smul_def]
    rfl

end PadicSections.G.HomSubgroup₂
