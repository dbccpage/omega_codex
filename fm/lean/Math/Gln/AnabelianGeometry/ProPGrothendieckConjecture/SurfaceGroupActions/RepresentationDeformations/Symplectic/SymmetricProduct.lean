import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.DualBasis

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {F : Type} [Field F] {g : ℕ} {s : Fin g → Prop}

def sph (u w : Fin g ⊕ Fin g → F) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F := tv (u + w) - tv u - tv w

theorem sph_x (u w x : Fin g ⊕ Fin g → F) : sph u w *ᵥ x = spw u x • w + spw w x • u := by
  rw [sph, sub_mulVec, sub_mulVec, infinitesimalTransvection_mulVec, infinitesimalTransvection_mulVec, infinitesimalTransvection_mulVec, w_add_l, add_smul, smul_add, smul_add]
  abel

theorem eq_of_forall_spw_eq {a b : Fin g ⊕ Fin g → F} (h : ∀ y, spw y a = spw y b) : a = b := by
  funext i
  have := h (spf i)
  rwa [symplecticForm_dualBasis, symplecticForm_dualBasis] at this

theorem w_sum_r {ι : Type} (t : Finset ι) (y : Fin g ⊕ Fin g → F) (v : ι → Fin g ⊕ Fin g → F) :
    spw y (∑ a ∈ t, v a) = ∑ a ∈ t, spw y (v a) := by
  rw [spw, dotProduct_sum]
  rfl

theorem two_smul_eq_sum_sph_of_mem_sp {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} (hM : M ∈ LieAlgebra.Symplectic.sp (Fin g) F) :
    (2 : F) • M = ∑ a, sph (spf a) (M *ᵥ Pi.single a 1) := by
  apply matrix_eq_of_forall_mulVec_eq
  intro x
  apply eq_of_forall_spw_eq
  intro y
  rw [sum_mulVec, w_sum_r]
  simp only [sph_x, w_add_r, w_smul_r, symplecticForm_dualBasis]
  have h1 : ∀ a, spw y (spf a : Fin g ⊕ Fin g → F) = -y a := fun a => by rw [symplecticForm_antisymm, symplecticForm_dualBasis]
  have h2 : ∀ a, spw (M *ᵥ Pi.single a 1) x = (J (Fin g) F *ᵥ (M *ᵥ x)) a := fun a => by
    rw [spw_mulVec_left_of_mem_sp hM, symplecticForm_antisymm, neg_neg, spw, dotProduct_single, mul_one]
  have h3 : ∀ a, spw y (M *ᵥ Pi.single a 1) = ((J (Fin g) F *ᵥ y) ᵥ* M) a := fun a => by
    rw [spw, dotProduct_mulVec, dotProduct_single, mul_one]
  simp only [h1, h2, h3, Finset.sum_add_distrib]
  have e1 : ∑ a, x a * ((J (Fin g) F *ᵥ y) ᵥ* M) a = spw y (M *ᵥ x) := by
    rw [spw, dotProduct_mulVec, dotProduct_comm, dotProduct]
  have e2 : ∑ a, (J (Fin g) F *ᵥ (M *ᵥ x)) a * -y a = -spw (M *ᵥ x) y := by
    rw [spw, dotProduct, ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  rw [e1, e2, smul_mulVec, w_smul_r, symplecticForm_antisymm (M *ᵥ x) y, neg_neg]
  ring

theorem mem_span_infinitesimalTransvection {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F} [CharZero F] (hM : IsSymplecticSupportedOnHandles s M) :
    M ∈ Submodule.span F {A | ∃ v : Fin g ⊕ Fin g → F, (∀ i, v i ≠ 0 → s (i.elim id id)) ∧ A = tv v} := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hM' : M = (2 : F)⁻¹ • ∑ a, sph (spf a) (M *ᵥ Pi.single a 1) := by
    rw [← two_smul_eq_sum_sph_of_mem_sp hM.1, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hM']
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => ?_)
  have mem : ∀ v : Fin g ⊕ Fin g → F, sps s v →
      tv v ∈ Submodule.span F {A | ∃ v : Fin g ⊕ Fin g → F, (∀ i, v i ≠ 0 → s (i.elim id id)) ∧ A = tv v} :=
    fun v hv => Submodule.subset_span ⟨v, hv, rfl⟩
  by_cases ha : s (a.elim id id)
  · have hu := supportedOn_symplectic_dual_vector (F := F) ha
    have hw := sps_mulVec_of_su hM.2 (Pi.single a 1)
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (mem _ (supportedOnHandles_add hu hw)) (mem _ hu)) (mem _ hw)
  · have e : M *ᵥ Pi.single a (1 : F) = 0 := by
      funext i
      simp only [mulVec, dotProduct_single, mul_one, Pi.zero_apply]
      by_contra h
      exact ha (hM.2 i a h).2
    rw [e, sph, add_zero, sub_self, tv_zero₂, sub_zero]
    exact Submodule.zero_mem _

theorem lie_lie_infinitesimalTransvection (v : Fin g ⊕ Fin g → F) (X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F) :
    ⁅tv v, ⁅tv v, X⁆⁆ = (-2 * spw v (X *ᵥ v)) • tv v := by
  have h0 := tv_mul_tv v
  have h1 := tv_mul_mul_tv v X
  rw [Ring.lie_def, Ring.lie_def]
  have e : tv v * (tv v * X - X * tv v) - (tv v * X - X * tv v) * tv v =
      tv v * tv v * X - (tv v * X * tv v + tv v * X * tv v) + X * (tv v * tv v) := by noncomm_ring
  rw [e, h0, h1, zero_mul, mul_zero, zero_sub, add_zero, ← add_smul, ← neg_smul]
  congr 1
  ring

theorem tv_mem_span_lie [CharZero F] {v : Fin g ⊕ Fin g → F} (hv : sps s v) :
    tv v ∈ Submodule.span F {A | ∃ B B' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F, IsSymplecticSupportedOnHandles s B ∧ IsSymplecticSupportedOnHandles s B' ∧ A = ⁅B, B'⁆} := by
  by_cases h0 : v = 0
  · rw [h0, tv_zero₂]
    exact Submodule.zero_mem _
  obtain ⟨w, hw, hvw⟩ := exists_supportedOnHandles_symplecticForm_ne_zero hv h0
  have hc : -2 * spw v (tv w *ᵥ v) ≠ 0 := by
    rw [infinitesimalTransvection_mulVec, w_smul_r, symplecticForm_antisymm w v]
    exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (mul_ne_zero (neg_ne_zero.mpr hvw) hvw)
  have e : tv v = (-2 * spw v (tv w *ᵥ v))⁻¹ • ⁅tv v, ⁅tv v, tv w⁆⁆ := by
    rw [lie_lie_infinitesimalTransvection, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨tv v, ⁅tv v, tv w⁆, ss_tv hv, ss_lie (ss_tv hv) (ss_tv hw), rfl⟩)

theorem infinitesimalTransvection_sq_zero_and_symplectic (s : Fin g → Prop) (v : Fin g ⊕ Fin g → F) :
    ((∀ i, v i ≠ 0 → s (i.elim id id)) → IsSymplecticSupportedOnHandles s (tv v)) ∧ tv v * tv v = 0 ∧
      ∀ c : F, 1 + c • tv v ∈ symplecticGroup (Fin g) F :=
  ⟨fun hv => ss_tv hv, tv_mul_tv v, one_add_smul_tv_mem_symplecticGroup₂ v⟩

theorem mem_span_transvection_and_mem_span_lie [CharZero F] (s : Fin g → Prop) (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F) (h : IsSymplecticSupportedOnHandles s M) :
    M ∈ Submodule.span F {A | ∃ v : _ → F, (∀ i, v i ≠ 0 → s (i.elim id id)) ∧ A = tv v} ∧
      M ∈ Submodule.span F {A | ∃ B B' : Matrix _ _ F, IsSymplecticSupportedOnHandles s B ∧ IsSymplecticSupportedOnHandles s B' ∧ A = ⁅B, B'⁆} := by
  refine ⟨mem_span_infinitesimalTransvection h, ?_⟩
  refine Submodule.span_le.mpr ?_ (mem_span_infinitesimalTransvection h)
  rintro A ⟨v, hv, rfl⟩
  exact tv_mem_span_lie hv

end
end ProPGrothendieck.SurfaceGroupOuterActions.A
