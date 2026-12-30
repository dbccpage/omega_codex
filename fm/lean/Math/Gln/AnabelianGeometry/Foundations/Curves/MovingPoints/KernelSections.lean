import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.CramerLemmas

namespace PadicSections
namespace G

open PadicSections.B PadicSections.K.PlaceFunctionValue Matrix

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem JLin_eq_sum_smul {r : ℕ} (a : Fin r → F) (s : Fin r → k) : LinearSystemMember a s = ∑ q, s q • a q := by
  unfold LinearSystemMember; simp [Algebra.smul_def]

theorem OOpMvH_good [IsAlgClosed k] (hF : IsFunField k F) {K₁ : Type} [Field K₁] [Algebra k K₁]
    (hK : IsFunField k K₁) {N : ℕ} {z : Fin N → F →ₐ[k] K₁}
    {zP : Fin N → HPlace k K₁ → HPlace k F} (hz : ∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom)
    {E : HDiv k F} {t : F} {n : ℕ} {J : Fin n → (F →ₗ[k] F)} (hJ : OOpMvC_Spec t n J)
    {r : ℕ} (a : Fin r → F) (hlin : LinearIndependent k a) (haE : ∀ q, a q ∈ LSp E)
    (si : Fin r → K₁) (hker : ∀ (x : Fin N × Fin n), ∑ q, z x.1 (J x.2 (a q)) * si q = 0)
    (P : HPlace k K₁) (hadm : IsAdmissibleMovingPlace zP E t P) (hsP : ∀ q, si q ∈ P.1)
    (hne : ∃ q, PlaceValue P (si q) ≠ 0) :
    LinearSystemMember a (fun q => PlaceValue P (si q)) ≠ 0 ∧ ∃ X : HDiv k F,
      IsDivOf k F (LinearSystemMember a (fun q => PlaceValue P (si q))) X ∧
      0 ≤ X + E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P := by
  set s : Fin r → k := fun q => PlaceValue P (si q)
  have hne0 : LinearSystemMember a s ≠ 0 := by
    intro h0
    rw [JLin_eq_sum_smul] at h0
    obtain ⟨q, hq⟩ := hne
    exact hq (Fintype.linearIndependent_iff.1 hlin s h0 q)
  refine ⟨hne0, ?_⟩
  have hfE : LinearSystemMember a s ∈ LSp E := by
    rw [JLin_eq_sum_smul]; exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (haE q)
  have hjet : ∀ j i, PlaceValue (zP j P) (J i (LinearSystemMember a s)) = 0 := by
    intro j i
    obtain ⟨c, hc⟩ := hadm.2.2 j
    have hamem : ∀ q, a q ∈ (zP j P).1 :=
      fun q => OOpMvD_mem (mem_riemannRochSpace_iff_inL₃.1 (haE q)) hc (hadm.2.1 j)
    have hJmem : ∀ q, J i (a q) ∈ (zP j P).1 := fun q => (hJ _ c hc (a q) (hamem q)).1 i
    rw [JLin_eq_sum_smul, OOpMvE_ev_comb hF hJ hc a hamem s i]
    have hzmem : ∀ q, z j (J i (a q)) ∈ P.1 := fun q => (OOpMvB_mem (hz j P) _).1 (hJmem q)
    have hv := OOpMvG_val_sum P Finset.univ (fun q => z j (J i (a q))) si
      (fun q => PlaceValue P (z j (J i (a q)))) s (fun q _ => fontaineMazurCompatibleSystem₂_value hK (hzmem q))
      (fun q _ => fontaineMazurCompatibleSystem₂_value hK (hsP q))
    have h0 := hker (j, i)
    simp only at h0
    rw [h0] at hv
    have e1 := placeValue_eq hv
    have e0 : PlaceValue P (0 : K₁) = 0 := placeValue_eq (by simp)
    rw [e0] at e1
    refine (Finset.sum_congr rfl fun q _ => ?_).trans e1.symm
    rw [OOpMvB_ev hF (hz j P) (hJmem q)]
  have hL := inL_sub_movingPointsDivisor_of_jets_eq_zero hJ hadm (mem_riemannRochSpace_iff_inL₃.1 hfE) hjet
  obtain ⟨X, hX⟩ := fontaineMazurCompatibleSystem₂_div hF hne0
  refine ⟨X, hX, ?_⟩
  have hd := PadicSections.V.neg_le_of_isDivOf_of_inL (PadicSections.K.exists_isUnif_of_isFunField₄ hF) hX hL
  intro V
  have := hd V
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply,
    Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
  omega

end G
end PadicSections
