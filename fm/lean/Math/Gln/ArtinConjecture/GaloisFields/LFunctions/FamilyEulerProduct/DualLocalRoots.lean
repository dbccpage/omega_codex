import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.LocalDivisibility
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.TensorDual
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DualEulerProductMatch
open LocalCorrespondence (lf WD)
open ArtinGalois.Par

section loc
variable {x : LocalCorrespondence.LF}

theorem rt_cast_eq {n n' : ℕ} (h : n = n') (V : WD x n) (Φ : x.W) :
    ArtinGaloisProofs.a12_l1d.rt (h ▸ V : WD x n') Φ = ArtinGaloisProofs.a12_l1d.rt V Φ := by
  subst h; rfl

theorem small_cast {n n' : ℕ} (h : n = n') {V : WD x n} (hV : SmallF V) : SmallF (h ▸ V : WD x n') := by
  subst h; exact hV

theorem dual_uncast {n n' : ℕ} (h : n = n') {V : WD x n} {U : WD x n'} (hd : (h ▸ V : WD x n').IsDual U) :
    V.IsDual (h.symm ▸ U : WD x n) := by
  subst h; exact hd

theorem isTensor_of_cast {a a' b b' l : ℕ} (e1 : a = a') (e2 : b = b') {A : WD x a'} {B : WD x b} {C : WD x l}
    (h : (e1.symm ▸ A : WD x a).IsTensorProductWD (e2 ▸ B : WD x b') C) : A.IsTensorProductWD B C := by
  subst e1; subst e2; exact h

theorem Linv_eq_of_isTen {n m l l' : ℕ} {A : WD x n} {B : WD x m} {C : WD x l} {C' : WD x l'} (h : A.IsTensorProductWD B C)
    (h' : A.IsTensorProductWD B C') (Φ : x.W) (s : ℂ) : C.WeilDeligneLFactorInv Φ s = C'.WeilDeligneLFactorInv Φ s := by
  obtain rfl : l = l' := h.1.trans h'.1.symm
  rw [ArtinGaloisProofs.a12_l1d.Linv_eq_prod_rt, ArtinGaloisProofs.a12_l1d.Linv_eq_prod_rt, ArtinGaloisProofs.a12_l1d.rt_eq_of_iso (ArtinGaloisProofs.LocalParameterResInd.isTensor_unique₂ h h')]

theorem roots_dual_eq_map_conj {n : ℕ} {U U' : WD x n} (hU : SmallF U) (hU' : SmallF U') (hd : U.IsDual U') {Φ : x.W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) : ArtinGaloisProofs.a12_l1d.rt U' Φ = (ArtinGaloisProofs.a12_l1d.rt U Φ).map (starRingEnd ℂ) := by
  have h1 := ArtinGaloisProofs.a12_l1d.conj_frobeniusRoots_le_dual hU hd hΦ
  have h2 := ArtinGaloisProofs.a12_l1d.conj_frobeniusRoots_le_dual hU' (ArtinGaloisProofs.LocalParameterResInd.dual_symm hd) hΦ
  have c2 := Multiset.card_le_card h2
  rw [Multiset.card_map] at c2
  exact (Multiset.eq_of_le_of_card_le h1 (by rw [Multiset.card_map]; exact c2)).symm

theorem dual_irr {n : ℕ} {V U : WD x n} (hd : V.IsDual U) (hV : V.Irr) : U.Irr := by
  obtain ⟨B, -, hB⟩ := hd
  refine ⟨hV.1, fun S hS => ?_⟩
  let T : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {a | ∀ b ∈ S, a ⬝ᵥ (B.val *ᵥ b) = 0}
      add_mem' := fun {a a'} ha ha' b hb => by rw [add_dotProduct, ha b hb, ha' b hb, add_zero]
      zero_mem' := fun b _ => zero_dotProduct _
      smul_mem' := fun c a ha b hb => by rw [smul_dotProduct, ha b hb, smul_zero] }
  have key : ∀ w, (V.ρ w)ᵀ * B.val = B.val * U.ρ w⁻¹ := fun w => by
    calc (V.ρ w)ᵀ * B.val = (V.ρ w)ᵀ * B.val * (U.ρ w * U.ρ w⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
      _ = B.val * U.ρ w⁻¹ := by rw [← Matrix.mul_assoc, hB w]
  have hT : ∀ w, ∀ a ∈ T, V.ρ w *ᵥ a ∈ T := fun w a ha b hb => by
    show (V.ρ w *ᵥ a) ⬝ᵥ (B.val *ᵥ b) = 0
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, key, ← mulVec_mulVec]
    exact ha _ (hS w⁻¹ b hb)
  rcases hV.2 T hT with h0 | h0
  · right
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    let c : Fin n → ℂ := fun i => f (Pi.single i 1)
    have hfc : ∀ b, f b = c ⬝ᵥ b := fun b => by
      calc f b = f (∑ i, b i • Pi.single i (1 : ℂ)) := by
            congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
        _ = c ⬝ᵥ b := by simp [map_sum, map_smul, dotProduct, c, mul_comm]
    have ha : c ᵥ* B⁻¹.val ∈ T := fun b hb => by
      rw [dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one, ← hfc]
      exact hle hb
    rw [h0, Submodule.mem_bot] at ha
    have hc : c = 0 := by
      have := congrArg (· ᵥ* B.val) ha
      simpa [vecMul_vecMul, Units.inv_mul, vecMul_one] using this
    apply hf0
    ext i
    simpa [c] using congrFun hc i
  · left
    rw [eq_bot_iff]
    intro b hb
    have hz : ∀ a, a ⬝ᵥ (B.val *ᵥ b) = 0 := fun a => (h0 ▸ Submodule.mem_top : a ∈ T) b hb
    have hBb : B.val *ᵥ b = 0 := funext fun i => by simpa [single_dotProduct] using hz (Pi.single i 1)
    rw [Submodule.mem_bot]
    have := congrArg (B⁻¹.val *ᵥ ·) hBb
    simpa [mulVec_mulVec, Units.inv_mul] using this
end loc
end ArtinGaloisProofs.DualEulerProductMatch
