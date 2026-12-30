import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.ConjugateClasses
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.FrobeniusStability
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.TraceOne

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial Classical

variable (X : FrobeniusLevelData)

def ProdIndexEquiv (n : ℕ) [Fintype X.LevelGaloisGroup] : Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) ≃ X.LevelGaloisGroup × Fin n :=
  (Fintype.equivFin _).symm

def GaloisOrbitVector (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] {n : ℕ} (m : Fin n → X.A) :
    Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.LocalizationAtP hX :=
  fun k => algebraMap X.A _ (X.act (X.ProdIndexEquiv n k).1 (m (X.ProdIndexEquiv n k).2))

def GaloisOrbitSpan (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] {n : ℕ} (MM : Submodule X.Wk (Fin n → X.A)) :
    Submodule (X.LocalizationAtP hX) (Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.LocalizationAtP hX) :=
  Submodule.span _ (X.GaloisOrbitVector hX '' (MM : Set (Fin n → X.A)))

def ConjugateUnitInv (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] (x0 : Fin X.t → ℕ) (n : ℕ) :
    Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → (X.LocalizationAtP hX)ˣ :=
  fun k => (isUnit_algebraMap_act_twistUnit X hX x0 (X.ProdIndexEquiv n k).1).unit⁻¹

theorem conjugateUnitInv_val (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] (x0 : Fin X.t → ℕ) (n : ℕ) (k) :
    ((X.ConjugateUnitInv hX x0 n k : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) =
      algebraMap X.A _ (X.act (X.ProdIndexEquiv n k).1 (X.TwistUnitInv x0)) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [IsUnit.unit_spec, ← map_mul, ← map_mul, TwistUnitInv, IsUnit.mul_val_inv, map_one, map_one]

theorem twisted_frobenius_mem_galoisOrbitSpan (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] (n0 : ℕ) (x0 : Fin X.t → ℕ) {n : ℕ}
    (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M) (hT : X.IsThetaStable n0 x0 M)
    (x : Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.LocalizationAtP hX)
    (hx : x ∈ X.GaloisOrbitSpan hX (X.PolynomialSaturation M hM)) :
    (fun k => ((X.ConjugateUnitInv hX x0 n k : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) *
      X.LocalizedFrobeniusAlgHom hX n0 (x k)) ∈ X.GaloisOrbitSpan hX (X.PolynomialSaturation M hM) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨fun c => X.TwistUnitInv x0 * X.Dt.si^[n0] (m c),
      twisted_frobenius_mem_saturation X hX n0 x0 M hM hT m hm, ?_⟩
    funext k
    simp only [GaloisOrbitVector]
    rw [conjugateUnitInv_val, localizedFrobeniusAlgHom_apply, localizedFrobeniusPow_alg, ← act_si_iterate_comm X hX, ← map_mul,
      map_mul]
  | zero =>
    have : (fun k => ((X.ConjugateUnitInv hX x0 n k : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) *
        X.LocalizedFrobeniusAlgHom hX n0 ((0 : Fin _ → X.LocalizationAtP hX) k)) = 0 := by
      funext k; simp
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun k => ((X.ConjugateUnitInv hX x0 n k : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) *
        X.LocalizedFrobeniusAlgHom hX n0 ((x + y) k)) =
        (fun k => ((X.ConjugateUnitInv hX x0 n k : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) *
          X.LocalizedFrobeniusAlgHom hX n0 (x k)) +
        (fun k => ((X.ConjugateUnitInv hX x0 n k : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) *
          X.LocalizedFrobeniusAlgHom hX n0 (y k)) := by
      funext k; simp [mul_add]
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : (fun k => ((X.ConjugateUnitInv hX x0 n k : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) *
        X.LocalizedFrobeniusAlgHom hX n0 ((a • x) k)) =
        X.LocalizedFrobeniusAlgHom hX n0 a • (fun k => ((X.ConjugateUnitInv hX x0 n k : (X.LocalizationAtP hX)ˣ) :
          X.LocalizationAtP hX) * X.LocalizedFrobeniusAlgHom hX n0 (x k)) := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hx

def GaloisPermAction (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] {n : ℕ} (γ : X.LevelGaloisGroup)
    (x : Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.LocalizationAtP hX) :
    Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.LocalizationAtP hX :=
  fun k => X.LocalizedGaloisAction hX γ (x ((X.ProdIndexEquiv n).symm (γ⁻¹ * (X.ProdIndexEquiv n k).1,
    (X.ProdIndexEquiv n k).2)))

theorem galoisPermAction_mem (hX : X.IsFrobeniusLevelData) [Fintype X.LevelGaloisGroup] {n : ℕ} (MM : Submodule X.Wk (Fin n → X.A))
    (γ : X.LevelGaloisGroup) (x : Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.LocalizationAtP hX)
    (hx : x ∈ X.GaloisOrbitSpan hX MM) : X.GaloisPermAction hX γ x ∈ X.GaloisOrbitSpan hX MM := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨m, hm, ?_⟩
    funext k
    simp only [GaloisPermAction, GaloisOrbitVector, Equiv.apply_symm_apply, localizedGaloisAction_alg]
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
  | zero =>
    have : X.GaloisPermAction hX (n := n) γ (0 : Fin (Fintype.card (X.LevelGaloisGroup × Fin n)) → X.LocalizationAtP hX) = 0 := by
      funext k; simp [GaloisPermAction]
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : X.GaloisPermAction hX γ (x + y) = X.GaloisPermAction hX γ x + X.GaloisPermAction hX γ y := by
      funext k; simp [GaloisPermAction]
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : X.GaloisPermAction hX γ (a • x) = X.LocalizedGaloisAction hX γ a • X.GaloisPermAction hX γ x := by
      funext k; simp [GaloisPermAction]
    rw [this]
    exact Submodule.smul_mem _ _ hx

end FrobeniusLevelData
end Hzk
end G
end PadicSections
