import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.SubgroupStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.NormBounds

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Matrix B CurveTraceFormula GeometricTowerFields

def TraceSqEqFourOfPowFixedRowVector : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)), A.det = 1 →
    (∀ i k, ‖A i k - (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i k‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
    ∀ w : Fin 2 → EllAdicAlgClosure l, w ≠ 0 → ∀ N : ℕ, 1 ≤ N → w ᵥ* (A ^ N) = w → A.trace ^ 2 = 4

theorem exists_pow_mem_of_finite_cosets {G Γ : Type} [Group G] [Fintype Γ] (U : Subgroup G) (lift : Γ → G)
    (Bs : Set G) (hB : ∀ g ∈ Bs, ∀ n : ℕ, g ^ n ∈ Bs) (hs : ∀ σ ∈ Bs, ∃ γ, (lift γ)⁻¹ * σ ∈ U)
    (g : G) (hg : g ∈ Bs) : ∃ N : ℕ, 1 ≤ N ∧ g ^ N ∈ U := by
  have h : ∀ i : Fin (Fintype.card Γ + 1), ∃ γ, (lift γ)⁻¹ * g ^ (i : ℕ) ∈ U :=
    fun i => hs _ (hB g hg i)
  choose γf hγf using h
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt γf (by simp)
  have key : ∀ a b : Fin (Fintype.card Γ + 1), (a : ℕ) < b → γf a = γf b →
      ∃ N : ℕ, 1 ≤ N ∧ g ^ N ∈ U := by
    intro a b hlt he
    refine ⟨b - a, by omega, ?_⟩
    have h1 := hγf a
    have h2 := hγf b
    rw [he] at h1
    have hb : g ^ (b : ℕ) = g ^ (a : ℕ) * g ^ ((b : ℕ) - a) := by
      rw [← pow_add]; congr 1; omega
    have : g ^ ((b : ℕ) - a) = ((lift (γf b))⁻¹ * g ^ (a : ℕ))⁻¹ * ((lift (γf b))⁻¹ * g ^ (b : ℕ)) := by
      rw [hb]; group
    rw [this]; exact U.mul_mem (U.inv_mem h1) h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key a b h heq
  · exact key b a h heq.symm

theorem dualInvariantsVanishOpen_barPow {K : Type} [Field K] (p : ℕ) (g : HE.GK K) (hg : g ∈ HE.barPart p ⊤)
    (n : ℕ) : g ^ n ∈ HE.barPart p ⊤ := by
  refine ⟨Subgroup.mem_top _, fun x hx => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hg.2 x hx, ih]

theorem dualInvariantsVanishOpen_W0mul {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (a b : HE.GK C) :
    normalizedRepMatrix j W s (a * b) = normalizedRepMatrix j W s a * normalizedRepMatrix j W s b := by
  ext i k
  simp only [normalizedRepMatrix, map_mul, mul_inv, Units.val_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem dualInvariantsVanishOpen_W0pow {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (g : HE.GK C) (n : ℕ) :
    normalizedRepMatrix j W s (g ^ n) = normalizedRepMatrix j W s g ^ n := by
  induction n with
  | zero =>
    ext i k
    simp [normalizedRepMatrix, Matrix.one_apply]
  | succ n ih => rw [pow_succ, dualInvariantsVanishOpen_W0mul, ih, pow_succ]

end FunctionFieldLFunctionRoots
end G
end PadicSections
