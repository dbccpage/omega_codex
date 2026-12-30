import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuadraticCharacter
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticCharacterTrivialForm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

section cos
variable {H : Type} [Group H] (K : Subgroup H) (f : H → ℂ) (hf : ∀ x, ∀ κ ∈ K, f (x * κ) = f x)
include hf
theorem f_out (x : H) : f ((x : H ⧸ K).out) = f x := by
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hκ, hf x κ κ.2]
theorem sum_one (z : H) (hz : ∀ x, z * x = x * z) : ∑ᶠ h ∈ MulAction.orbit K (z : H ⧸ K), f h.out = f z := by
  have : MulAction.orbit K (z : H ⧸ K) = {(z : H ⧸ K)} := by
    ext h
    constructor
    · rintro ⟨κ, rfl⟩
      show ((((κ : H) * z : H)) : H ⧸ K) = (z : H ⧸ K)
      rw [← hz, QuotientGroup.eq]; simp
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [this, finsum_mem_singleton, f_out K f hf]
end cos

section mats
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem scalar_mul_comm (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((diagonal fun c : Fin n => if c.val < n then (t : R) else 1) * g.val) a b = (g.val * diagonal fun c : Fin n => if c.val < n then (t : R) else 1) a b
  rw [mul_diagonal, diagonal_mul, if_pos a.isLt, if_pos b.isLt, mul_comm]
end mats

section more
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem dia_zero_eq_one₃ (t : Rˣ) : (blockScalarDiagonal 0 t : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show (diagonal fun c : Fin n => if c.val < 0 then (t : R) else 1) = 1
  rw [← diagonal_one]; congr 1
end more

theorem main : RankOneArchimedeanLists → GammaMultiplicativity.St_triv → TrivialFormParameterLists := by
  intro hil _ k _ _ _ _ 𝕜 _ _ _ ι _ A μ hμ
  have hc : IsCuspForm (fun _ : G k 1 => (1 : ℂ)) :=
    ⟨continuous_const, fun _ _ => rfl, fun _ => ⟨1, fun _ => by simp⟩, ⟨1, fun _ => by simp⟩, fun i h0 h1 => absurd h1 (by omega), fun h => by
      have := congrFun h 1; simp at this⟩
  set f : Form k := ⟨1, one_pos, _, hc⟩ with hf
  have hS : ∀ u, Sat u f.φ {1} := fun u => by
    refine ⟨rfl, fun _ _ _ => rfl, fun ϖ _ i hi g => ?_⟩
    unfold hecke
    have h1 : ∀ z : GL (Fin 1) (u.adicCompletion k), (∀ x, z * x = x * z) → ∑ᶠ h ∈ MulAction.orbit (KO u 1) (z : _ ⧸ KO u 1), f.φ (g * finitePlaceEmbedding u h.out) = 1 := fun z hz =>
      sum_one (KO u 1) (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) z hz
    have hi' : i ≤ 1 := hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
    · rw [dia_zero_eq_one₃, h1 1 (fun x => by simp)]
      show (1 : ℂ) = _ * _ * 1
      simp [Multiset.esymm]
    · have e1 : ({1} : Multiset ℂ).esymm 1 = 1 := by simp [Multiset.esymm, Multiset.powersetCard_one]
      rw [h1 _ (scalar_mul_comm ϖ), e1]
      show (1 : ℂ) = (√(q u) : ℂ) ^ (1 * (1 - 1)) * 1 * 1
      simp
  refine ⟨f, rfl, hS, hil k 𝕜 ι A μ f (fun _ => (0, 0)) hμ rfl fun i t g => ?_⟩
  show (1 : ℂ) = ArchimedeanWhittaker.ch (0, 0) (dt t) * 1
  simp [ArchimedeanWhittaker.ch]

end GeneralLinearForms.Proofs₂.QuadraticCharacterTrivialForm
