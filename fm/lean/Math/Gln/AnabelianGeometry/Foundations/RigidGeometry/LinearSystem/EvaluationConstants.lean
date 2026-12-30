import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.BoundedOrder
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Coefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section C1
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r} {S' : Sv P r'}

theorem psi_const₃ (W : DoubleSeries S S') (s : ℂ_[l]) : W.ψ (S'.C.c s) = W.C.c (S.C.c s) := by
  apply DeL.eq_of_laurent_coeff_eq W.C.toLr
  funext j i
  rw [W.ok.2, S'.C.cs, W.C.cs]
  split_ifs <;> simp

theorem series_eval_one (j : Fin (r + 1)) (z : ℂ_[l]) : S.C.ev 1 j z = 1 := by
  unfold Lr.ev
  have h1 : (1 : S.K) = S.C.c 1 := (map_one _).symm
  rw [h1]
  simp only [S.C.cs]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

theorem series_eval_zero (j : Fin (r + 1)) (z : ℂ_[l]) : S.C.ev 0 j z = 0 := by
  unfold Lr.ev; simp

theorem doubleSeries_eval_one (W : DoubleSeries S S') (j : Fin (r + 1)) (z : ℂ_[l]) : PT_ev W 1 j z = 1 := by
  unfold PT_ev
  have hf : (fun j' n => S.C.ev (W.C.co 1 j' n) j z) = S'.C.co 1 := by
    funext j' n
    have h1 : (1 : W.K) = W.C.c 1 := (map_one _).symm
    have h2 : (1 : S'.K) = S'.C.c 1 := (map_one _).symm
    rw [h1, h2, W.C.cs, S'.C.cs]
    split_ifs
    · exact series_eval_one j z
    · exact series_eval_zero j z
  rw [hf]
  apply DeL.eq_of_laurent_coeff_eq S'.C.toLr
  exact Classical.epsilon_spec (p := fun x => S'.C.co x = S'.C.co 1) ⟨1, rfl⟩
end C1
end PadicSections.G.LocalCurveModels.Q
