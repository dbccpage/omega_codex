import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CharacterTwist
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem isRankinSelbergRootsPoles_of_logDerivative {S : Finset (P ka K)} {M : Sat ka K Om} {B B' : Multiset Om} (h0 : 0 ∉ B) (L : PowerSeries Om)
    (hL : PowerSeries.constantCoeff L = 1)
    (e1 : PowerSeries.X * PowerSeries.derivative (R := Om) L = L * PowerSeries.mk fun n => if n = 0 then 0 else M.sn (sS S) n)
    (e2 : PowerSeries.X * PowerSeries.derivative (R := Om) L = L * PowerSeries.mk fun m => if m = 0 then 0 else DoubleCosetMass.ps B' m - DoubleCosetMass.ps B m) :
    M.IsPartialLFunction₄ (sS S) B B' := by
  have hL0 : L ≠ 0 := fun h => by rw [h, map_zero] at hL; exact zero_ne_one hL
  have e := mul_left_cancel₀ hL0 (e1.symm.trans e2)
  refine ⟨h0, fun n hn => ?_⟩
  have := congrArg (PowerSeries.coeff n) e
  simp only [PowerSeries.coeff_mk, if_neg (show n ≠ 0 by omega)] at this
  exact this

theorem sat_mul_comm (A A' : Sat ka K Om) : A.mul A' = A'.mul A := by
  funext V
  simp only [Sat.mul]
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]

theorem exists_place_not_mem (hF : Finite ka) (hK : B.IsFunField ka K) (S : Finset (P ka K)) : ∃ V : P ka K, V ∉ S := by
  have := PadicSections.G.FunctionFieldLFunctionRoots.infPl_holds ka K hK
  exact Infinite.exists_notMem_finset S

theorem card_satake_of_cuspidal {sq : Om} {S : Finset (P ka K)} {A : Sat ka K Om} {k : ℕ} (h : Cusp k sq (sS S) A) {V : P ka K} (hV : V ∉ S) :
    (A V).card = k := by
  obtain ⟨-, φ, N, -, -, hE⟩ := h
  exact ((hE V (val_mem_sS_iff_mem.not.2 hV)).2).1
end PadicSections.G.FunctionFieldLanglands.B2
