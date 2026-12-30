import Gln.GaussianModel.AllRanks.HodgeSign.RegularityAssumptions
import Gln.GaussianModel.AllRanks.EntryTimes.HodgeClass

namespace Grand.HodgeSignConclusion

open Limit Tube Entry Filter Grand.HodgeSignConclusion.Frame

variable {n : ℕ} [HasField n] {P : Type} [Setting n P]

theorem Base.x_of_sharp (B : Base P) {p : P} (s : z p = 0) : B.frame.x p = (chain p).total (.sym B.M) (exactCut _ 0 0) := by
  simp only [frame, firstClass, Tube.hodge]
  exact total_congr (by simp [zeroMass_zero, (isBump_round one_pos).zero]) fun t _ => by simp [zeroMass_sharp (isSharp_of_z s _ _), (isBump_round one_pos).zero]

theorem Base.exact (B : Base P) : ∀ᶠ T₀ in atTop, ∀ T, ∃ y, Reg (B.frame.std 1 T₀ nat) y ∧ B.frame.Exact nat T y := by
  obtain ⟨ψ, s, ψ0, ψ1⟩ := exists_shape n
  obtain ⟨C, hC⟩ := exists_exactHodge P (.sym B.M) s.support s.transform ψ0 ψ1
  obtain ⟨r, τ, br, c, h⟩ := B.dictionary 1 nat
  filter_upwards [h, B.thin_stay (br.big.pow C) (B.frame.both 1 nat)] with T₀ h t T
  obtain ⟨H, u, a, b, ρ, J, ε, sH, su, d, ba, bb, bρ, bJ, nε, l, e, thin⟩ := hC (br.max (Bounded.self.big.pow T))
  exact ⟨u, h s ba bb bρ (fun i => le_sup_left.trans (l i).2) (thin_majorant_iff.2 sH)
    ((Thin.intro bJ nε fun i p m => thin i p _ le_sup_left _ (c i p m).1 ((c i p m).2 _ le_rfl)).trans t) (thin_majorant_iff.2 su) d,
    thin_zero_iff.2 ⟨ε, nε, fun i p m => (congrArg (|_ - ·|) (B.x_of_sharp m.1)).trans_le (e i p m.1 (Omega_mono le_sup_right m.2))⟩⟩

end Grand.HodgeSignConclusion
