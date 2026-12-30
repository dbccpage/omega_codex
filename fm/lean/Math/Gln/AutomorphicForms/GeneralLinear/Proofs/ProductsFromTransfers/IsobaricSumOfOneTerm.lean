import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricSumOfOneTerm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

variable {k : Type} [Field k] [NumberField k]

theorem q_pos (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem core (A : satakeSystemTheory.CuspClosureRules k) (S : Finset (Pl k)) (m : Multiset (ℝ × Sys k)) :
    IsSum satakeSystemTheory S m → ∃ n, m.card ≤ n ∧ HasNonzeroEntriesOfCard S n (ev m) := by
  induction m using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, by simp, fun v _ => by simp [ev]⟩
  | cons x m ih =>
    intro h
    obtain ⟨n, hn, hs⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have hx := (h x (Multiset.mem_cons_self x m)).1
    obtain ⟨r, hr, hc⟩ := A.card S _ hx
    refine ⟨r + n, by rw [Multiset.card_cons]; omega, fun v hv => ?_⟩
    have e : ev (x ::ₘ m) v = (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ)) + ev m v := by
      simp [ev, Multiset.cons_bind]
    rw [e]
    refine ⟨by rw [Multiset.card_add, Multiset.card_map, hc v hv, (hs v hv).1], fun h0 => ?_⟩
    rcases Multiset.mem_add.1 h0 with h0 | h0
    · obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
      rcases mul_eq_zero.1 hz0 with h1 | h1
      · exact (A.nrm S _ hx v hv).2 z hz h1
      · exact (Real.rpow_pos_of_pos (q_pos v) x.1).ne' (by exact_mod_cast h1)
    · exact (hs v hv).2 h0

theorem main : RankinSelbergIntegrals.St_ok0 → St_a1 := fun ok k _ _ S m h => core (ok.api k) S m h

end GeneralLinearForms.Proofs₂.IsobaricSumOfOneTerm
