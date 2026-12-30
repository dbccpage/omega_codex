import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.PrimePower

open NumberField IsDedekindDomain RamanujanSelberg Complex

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlaceNormsFirst
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces

theorem main : St_q1 := by
  intro k _ _
  have hex : ∀ p : {p : ℕ // p.Prime}, ∃ v : Pl k, ((p : ℕ) : 𝓞 k) ∈ v.asIdeal :=
    fun p => exists_place p.1 p.2
  choose f hf using hex
  have hfa : ∀ p : {p : ℕ // p.Prime}, ∃ a, 1 ≤ a ∧ Ideal.absNorm (f p).asIdeal = (p : ℕ) ^ a :=
    fun p => norm_pow p.1 p.2 (f p) (hf p)
  have hinj : Function.Injective f := by
    intro p1 p2 h
    obtain ⟨a, ha, ea⟩ := hfa p1
    obtain ⟨b, hb, eb⟩ := hfa p2
    rw [h, eb] at ea
    exact Subtype.ext (pp p2.2 p1.2 hb ea).symm
  have hinfP : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  refine ⟨fun v => ?_, Infinite.of_injective f hinj, fun S u hS => ?_⟩
  · have : 2 ≤ Ideal.absNorm v.asIdeal := one_lt_norm v
    show (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)
    exact_mod_cast this
  · by_contra hu
    have hfin : {p | f p ∈ S}.Finite := S.finite_toSet.preimage hinj.injOn
    have hinfA : {p | f p ∉ S}.Infinite := by
      have := hfin.infinite_compl
      simpa [Set.compl_ofPred] using this
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := hinfA.nontrivial
    obtain ⟨a, ha, ea⟩ := hfa p1
    obtain ⟨b, hb, eb⟩ := hfa p2
    have pos : ∀ v : Pl k, (0 : ℝ) < q v := fun v => by
      have := one_lt_norm v
      show (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ)
      exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)
    obtain ⟨n1, e1⟩ := L_exp (q (f p1)) (pos _) u (hS _ hp1)
    obtain ⟨n2, e2⟩ := L_exp (q (f p2)) (pos _) u (hS _ hp2)
    have e1' : Real.log ((((p1 : ℕ) ^ a : ℕ)) : ℝ) * u = n1 * (2 * Real.pi) := by
      rw [← ea]; exact e1
    have e2' : Real.log ((((p2 : ℕ) ^ b : ℕ)) : ℝ) * u = n2 * (2 * Real.pi) := by
      rw [← eb]; exact e2
    exact log_primePow_incommensurable p1.2 p2.2 (fun h => hne (Subtype.ext h)) ha hb hu e1' e2'

end GeneralLinearForms.Proofs₂.PlaceNormsFirst
