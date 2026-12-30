import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.CommutingOperatorsEigenvector
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground

theorem aux (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (ι : Type) (T : ι → Module.End ℂ V), Module.finrank ℂ V = n →
    (∀ a b, Commute (T a) (T b)) → ∃ x : V, x ≠ 0 ∧ ∃ c : ι → ℂ, ∀ a, T a x = c a • x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ ι T hn hcomm
    by_cases h : ∀ a, ∃ c : ℂ, ∀ x, T a x = c • x
    · choose c hc using h
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      exact ⟨x, hx, c, fun a => hc a x⟩
    · push_neg at h
      obtain ⟨a, ha⟩ := h
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T a)
      have hbot : (T a).eigenspace μ ≠ ⊥ := hμ
      have htop : (T a).eigenspace μ ≠ ⊤ := fun ht => by
        obtain ⟨x, hx⟩ := ha μ
        exact hx (Module.End.mem_eigenspace_iff.1 (ht ▸ Submodule.mem_top))
      have hinv : ∀ b, ∀ x ∈ (T a).eigenspace μ, T b x ∈ (T a).eigenspace μ := fun b x hx => by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have : T a (T b x) = T b (T a x) := congrArg (fun f : Module.End ℂ V => f x) (hcomm a b).eq
        rw [this, hx, map_smul]
      haveI : Nontrivial ((T a).eigenspace μ) := Submodule.nontrivial_iff_ne_bot.2 hbot
      obtain ⟨x, hx, c, hc⟩ := ih _ (hn ▸ Submodule.finrank_lt htop) ((T a).eigenspace μ) ι (fun b => (T b).restrict (hinv b)) rfl (fun b b' => by
        refine LinearMap.ext fun x => Subtype.ext ?_
        exact congrArg (fun f : Module.End ℂ V => f x.1) (hcomm b b').eq)
      exact ⟨x.1, fun h0 => hx (Subtype.ext h0), c, fun b => congrArg Subtype.val (hc b)⟩

theorem main : CommutingJointEigenvector := fun V _ _ _ _ ι T h => aux _ V ι T rfl h

end GeneralLinearForms.Proofs₂.CommutingOperatorsEigenvector
