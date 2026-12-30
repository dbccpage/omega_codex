import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FrobeniusSemilinear.FixedVectorCount
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.FrobeniusSemilinear.SurjectiveInjective

namespace PadicSections
namespace G

theorem card_fixed_le_pow_and_eq_iff_injective (p : ℕ) (hp : p.Prime) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] :
    ∀ (n : ℕ) (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W],
      Module.finrank k W = n → ∀ ψ : W →+ W, (∀ (c : k) (w : W), ψ (c ^ p • w) = c • ψ w) →
        Finite {w : W // ψ w = w} ∧ Nat.card {w : W // ψ w = w} ≤ p ^ n ∧
          (Nat.card {w : W // ψ w = w} = p ^ n ↔ Function.Injective ψ) := by
  have := Fact.mk hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ _ hn ψ hs
  by_cases hinj : Function.Injective ψ
  · obtain ⟨hf, hc⟩ := card_fixed_eq_pow_finrank_of_bijective p k W hp ψ hinj hs
    rw [hn] at hc
    exact ⟨hf, hc.le, ⟨fun _ => hinj, fun _ => hc⟩⟩
  · let R : Submodule k W :=
      { carrier := Set.range ψ
        add_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a + b, map_add ψ a b⟩
        zero_mem' := ⟨0, map_zero ψ⟩
        smul_mem' := by
          rintro c _ ⟨a, rfl⟩
          exact ⟨c ^ p • a, hs c a⟩ }
    have hR : R ≠ ⊤ := by
      intro hR
      apply hinj
      refine injective_of_surjective_of_inv_frobenius_semilinear p k W hp ψ hs fun v => ?_
      have : v ∈ R := by rw [hR]; exact Submodule.mem_top
      exact this
    have hlt : Module.finrank k R < n := hn ▸ Submodule.finrank_lt hR
    let ψR : R →+ R :=
      { toFun := fun x => ⟨ψ x, ⟨x, rfl⟩⟩
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp }
    have hsR : ∀ (c : k) (x : R), ψR (c ^ p • x) = c • ψR x := fun c x =>
      Subtype.ext (by simp [ψR, hs])
    obtain ⟨hf, hle, -⟩ := ih _ hlt R rfl ψR hsR
    let T : {w : W // ψ w = w} ≃ {x : R // ψR x = x} :=
      { toFun := fun w => ⟨⟨w.1, ⟨w.1, w.2⟩⟩, Subtype.ext w.2⟩
        invFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : Nat.card {w : W // ψ w = w} < p ^ n := by
      rw [Nat.card_congr T]
      exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right hp.one_lt hlt)
    exact ⟨Finite.of_equiv _ T.symm, hcard.le, ⟨fun h => absurd h hcard.ne, fun h => absurd h hinj⟩⟩

end G
end PadicSections
