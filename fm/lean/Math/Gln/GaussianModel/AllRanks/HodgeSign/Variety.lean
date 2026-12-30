import Gln.GaussianModel.AllRanks.HodgeSign.Main02
import Gln.GaussianModel.AllRanks.HodgeSign.VarietyPowers
import Gln.GaussianModel.AllRanks.Families.TopDegree
import Gln.GaussianModel.AllRanks.LefschetzLift.Main

namespace Grand.Sign
open GaussianFoundations.Laurent QuaternionForms
variable {K E : Type} [OpField K] [Algebra ℚ K] [RamanujanBound.IsHard (lin K)] [AddCommGroup E] [Module ℚ E] {d : ℕ} {Y : Numbers E d}

theorem hasPowers (h : ∀ s : Finset E, ∃ (E₀ : Type) (_ : AddCommGroup E₀) (_ : Module ℚ E₀) (f : E₀ →+ E) (X : Variety K E₀ d), ↑s ⊆ Set.range f ∧
    ∃ c ≠ (0 : ℝ), (Y.comap f).num = c • X.numbers.num) : HasPowers Y := hasPowers_of_range fun s => by
  obtain ⟨E₀, _, _, f, X, sub, c, n, e⟩ := h s
  exact ⟨E₀, _, ‹_›, f, sub, nonempty_power_of_variety X (by rw [e]; simp [n]) (fun _ => X.top_mem_null) fun _ _ _ _ _ X V => X.lefschetz V⟩

end Grand.Sign
