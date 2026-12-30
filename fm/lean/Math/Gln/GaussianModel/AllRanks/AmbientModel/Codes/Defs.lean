import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

noncomputable section
namespace Grand
open GaussianFoundations Maass RankTwoForms.Planes Filter Real
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {ι : Type} [Finite ι]

def mostPrimes : Filter Nat.Primes :=
  .comk (fun s => ∃ C : ℝ, ∀ S : Finset Nat.Primes, ↑S ⊆ s → ∑ p ∈ S, log (p : ℕ) / (p : ℕ) ≤ C) ⟨0, by simp⟩
    (fun _ ⟨C, h⟩ _ l => ⟨C, fun S k => h S (k.trans l)⟩) fun s ⟨C, h⟩ _ ⟨D, k⟩ => ⟨C + D, fun S l => by
      classical
      rw [← S.sum_filter_add_sum_filter_not (· ∈ s)]; exact add_le_add (h _ fun _ m => (Finset.mem_filter.1 m).2)
        (k _ fun _ m => (l (Finset.mem_filter.1 m).1).resolve_left (Finset.mem_filter.1 m).2)⟩

def HasPositivePrimeWeight (P : Set Nat.Primes) : Prop := ∃ ℓ : ℝ, ∃ c > (0 : ℝ), ∀ᶠ T in atTop, ∃ S : Finset Nat.Primes,
  (∀ p ∈ S, p ∈ P ∧ log (p : ℕ) ∈ Set.Ico T (T + ℓ)) ∧ c ≤ ∑ p ∈ S, log (p : ℕ) / (p : ℕ)

def splitPrimes (W : AllFields τ L) (S : Set Qbar) : Set Nat.Primes := {p | ∀ c ∈ S, Fermat (W.Integral (W.splitting.div p)) p c}

structure Precode (W : AllFields τ L) (P : Set Nat.Primes) (A : ℝ → L.Sub ι) : Prop where
  cheap : ∀ ε > 0, ∃ C, ∀ ξ, ∃ X, Bdl X ∧ dist X (A ξ) ≤ ε ∧ ht X ≤ C * exp ξ
  crosses : ∀ ε > 0, ∃ h > 0, ∀ ξ, ∀ᶠ p in mostPrimes, p ∈ P →
    distAt ((h * exp ξ * (log (p : ℕ) / (p : ℕ))) • W.splitting.div p) (A ξ) (A (ξ - log (p : ℕ))) ≤ ε

end Grand
