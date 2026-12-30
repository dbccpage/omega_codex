import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TraceIdentity.FrobeniusSum
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AlternatingSum.Sums
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DeformationFlag.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PseudocharacterLifting.NyssenRouquier
namespace ArtinAllFields.EF.RankInduction₂
open Gal
variable {G R k ι : Type} [Group G] [CommRing R] [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] {T T' : G → R} {m n : ℕ}

theorem frobSum_map {R' : Type} [CommRing R'] (f : R →+* R') (g) : f (frobSum T m g) = frobSum (f ∘ T) m g := ArtinAllFieldsProofs.AlternatingSumFacts.map' f T m g
theorem frobSum_comp {H : Type} [Group H] (f : H →* G) (g) : frobSum (T ∘ f) m g = frobSum T m (f ∘ g) := ArtinAllFieldsProofs.AlternatingSumFacts.comp' f (map_mul f) T m g
theorem frobSum_twist (χ : G →* R) (g) : frobSum (fun x => χ x * T x) m g = (∏ i, χ (g i)) * frobSum T m g := ArtinAllFieldsProofs.AlternatingSumFacts.twist' χ T m g
theorem frobSum_one : frobSum T m 1 = ∏ i ∈ Finset.range m, (T 1 - i) := ArtinAllFieldsProofs.AlternatingSumFacts.one' T m
theorem frobSum_mono (h : frobSum T m = 0) (l : m ≤ n) : frobSum T n = 0 := ArtinAllFieldsProofs.AlternatingSumFacts.mono' h l
theorem frobSum_add (g) : frobSum (T + T') m g =
    ∑ J : Finset (Fin m), frobSum T _ (g ∘ J.orderEmbOfFin rfl) * frobSum T' _ (g ∘ Jᶜ.orderEmbOfFin rfl) := ArtinAllFieldsProofs.AlternatingSumFacts.add' T T' m g
theorem frobSum_trace (ρ : G →* Matrix ι ι R) (h : Fintype.card ι < m) : frobSum (fun g => (ρ g).trace) m = 0 :=
  ArtinAllFieldsProofs.FrobeniusSumDeterminant.frobSum_trace_eq_zero ρ h

theorem exists_cocycle (ρ : G →* Matrix ι ι k) (s : Submodule.span k (Set.range ρ) = ⊤) (τ : G → k) (c : ∀ g h, τ (g * h) = τ (h * g))
    (H : frobSum (fun g => (.inl (ρ g).trace + .inr (τ g) : DualNumber k)) (Fintype.card ι + 1) = 0) :
    ∃ d : G → Matrix ι ι k, (∀ g h, d (g * h) = d g * ρ h + ρ g * d h) ∧ (∀ g, (d g).trace = τ g) ∧
      ∀ i j, (fun g => d g i j) ∈ Submodule.span k {f | ∃ x, f = (fun g => τ (x * g)) ∨ f = fun g => (ρ (x * g)).trace} :=
  ArtinAllFieldsProofs.NyssenRouquierDualNumbers.main ρ s τ c H (fun _ => frobSum_one)

theorem exists_flag {up : Bool} (ρ : G →* Mat n k) (s : Submodule.span k (Set.range ρ) = Gal.tri n k up) (d : G → Mat n k)
    (hd : ∀ g h, d (g * h) = d g * ρ h + ρ g * d h) (ψ : G → Fin (n + 1) → k) (hψ : ∀ g h, ψ (g * h) = ψ g + ψ h)
    (H : ∀ g, (d g).trace = ∑ i, ψ g i * ρ g i i) :
    ∃ x : Mat n k, ∀ g, d g + ρ g * x - x * ρ g ∈ Gal.tri n k up ∧ ∀ i, (d g + ρ g * x - x * ρ g) i i = ψ g i * ρ g i i :=
  ArtinAllFieldsProofs.DeformationInvariantFlag.exists_flag ρ s d hd ψ hψ H

end ArtinAllFields.EF.RankInduction₂
