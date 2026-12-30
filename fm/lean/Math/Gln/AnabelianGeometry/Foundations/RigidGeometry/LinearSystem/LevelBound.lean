import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.DiscRestriction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.EvaluationConstants
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.UnitSeries
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem subset_rationalOffDiscSubring {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) :
    {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} ⊆ (RationalOffDiscSubring S : Set S.K) := fun x hx => ⟨hx.1, fun j n => hx.2.2 j n⟩
theorem subset_rationalOnDiscSubring {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) :
    {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} ⊆ (RationalOnDiscSubring S : Set S.K) := fun x hx => ⟨hx.1, fun j n => hx.2.2 j n⟩
theorem exists_gap_order_bound {r' : ℕ} {O : Type} [NormedCommRing O] (D : PolarGapData r' O) : ∃ G0 : ℕ, ∀ p ∈ D.Γ, p.2 < G0 :=
  ⟨D.Γ.sup fun p => p.2 + 1, fun p hp => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fun p : PolarIndex r' => p.2 + 1) hp)⟩
theorem exists_level_bound {r' : ℕ} (n n' G0 : ℕ) (ν : Fin (r' + 1) → ℤ) : ∃ q : ℕ, n + G0 ≤ q ∧ n' + G0 ≤ q ∧ (∀ j', (n : ℤ) + ν j' + G0 ≤ q) ∧
    (∀ j', (n' : ℤ) + ν j' + G0 ≤ q) ∧ (∀ j', (n : ℤ) + (0 : Fin (r' + 1) → ℤ) j' + G0 ≤ q) ∧ (∀ j', (n' : ℤ) + (0 : Fin (r' + 1) → ℤ) j' + G0 ≤ q) := by
  refine ⟨n + n' + (∑ j', (ν j').toNat) + G0, by omega, by omega, fun j' => ?_, fun j' => ?_, fun j' => ?_, fun j' => ?_⟩ <;>
  · have h1 : ν j' ≤ ((ν j').toNat : ℤ) := Int.self_le_toNat _
    have h2 : (ν j').toNat ≤ ∑ i, (ν i).toNat := Finset.single_le_sum (f := fun i => (ν i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
    have h2' : ((ν j').toNat : ℤ) ≤ ((∑ i, (ν i).toNat : ℕ) : ℤ) := by exact_mod_cast h2
    simp only [Pi.zero_apply, Nat.cast_add]
    omega
end PadicSections.G.LocalCurveModels.Q
