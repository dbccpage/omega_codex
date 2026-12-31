import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.AutomorphismOfUnit
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_H_cyc {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) (σ : Au l)
    (hσ : ∀ (N : ℕ) (w : ℂ_[l]), w ^ l ^ (N + 1) = 1 → σ w = w ^ (PadicInt.toZModPow (N + 1) (u : ℤ_[l])).val) :
    cyclotomicCharacter ℂ_[l] l σ = u := by
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  cases n with
  | zero =>
    haveI : Subsingleton (ZMod (l ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero l)
    exact Subsingleton.elim _ _
  | succ N =>
    haveI : NeZero (l ^ (N + 1)) := ⟨(pow_pos (Fact.out : l.Prime).pos _).ne'⟩
    rw [cyclotomicCharacter.toZModPow]
    refine (modularCyclotomicCharacter.unique _ _ σ fun t ht => ?_).symm
    have ht' : (t : ℂ_[l]) ^ l ^ (N + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
    exact hσ N t ht'

theorem G1_H_onto {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) : ∃ σ : Au l, Iso σ ∧ chi σ = zc u := by
  obtain ⟨σ, hσ, h⟩ := G1_G_sigma u
  exact ⟨σ, hσ, by rw [chi, G1_H_cyc u σ h]⟩

theorem cyclotomicChar_map_pow {l : ℕ} [Fact l.Prime] (σ : Au l) (n : ℕ) : chi (σ ^ n) = chi σ ^ n := by
  simp only [chi, map_pow, Units.val_pow_eq_pow_val]

end PadicSections.G.SectionDatumSenTheory
