import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.ChebotarevWeilReciprocity

noncomputable section

namespace PadicSections
namespace G
namespace ClosureCharP

open HE

theorem clChar {p : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [CharP ka p] [Field K]
    [Algebra ka K] : CharP (Cl K) p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

theorem natCast_ev {K : Type} [Field K] (D : Datum K) (i : ℕ) (u : ValuationSubring (Cl K))
    (h1 : D.ev i u 1 = 1)
    (hadd : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y) :
    ∀ n : ℕ, D.ev i u (n : D.Om) = (n : Cl K) := by
  intro n
  induction n with
  | zero =>
    have h := hadd 0 (D.R i).zero_mem 0 (D.R i).zero_mem
    simp only [add_zero] at h
    simp only [Nat.cast_zero]
    have : D.ev i u 0 + D.ev i u 0 - D.ev i u 0 = D.ev i u 0 - D.ev i u 0 := by rw [← h]
    simpa using this
  | succ n ih =>
    have h := hadd (n : D.Om) (natCast_mem (D.R i) n) 1 (D.R i).one_mem
    push_cast
    rw [h, ih, h1]

theorem dvd_of_cast {p l : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [CharP ka p] [Field K]
    [Algebra ka K] (D : Datum K) (hR : DensityEvaluationRootConditions p l D) (n : ℕ) (hn : (n : D.Om) = 0) : p ∣ n := by
  have hC : CharP (Cl K) p := clChar (ka := ka)
  obtain ⟨hDen, -, hEv, -, -⟩ := hR
  obtain ⟨S, hS, hA⟩ := hEv.2.2.2.2 0
  obtain ⟨u, hu, hbu, -⟩ := hDen.2.2 ⊤ isOpen_univ inferInstance 1 S hS
  obtain ⟨h1, hadd, -⟩ := hA u hu hbu
  have key := natCast_ev D 0 u h1 (fun x hx y hy => (hadd x hx y hy).1) n
  have h0 := natCast_ev D 0 u h1 (fun x hx y hy => (hadd x hx y hy).1) 0
  rw [hn] at key
  simp only [Nat.cast_zero] at h0
  rw [h0] at key
  exact (CharP.cast_eq_zero_iff (Cl K) p n).1 key.symm

theorem charP {p l : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [CharP ka p] [Field K]
    [Algebra ka K] (D : Datum K) (hR : DensityEvaluationRootConditions p l D) {io : D.Om → Cl K}
    {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hK : EmbeddingWithCharacters p l D io ch) : CharP D.Om p := by
  obtain ⟨q, hq⟩ := CharP.exists D.Om
  rcases CharP.char_is_prime_or_zero D.Om q with hqp | hq0
  · have hpq : p ∣ q := dvd_of_cast (ka := ka) D hR q (CharP.cast_eq_zero D.Om q)
    have : p = q := (Nat.prime_dvd_prime_iff_eq (Fact.out) hqp).1 hpq
    subst this
    exact hq
  · exfalso
    subst hq0
    have hcz : CharZero D.Om := (CharP.charP_zero_iff_charZero D.Om).1 hq
    have hinf : (rootsField D.Om l 1 : Set D.Om).Infinite := by
      have : Set.range (Nat.cast : ℕ → D.Om) ⊆ (rootsField D.Om l 1 : Set D.Om) := by
        rintro _ ⟨n, rfl⟩
        exact natCast_mem _ n
      exact Set.Infinite.mono this (Set.infinite_range_of_injective Nat.cast_injective)
    have hQ : Qb l D 1 = 0 := by
      unfold Qb
      have : Infinite (rootsField D.Om l 1) := hinf.to_subtype
      exact Nat.card_eq_zero_of_infinite
    have h1L : (1 : D.Om) ∈ LevelCompositumField l D 0 1 := (LevelCompositumField l D 0 1).one_mem
    have h1k : (1 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, by simp⟩
    have hg : (1 : GK K) ∈ GLa l D 0 1 := (GLa l D 0 1).one_mem
    have hio : io 1 = 1 := hK.1.2.2.1
    have e0 := hK.2.2.2.2.2 0 1 le_rfl 1 h1L h1k one_ne_zero 1 hg 0 (by rw [hQ, hio]; simp)
    have e1 := hK.2.2.2.2.2 0 1 le_rfl 1 h1L h1k one_ne_zero 1 hg 1 (by rw [hQ, hio]; simp)
    rw [e0] at e1
    simp at e1

end ClosureCharP
end G
end PadicSections
