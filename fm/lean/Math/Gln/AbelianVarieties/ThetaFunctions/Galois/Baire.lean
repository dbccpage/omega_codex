import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Galois.PowerFixes
import Gln.AbelianVarieties.ThetaFunctions.Galois.ComplexFixedField
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five
variable {p : Fin 6 → ℂ × ℂ} {M : Fld} {e : Qb →+* ℂ} {B : AbVar M} {σ τ : RingAut ℂ}

theorem exists_over (e : Qb →+* ℂ) (g : RingAut Qb) : ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact exists_ringAut_extending_embedding e g

theorem countable_algebraic_numbers : Countable Qb := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qb).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem baire {ι : Type} [Countable ι] (S₀ : Finset Qb) (C : ι → Set (Gal M))
    (h₁ : ∀ g : Gal M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : Gal M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset Qb, ∀ g' : Gal M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : Gal M) (S : Finset Qb), (∀ z ∈ S₀, g₀.1 z = z) ∧ ∀ g : Gal M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := countable_algebraic_numbers
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × Qb)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : Gal M // ∀ z ∈ S₀, g.1 z = z} × Finset Qb),
      ∃ y : {g : Gal M // ∀ z ∈ S₀, g.1 z = z} × Finset Qb, x.2 ⊆ y.2 ∧ (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : Gal M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, g3⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 g3
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 f3 f4 using st
  let x : ℕ → {g : Gal M // ∀ z ∈ S₀, g.1 z = z} × Finset Qb :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (f3 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : Qb => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have tri : ∀ a b c, ∃ g : RingAut Qb, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : Qb →+* Qb := ⟨⟨⟨G, (tri 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (tri a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (tri 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (tri a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : Gal M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have g0 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g g0
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine f4 n (x n) g g0 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end TorusPolarisation.T
