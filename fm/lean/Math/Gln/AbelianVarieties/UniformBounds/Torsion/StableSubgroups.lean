import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Tsub
open AbelianTheorem CategoryTheory MonObj Matrix Multiplicative

variable {K : Ground} {A : AbelianVariety K} {g : ℕ}

def pre (Φ : Fr A g) (n : ℕ+) (H : Subgroup (Geo A)) : AddSubgroup (SiegelZilberPink.SymplecticIndex g → ZMod n) where
  carrier := {p | Φ.t n (ofAdd p) ∈ H}
  zero_mem' := by
    show Φ.t n (ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]; exact H.one_mem
  add_mem' {a b} ha hb := by
    show Φ.t n (ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    show Φ.t n (ofAdd (-a)) ∈ H
    rw [ofAdd_neg, map_inv]; exact H.inv_mem ha

theorem stab (Φ : Fr A g) (n : ℕ+) (H : Subgroup (Geo A)) (h : ∀ P ∈ H, ∀ s, act s P ∈ H) :
    Stab Φ.L n (pre Φ n H) := fun s p hp => by
  show Φ.t n (ofAdd (rd n (Φ.L.ρ s) *ᵥ p)) ∈ H
  rw [← Φ.law]; exact h _ hp s

theorem pt (Φ : Fr A g) (n : ℕ+) (P : Geo A) (hP : P ^ (n : ℕ) = 1) : ∃ p, Φ.t n (ofAdd p) = P := by
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 (((Φ.tors n).2 P).2 hP)
  exact ⟨toAdd x, by rw [ofAdd_toAdd]; exact hx⟩

theorem tor (Φ : Fr A g) (n : ℕ+) (p : SiegelZilberPink.SymplecticIndex g → ZMod n) : Φ.t n (ofAdd p) ^ (n : ℕ) = 1 :=
  ((Φ.tors n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)

theorem _root_.AbelianUniformBounds.P.tsub : AbelianUniformBounds.TorsionSubgroupTransfer := by
  intro K _ A _ g Φ X hD hS hP n hn H hH
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hst := stab Φ m H (fun P h s => (hH P h).2 s)
  obtain ⟨N0, -, -, hN0, hN0X, -⟩ := hS 1 ⊥ (fun s p hp => by
    rw [AddSubgroup.mem_bot] at hp ⊢; rw [hp, Matrix.mulVec_zero])
  have hX : 1 ≤ X := le_trans hN0 hN0X
  by_cases hpr : (m : ℕ).Prime ∧ X < m
  · obtain ⟨u, hu, h1, h2⟩ := hP m (pre Φ m H) hst hpr.1 hpr.2
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨1, f, one_pos, hX, ?_, ?_, fun _ _ P hPH => ?_⟩
    · intro P hPn
      obtain ⟨p, rfl⟩ := pt Φ m P hPn
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P hPH
      obtain ⟨p, rfl⟩ := pt Φ m P (hH P hPH).1
      refine ⟨Φ.t m (ofAdd p), tor Φ m p, ?_⟩
      rw [pow_one]
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p hPH))
    · obtain ⟨p, rfl⟩ := pt Φ m P (hH P hPH).1
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p hPH))
  · obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := hS m (pre Φ m H) hst
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨N, f, hN, hNX, ?_, ?_, fun h1' h2' => absurd ⟨h1', h2'⟩ hpr⟩
    · intro P hPn
      obtain ⟨p, rfl⟩ := pt Φ m P hPn
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P hPH
      obtain ⟨p, rfl⟩ := pt Φ m P (hH P hPH).1
      obtain ⟨q, hq⟩ := h2 p hPH
      refine ⟨Φ.t m (ofAdd q), tor Φ m q, ?_⟩
      rw [← map_pow (Φ.t m), ← ofAdd_nsmul, ← hq]
      exact hf m q

end AbelianUniformBounds.P.Tsub
