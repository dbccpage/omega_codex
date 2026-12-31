import Mathlib.RingTheory.Ideal.GoingUp
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.rk5_d

theorem iota_ex {A B L : Type} [CommRing A] [CommRing B] [IsDomain B] [Field L] (t : A →+* B) (y : A →+* L)
    (hk : RingHom.ker t = RingHom.ker y) (hfr : ∀ b : B, ∃ u v, t v ≠ 0 ∧ t v * b = t u) :
    ∃ ι : B →+* L, Function.Injective ι ∧ ι.comp t = y := by
  classical
  choose u v hv hb using hfr
  have hy : ∀ a, t a = 0 ↔ y a = 0 := fun a => by
    rw [← RingHom.mem_ker, hk, RingHom.mem_ker]
  have hyv : ∀ b, y (v b) ≠ 0 := fun b h => hv b ((hy _).2 h)
  have wd : ∀ b (p q : A), t q ≠ 0 → t q * b = t p → y (u b) / y (v b) = y p / y q := by
    intro b p q hq hpq
    have hq' : y q ≠ 0 := fun h => hq ((hy _).2 h)
    have h1 : t (q * u b - v b * p) = 0 := by
      rw [map_sub, map_mul, map_mul, ← hb b, ← hpq]; ring
    have h2 := (hy _).1 h1
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h2
    rw [div_eq_div_iff (hyv b) hq']
    linear_combination h2
  let f : B → L := fun b => y (u b) / y (v b)
  have f_eq : ∀ b (p q : A), t q ≠ 0 → t q * b = t p → f b = y p / y q := wd
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_, ?_⟩
  · have h1 : t 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [f_eq 1 1 1 h1 (by simp)]; try simp
  · intro a b
    have hne : t (v a * v b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hv a) (hv b)
    rw [f_eq (a * b) (u a * u b) (v a * v b) hne (by rw [map_mul, map_mul, ← hb a, ← hb b]; ring)]
    simp only [f, map_mul]
    rw [mul_div_mul_comm]
  · have h1 : t 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [f_eq 0 0 1 h1 (by simp)]; try simp
  · intro a b
    have hne : t (v a * v b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hv a) (hv b)
    rw [f_eq (a + b) (u a * v b + v a * u b) (v a * v b) hne
      (by rw [map_mul, map_add, map_mul, map_mul, ← hb a, ← hb b]; ring)]
    simp only [f, map_mul, map_add]
    rw [div_add_div _ _ (hyv a) (hyv b)]
  · rw [injective_iff_map_eq_zero]
    intro b hb0
    change y (u b) / y (v b) = 0 at hb0
    rw [div_eq_zero_iff] at hb0
    rcases hb0 with h | h
    · have := (hy _).2 h
      rw [← hb b] at this
      exact (mul_eq_zero.1 this).resolve_left (hv b)
    · exact absurd h (hyv b)
  · ext a
    change f (t a) = y a
    have h1 : t 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [f_eq (t a) a 1 h1 (by simp)]; try simp

theorem minimal_of_comap {R T : Type} [CommRing R] [CommRing T] [Algebra R T] [Algebra.IsIntegral R T]
    (I : Ideal R) (Q : Ideal T) [Q.IsPrime] (hQ : Q.comap (algebraMap R T) = I) :
    Q ∈ (I.map (algebraMap R T)).minimalPrimes := by
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · rw [Ideal.map_le_iff_le_comap, hQ]
  · rintro q ⟨hq, hIq⟩ hqQ
    by_contra hne
    have hlt : q < Q := lt_of_le_of_ne hqQ (fun h => hne (h ▸ le_refl _))
    have h2 := CompatibilityTheory.Ideal.IsIntegral.comap_lt_comap (R := R) hlt
    have h3 : I ≤ q.comap (algebraMap R T) := Ideal.map_le_iff_le_comap.1 hIq
    rw [hQ] at h2
    exact absurd (lt_of_le_of_lt h3 h2) (lt_irrefl _)

end ArtinGaloisProofs.rk5_d
