import Mathlib
namespace ArtinSoluble.R.Cube
open Finset

variable {Υ : Type*} [Group Υ]

def cubeGroup (Υ : Type*) [Group Υ] (n : ℕ) : Subgroup (Finset (Fin n) → Υ) :=
  Subgroup.closure {g | ∃ (s : Finset (Fin n)) (a : Υ), s.card ≤ 1 ∧ g = fun e => if s ⊆ e then a else 1}

theorem const_mem (n : ℕ) (a : Υ) : (fun _ => a) ∈ cubeGroup Υ n :=
  Subgroup.subset_closure ⟨∅, a, by simp, by simp⟩

theorem face_mem {n : ℕ} (i : Fin n) (a : Υ) : (fun e => if i ∈ e then 1 else a) ∈ cubeGroup Υ n := by
  have : (fun e => if {i} ⊆ e then a⁻¹ else 1) ∈ cubeGroup Υ n := Subgroup.subset_closure ⟨{i}, a⁻¹, by simp, rfl⟩
  convert mul_mem (const_mem n a) this using 1
  ext e; by_cases h : i ∈ e <;> simp [h]

def Killed {R : Type*} [CommRing R] : ℕ → (Υ → R) → Prop
  | 0, θ => ∀ x, θ x = 0
  | k + 1, θ => ∀ a, Killed k fun x => θ x - θ (a * x)

theorem alt_sum {R : Type*} [CommRing R] {n : ℕ} (t : Finset (Fin n)) (ht : t.card < n) (r : R) :
    ∑ e : Finset (Fin n), (if t ⊆ e then (-1) ^ e.card * r else 0) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := t) (t := univ) (by simpa)
  rw [← powerset_univ, ← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun e he => ?_
  have : i ∉ e := fun h => notMem_erase i univ (mem_powerset.1 he h)
  simp only [subset_insert_iff_of_notMem hi, card_insert_of_notMem this]
  split_ifs <;> ring

theorem sum_of_killed {R : Type*} [CommRing R] [Finite Υ] {n : ℕ} {g} (hg : g ∈ cubeGroup Υ n) :
    ∀ (k : ℕ) (t : Finset (Fin n)) (θ : Υ → R), Killed k θ → k + t.card ≤ n →
    ∑ e : Finset (Fin n), (if t ⊆ e then (-1) ^ e.card * θ (g e) else 0) = 0 := by
  rw [← Subgroup.mem_toSubmonoid, cubeGroup, Subgroup.closure_toSubmonoid_of_finite] at hg
  induction hg using Submonoid.closure_induction_left with
  | one =>
    rintro (_ | k) t θ hθ hk
    · simp [hθ _]
    · exact alt_sum t (by omega) (θ 1)
  | mul_left x hx g _ ih =>
    rintro (_ | k) t θ hθ hk
    · simp [hθ _]
    obtain ⟨s, a, hs, rfl⟩ := hx
    have h1 := ih _ t θ hθ hk
    have h2 := ih k (t ∪ s) _ (hθ a) (by have := card_union_le t s; omega)
    refine Eq.trans ?_ ((congrArg₂ (· - ·) h1 h2).trans (sub_zero 0))
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : t ⊆ e <;> by_cases h' : s ⊆ e <;> simp [union_subset_iff, h, h', mul_sub]

theorem exists_killed {p : ℕ} [Fact p.Prime] [Finite Υ] (hΥ : IsPGroup p Υ) (m : ℕ) :
    ∃ n, ∀ θ : Υ → ZMod (p ^ m), Killed n θ := by
  let W := RegularWreathProduct (Multiplicative (ZMod (p ^ m))) Υ
  have hW : IsPGroup p W := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hΥ
    refine IsPGroup.of_card (n := m * p ^ k + k) ?_
    rw [RegularWreathProduct.card, hk]; simp [pow_add, pow_mul]
  obtain ⟨n, hn⟩ := hW.isNilpotent
  have key : ∀ k (θ : Υ → ZMod (p ^ m)), (⟨fun x => .ofAdd (θ x), 1⟩ : W) ∈ Subgroup.upperCentralSeries W k → Killed k θ := by
    intro k
    induction k with
    | zero =>
      intro θ h x
      rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at h
      exact congrArg (fun w : W => (w.left x).toAdd) h
    | succ k ih =>
      intro θ h a
      apply ih
      convert Subgroup.mem_upperCentralSeries_succ_iff.1 h ⟨1, a⁻¹⟩ using 1
      ext <;> simp [W, commutatorElement_def, sub_eq_add_neg]
  exact ⟨n, fun θ => key n θ (hn ▸ trivial)⟩

theorem cube_identity {p : ℕ} [Fact p.Prime] [Finite Υ] (hΥ : IsPGroup p Υ) (m : ℕ) :
    ∃ n, ∀ g ∈ cubeGroup Υ n, ∀ (A : Type) [CommRing A] (θ : Υ → A),
      (p : A) ^ m ∣ ∑ e : Finset (Fin n), (-1) ^ e.card * θ (g e) := by
  classical
  have := Fintype.ofFinite Υ
  obtain ⟨n, hn⟩ := exists_killed hΥ m
  refine ⟨n, fun g hg A _ θ => ?_⟩
  have : ∑ e : Finset (Fin n), (-1) ^ e.card * θ (g e) =
      ∑ a, ((∑ e : Finset (Fin n), if g e = a then (-1) ^ e.card else 0 : ℤ) : A) * θ a := by
    push_cast; simp only [sum_mul]; rw [sum_comm]; simp
  rw [this]
  refine dvd_sum fun a _ => Dvd.dvd.mul_right ?_ _
  have h : ((p ^ m : ℕ) : ℤ) ∣ ∑ e : Finset (Fin n), if g e = a then (-1) ^ e.card else 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using sum_of_killed hg n ∅ _ (hn fun x => if x = a then 1 else 0) (by simp)
  simpa using map_dvd (Int.castRingHom A) h

end ArtinSoluble.R.Cube
