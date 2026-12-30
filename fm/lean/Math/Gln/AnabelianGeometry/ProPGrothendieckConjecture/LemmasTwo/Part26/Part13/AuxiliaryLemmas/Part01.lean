import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part29

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField Multiplicative
open ProPGrothendieck.CurveTowers.F (IsSmoothWithCoordinate g2_op)
open ProPGrothendieck.CurveTowers.T.L (section12_lemma19 LocalGaloisTower)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition)
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q]

def sz_W (e : Q →* Multiplicative ℤ_[p]) (m : ℕ) : Subgroup Q where
  carrier := {d | (p : ℤ_[p]) ^ m ∣ (e d).toAdd}
  mul_mem' := fun {a b} ha hb => by
    show _ ∣ (e (a * b)).toAdd
    rw [map_mul, toAdd_mul]; exact dvd_add ha hb
  one_mem' := by
    show _ ∣ (e 1).toAdd
    rw [map_one, toAdd_one]; exact dvd_zero _
  inv_mem' := fun {a} ha => by
    show _ ∣ (e a⁻¹).toAdd
    rw [map_inv, toAdd_inv]; exact (dvd_neg).2 ha

def sz_V {s : ℕ} (e : Fin s → Q →* Multiplicative ℤ_[p]) (j i : ℕ) : Subgroup Q :=
  ⨅ k : Fin s, sz_W (e k) (if k.1 < i then j + 1 else j)

variable {s : ℕ} {e : Fin s → Q →* Multiplicative ℤ_[p]} {j i : ℕ} {d : Q}

theorem mem_divisibilityFiltration_iff : d ∈ sz_V e j i ↔
    ∀ k : Fin s, (p : ℤ_[p]) ^ (if k.1 < i then j + 1 else j) ∣ (e k d).toAdd := by
  rw [sz_V, Subgroup.mem_iInf]; rfl

theorem isOpen_divisibilityFiltration [TopologicalSpace Q] (ce : ∀ k, Continuous (e k)) : IsOpen (sz_V e j i : Set Q) := by
  rw [sz_V, Subgroup.coe_iInf]
  refine isOpen_iInter_of_finite fun k => ?_
  obtain ⟨W, oW, hW⟩ := g2_op (ce k) (if k.1 < i then j + 1 else j)
  have : (sz_W (e k) (if k.1 < i then j + 1 else j) : Set Q) = W := by
    ext x; exact (hW x).symm
  rw [this]; exact oW

theorem divisibilityFiltration_last_eq_succ_zero : sz_V e j s = sz_V e (j + 1) 0 := by
  ext d
  rw [mem_divisibilityFiltration_iff, mem_divisibilityFiltration_iff]
  exact forall_congr' fun k => by rw [if_pos k.2, if_neg (Nat.not_lt_zero _)]

theorem mem_divisibilityFiltration_succ_iff (hi : i < s) (d : Q) : d ∈ sz_V e j (i + 1) ↔
    d ∈ sz_V e j i ∧ (p : ℤ_[p]) ^ (j + 1) ∣ (e ⟨i, hi⟩ d).toAdd := by
  rw [mem_divisibilityFiltration_iff, mem_divisibilityFiltration_iff]
  constructor
  · intro h
    refine ⟨fun k => ?_, by simpa using h ⟨i, hi⟩⟩
    have h0 := h k
    by_cases h1 : k.1 < i
    · rw [if_pos h1]; rwa [if_pos (by omega)] at h0
    · rw [if_neg h1]
      by_cases h2 : k.1 < i + 1
      · rw [if_pos h2] at h0; exact (pow_dvd_pow _ (Nat.le_succ j)).trans h0
      · rwa [if_neg h2] at h0
  · rintro ⟨h, h'⟩ k
    by_cases h1 : k.1 < i + 1
    · rw [if_pos h1]
      by_cases h2 : k.1 < i
      · have h0 := h k; rwa [if_pos h2] at h0
      · have : k = ⟨i, hi⟩ := Fin.ext (by simp only []; omega)
        rw [this]; exact h'
    · rw [if_neg h1]
      have h0 := h k; rwa [if_neg (by omega)] at h0

theorem pow_dvd_of_mem_divisibilityFiltration (hi : i < s) (hd : d ∈ sz_V e j i) : (p : ℤ_[p]) ^ j ∣ (e ⟨i, hi⟩ d).toAdd := by
  have h0 := mem_divisibilityFiltration_iff.1 hd ⟨i, hi⟩
  rwa [if_neg (lt_irrefl _)] at h0
end

variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q}
  {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p}

theorem valuation_pow_mul_derivation_le_on_filtration (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (nv : NormalizedValueCondition p v)
    (hi : ∀ d a, v (T.af d a) = v a)
    (ls : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∃ s, IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s) {s : ℕ}
    (hs : 3 ≤ s) (e : Fin s → Y.Q →* Multiplicative ℤ_[p]) (ce : ∀ k, Continuous (e k)) {X : ℝ}
    (hX : 0 ≤ X)
    (hK : ∀ k j, ∃ y : T.KK, y ≠ 0 ∧
      (∀ d, T.af d y = ζ (j + 1) ^ (e k d).toAdd.appr (j + 1) • y) ∧ v (p * D y / y) ≤ X * p ^ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ a ∈ fx (Qb p) T.af (sz_V e j 0), v (p ^ ((s - 1) * j) * D a) ≤ ε * v a := by
  choose σ hσ using fun (j i : ℕ) => ls (sz_V e j i) (isOpen_divisibilityFiltration ce)
  have hp3 : 3 ≤ p := by
    have h1 := hp.1.two_le
    have h2 := Y.odd
    omega
  have vp := H.val_prime_eq_inv₂ nv
  have P0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have st : ∀ j i, i < s →
      v (D (σ j (i + 1))) ^ p ≤ p * max (v (D (σ j i))) (X * p ^ (j + 1)) ^ p := by
    intro j i his
    obtain ⟨y, y0, hy, hB⟩ := hK ⟨i, his⟩ j
    have h1 := sz_one z nv hi (isOpen_divisibilityFiltration ce) (ce ⟨i, his⟩) (fun d hd => pow_dvd_of_mem_divisibilityFiltration his hd) y0 hy hB
      (mem_divisibilityFiltration_succ_iff his) (hσ j i) (hσ j (i + 1))
    rw [vp] at h1
    refine pow_le_mul_max_pow_of_inv_mul_pow_le hp.1.one_le (v.nonneg _) ?_
    have e1 : (p : ℝ)⁻¹ * (X * p ^ (j + 1)) = X * p ^ j := by
      rw [pow_succ]; field_simp
    rw [e1]; exact h1
  have rd : ∀ j, v (D (σ (j + 1) 0)) ^ p
      ≤ p ^ s * max (v (D (σ j 0))) (X * p ^ (j + 1)) ^ p := by
    intro j
    have h1 := pow_le_pow_mul_max_pow_of_recurrence hp.1.one_le (fun i => v (D (σ j i))) (fun i => v.nonneg _) s
      (fun i hi' => st j i hi')
    have h2 : v (D (σ (j + 1) 0)) = v (D (σ j s)) := by
      have h3 := hσ (j + 1) 0
      rw [← divisibilityFiltration_last_eq_succ_zero] at h3
      exact valuation_derivation_eq_of_smooth_parameters nv (hσ j s) h3
    rw [h2]; exact h1
  filter_upwards [sz_gr hp3 hs (fun j => v (D (σ j 0))) (fun j => v.nonneg _) hX rd hε]
    with j hj a ha
  have h1 := ((hσ j 0).2.2.2.2 a ha).2
  rw [map_mul, map_pow, vp]
  calc ((p : ℝ)⁻¹) ^ ((s - 1) * j) * v (D a)
      ≤ ((p : ℝ)⁻¹) ^ ((s - 1) * j) * (v a * v (D (σ j 0))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (v (D (σ j 0)) * ((p : ℝ)⁻¹) ^ ((s - 1) * j)) * v a := by ring
    _ ≤ ε * v a := mul_le_mul_of_nonneg_right hj (v.nonneg _)
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
