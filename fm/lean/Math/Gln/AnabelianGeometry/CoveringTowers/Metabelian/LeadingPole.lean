import Gln.AnabelianGeometry.CoveringTowers.Algebra.PowerSeries
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Charts

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

variable {p n : ℕ} [Fact p.Prime]

namespace Residue

local notation "ι" => algebraMap (Plane p) (PlaneField p)

theorem prime_X_one : Prime (X 1 : Plane p) := by
  have key (a : Plane p) : X 1 ∣ a ↔ rescale ![1, 0] a = 0 := by
    rw [X_dvd_iff, MvPowerSeries.ext_iff]
    refine forall_congr' fun d => ?_
    by_cases h : d 1 = 0 <;> simp [h]
  refine ⟨planeVariable_ne_zero 1, by simp [isUnit_iff_constantCoeff], fun a b => ?_⟩
  simp only [key, map_mul, mul_eq_zero, imp_self]

theorem not_dvd_of_coeff {a : Plane p} (h : coeff (.single 0 1) a ≠ 0) : ¬X 1 ∣ a :=
  fun hd => h (X_dvd_iff.1 hd _ (by simp))

theorem not_dvd_X_zero : ¬(X 1 : Plane p) ∣ X 0 := not_dvd_of_coeff (by simp)

theorem exists_eq_add {a : Plane p} (h : constantCoeff a = 0) : ∃ b c, a = b * X 0 + c * X 1 := by
  rw [← RingHom.mem_ker, ← RegularLocal.span_X_eq_ker_constantCoeff,
    Ideal.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, rfl⟩ := h
  exact ⟨c 0, c 1, Fin.sum_univ_two _⟩

theorem coeff_single_mul_X (a : Plane p) (i j : Fin 2) :
    coeff (.single i 1) (a * X j) = if i = j then constantCoeff a else 0 := by
  rw [X, coeff_mul_monomial]
  by_cases h : i = j <;> simp [h]

variable (p) in
def split : Submodule (Plane p) (PlaneField p) where
  carrier := {z | ∃ s, ¬X 1 ∣ s ∧ ∃ a ∈ away s, ∃ b ∈ away (X 1), z = a + b}
  zero_mem' := ⟨_, not_dvd_X_zero, 0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, a, ha, b, hb, rfl⟩ ⟨s', hs', a', ha', b', hb', rfl⟩
    exact ⟨s * s', prime_X_one.not_dvd_mul hs hs', a + a',
      add_mem (away_mono (dvd_mul_right ..) ha) (away_mono (dvd_mul_left ..) ha'), b + b',
      add_mem hb hb', by ring⟩
  smul_mem' := by
    rintro c _ ⟨s, hs, a, ha, b, hb, rfl⟩
    exact ⟨s, hs, c • a, Subalgebra.smul_mem _ ha _, c • b, Subalgebra.smul_mem _ hb _, smul_add ..⟩

variable {z z' : PlaneField p} {c c' : ℤ_[p]}

theorem mem_split_left {s : Plane p} (hs : ¬X 1 ∣ s) (h : z ∈ away s) : z ∈ split p :=
  ⟨s, hs, z, h, 0, zero_mem _, by simp⟩

theorem mem_split_right (h : z ∈ away (X 1)) : z ∈ split p :=
  ⟨_, not_dvd_X_zero, 0, zero_mem _, z, h, by simp⟩

theorem mul_mem_split (f : Plane p) (h : z ∈ split p) : ι f * z ∈ split p :=
  Algebra.smul_def f z ▸ Submodule.smul_mem _ f h

variable (p) in
def pole (m : ℕ × ℕ) : PlaneField p := (ι (X 0 ^ (m.1 + 1) * X 1 ^ (m.2 + 1)))⁻¹

theorem pole_zero : pole p 0 = (ι (X 0) * ι (X 1))⁻¹ := by simp [pole]

theorem monomial_mul_pole_mem {a b : ℕ} {m : ℕ × ℕ} (h : m.1 < a ∨ m.2 < b) :
    ι (X 0 ^ a * X 1 ^ b) * pole p m ∈ split p := by
  have h₀ := algebraMap_X_ne_zero (p := p) 0
  have h₁ := algebraMap_X_ne_zero (p := p) 1
  rcases h with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  · refine mem_split_right ⟨m.2 + 1, X 0 ^ k * X 1 ^ b, ?_⟩
    simp only [pole, map_mul, map_pow]
    field_simp
    ring
  · refine mem_split_left not_dvd_X_zero ⟨m.1 + 1, X 0 ^ a * X 1 ^ k, ?_⟩
    simp only [pole, map_mul, map_pow]
    field_simp
    ring

theorem mul_pole_zero_mem_iff {f : Plane p} : ι f * pole p 0 ∈ split p ↔ constantCoeff f = 0 := by
  constructor
  · rintro ⟨s, hs, a, ⟨k, a', ha⟩, b, ⟨l, b', hb⟩, h⟩
    have hs : ¬X 1 ∣ s ^ k := fun h => hs (prime_X_one.dvd_of_dvd_pow h)
    generalize s ^ k = t at hs ha
    rw [pole_zero, mul_inv_eq_iff_eq_mul₀
      (mul_ne_zero (algebraMap_X_ne_zero 0) (algebraMap_X_ne_zero 1))] at h
    have e : t * X 0 * (b' * X 1) = X 1 ^ l * (f * t - a' * X 0 * X 1) := by
      apply IsFractionRing.injective (Plane p) (PlaneField p)
      simp only [map_mul, map_sub, h, ← ha, ← hb]
      ring
    obtain ⟨v, hv⟩ := prime_X_one.pow_dvd_of_dvd_mul_left l
      (prime_X_one.not_dvd_mul hs not_dvd_X_zero) ⟨_, e⟩
    have e' : (f - X 0 * v) * t = X 1 * (a' * X 0) := by
      have : X 1 ^ l * ((f - X 0 * v) * t - X 1 * (a' * X 0)) = 0 := by
        linear_combination t * X 0 * hv - e
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (planeVariable_ne_zero 1)))
    obtain ⟨w, hw⟩ := (prime_X_one.dvd_or_dvd ⟨_, e'⟩).resolve_right hs
    simpa using congrArg constantCoeff hw
  · intro h
    obtain ⟨b, c, rfl⟩ := exists_eq_add h
    convert add_mem (mul_mem_split b (monomial_mul_pole_mem (a := 1) (b := 0) (m := 0) (by simp)))
      (mul_mem_split c (monomial_mul_pole_mem (a := 0) (b := 1) (m := 0) (by simp))) using 1
    simp only [map_add, map_mul, map_pow]
    ring

def HasResidue (z : PlaneField p) (c : ℤ_[p]) : Prop := z - ι (C c) * pole p 0 ∈ split p

theorem hasResidue_zero_iff : HasResidue z 0 ↔ z ∈ split p := by simp [HasResidue]

namespace HasResidue

theorem sum {κ : Type} {s : Finset κ} {z : κ → PlaneField p} {c : κ → ℤ_[p]}
    (h : ∀ i ∈ s, HasResidue (z i) (c i)) : HasResidue (∑ i ∈ s, z i) (∑ i ∈ s, c i) := by
  rw [HasResidue, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact sum_mem h

theorem mul (h : HasResidue z c) (f : Plane p) : HasResidue (ι f * z) (constantCoeff f * c) := by
  unfold HasResidue
  convert add_mem (mul_mem_split f h)
    ((mul_pole_zero_mem_iff (f := (f - C (constantCoeff f)) * C c)).2 (by simp)) using 1
  simp only [map_mul, map_sub]
  ring

theorem unique (h : HasResidue z c) (h' : HasResidue z' c') (e : z - z' ∈ split p) : c = c' := by
  have : ι (C c - C c') * pole p 0 ∈ split p := by
    convert add_mem (sub_mem e h) h' using 1
    simp only [map_sub]
    ring
  simpa [sub_eq_zero] using mul_pole_zero_mem_iff.1 this

end HasResidue

theorem hasResidue_monomial_mul {c : ℕ × ℕ →₀ ℤ_[p]} {a b : ℕ} (h : ∀ m ∈ c.support, m.1 + m.2 ≤ a + b) :
    HasResidue (ι (X 0 ^ a * X 1 ^ b) * c.sum fun m t => t • pole p m) (c (a, b)) := by
  rw [← Finsupp.sum_ite_self_eq' c, Finsupp.mul_sum]
  refine .sum fun m hm => ?_
  beta_reduce
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] (Plane p), mul_left_comm]
  split_ifs with e
  · have : ι (X 0 ^ a * X 1 ^ b) * pole p m = pole p 0 := by
      have h₀ := algebraMap_X_ne_zero (p := p) 0
      have h₁ := algebraMap_X_ne_zero (p := p) 1
      rw [pole_zero]
      simp only [e, pole, map_mul, map_pow]
      field_simp
      ring
    rw [this, HasResidue, ← c_eq_algebraMap, sub_self]
    exact zero_mem _
  · refine hasResidue_zero_iff.2 (mul_mem_split _ (monomial_mul_pole_mem ?_))
    have := h m hm
    simp only [Prod.ext_iff] at e
    omega

theorem hasResidue_pow_mul {c : ℕ × ℕ →₀ ℤ_[p]} {k : ℕ} (h : ∀ m ∈ c.support, m.1 + m.2 ≤ k)
    (η ζ : Plane p) : HasResidue (ι ((ζ * X 1 + η * X 0) ^ k) * c.sum fun m t => t • pole p m)
      (∑ b ∈ .range (k + 1),
        constantCoeff ζ ^ b * constantCoeff η ^ (k - b) * k.choose b * c (k - b, b)) := by
  rw [add_pow, map_sum, Finset.sum_mul]
  refine .sum fun b hb => ?_
  convert (hasResidue_monomial_mul (c := c) (a := k - b) (b := b)
    fun m hm => (h m hm).trans (by omega)).mul (ζ ^ b * η ^ (k - b) * k.choose b) using 1
  · simp only [map_mul, map_pow]
    ring
  · simp

structure IsTriangular (α : Plane p ≃ₐ[ℤ_[p]] Plane p) (η ζ : Plane p) : Prop where
  map_zero : α (X 0) = ζ * X 1 + η * X 0
  map_one : ∃ ε : Plane p, α (X 1) = ε * X 1 ∧ constantCoeff η * constantCoeff ε = 1

namespace IsTriangular

variable {α : Plane p ≃ₐ[ℤ_[p]] Plane p} {η ζ : Plane p} (h : IsTriangular α η ζ)
include h

theorem associated : Associated (α (X 1)) (X 1) := by
  obtain ⟨ε, hε, e⟩ := h.map_one
  exact hε ▸ associated_unit_mul_left _ _ (isUnit_iff_constantCoeff.2 (.of_mul_eq_one_right _ e))

theorem not_dvd {s : Plane p} (hs : ¬X 1 ∣ s) : ¬X 1 ∣ α s :=
  fun hd => hs ((map_dvd_iff α).1 (h.associated.dvd.trans hd))

theorem extend_mem (hz : z ∈ split p) : extend α.toRingEquiv z ∈ split p := by
  obtain ⟨s, hs, a, ha, b, hb, rfl⟩ := hz
  exact ⟨α s, h.not_dvd hs, _, extend_mem_away α.toRingEquiv ha, _,
    away_mono h.associated.dvd (extend_mem_away α.toRingEquiv hb), map_add ..⟩

theorem constantCoeff_apply (a : Plane p) : constantCoeff (α a) = constantCoeff a := by
  obtain ⟨ε, hε, -⟩ := h.map_one
  obtain ⟨b, c, e⟩ := exists_eq_add (a := a - C (constantCoeff a)) (by simp)
  have hC (c) : α (C c) = C c := α.commutes c
  simpa [hC, hε, h.map_zero, sub_eq_zero] using congrArg (fun a => constantCoeff (α a)) e

theorem hasResidue (hz : HasResidue z c) : HasResidue (extend α.toRingEquiv z) c := by
  obtain ⟨ε, hε, e⟩ := h.map_one
  have hα (a) : extend α.toRingEquiv (ι a) = ι (α a) := extend_algebraMap ..
  have key : extend α.toRingEquiv (pole p 0) - pole p 0 ∈ split p := by
    have h₁ := h.extend_mem ((mul_pole_zero_mem_iff (f := α.symm (1 - η * ε))).2
      (by rw [← h.constantCoeff_apply, α.apply_symm_apply]; simp [e]))
    rw [map_mul, hα, α.apply_symm_apply] at h₁
    convert sub_mem h₁ (mul_mem_split ζ (mem_split_left
      (prime_X_one.not_dvd_mul not_dvd_X_zero (h.not_dvd not_dvd_X_zero)) (inv_mem_away _))) using 1
    have h₀ := algebraMap_X_ne_zero (p := p) 0
    have h₁ := algebraMap_X_ne_zero (p := p) 1
    have h₂ : ι (α (X 0)) ≠ 0 := by simp [planeVariable_ne_zero]
    have h₃ : ι ε ≠ 0 := fun h => by simp_all
    simp only [pole_zero, map_inv₀, map_mul, hα, hε, map_sub, _root_.map_one]
    field_simp
    simp only [h.map_zero, map_add, map_mul]
    ring
  have hC : α (C c) = C c := α.commutes c
  unfold HasResidue
  convert add_mem (h.extend_mem hz) (mul_mem_split (C c) key) using 1
  rw [map_sub, map_mul, hα, hC]
  ring

end IsTriangular

theorem coeff_mul_of_leading {κ R : Type} [DecidableEq κ] [CommRing R] {F : MvPowerSeries κ R} {d : κ →₀ ℕ}
    (hd : d ≠ 0) (h : ∀ d' : κ →₀ ℕ, d' ≠ 0 → d'.degree < d.degree → coeff d' F = 0)
    (G : MvPowerSeries κ R) :
    coeff d (F * G) = constantCoeff F * coeff d G + coeff d F * constantCoeff G := by
  rw [coeff_mul]
  refine Finset.sum_eq_add_of_mem (0, d) (d, 0) (by simp) (by simp) (by simp [hd]) ?_
  rintro ⟨a, b⟩ hab ⟨h₁, h₂⟩
  obtain rfl : a + b = d := by simpa using hab
  have : b.degree ≠ 0 := fun e => h₂ (by simp [(Finsupp.degree_eq_zero_iff _).1 e])
  rw [h a (by rintro rfl; simp at h₁) (by rw [map_add]; omega), zero_mul]

variable {Θ : Matrix (Index n) (Index n) (Ambient p n)} {d : Index n →₀ ℕ}

theorem exists_isTriangular (h : IsSymmetric Θ) (hd : d ≠ 0)
    (hlow : ∀ i j (d' : Index n →₀ ℕ), d' ≠ 0 → d'.degree < d.degree → coeff d' (Θ i j) = 0)
    {t : ℤ_[p]} (ht : IsUnit t) (s : ℤ_[p]) :
    ∃ (α : Plane p ≃ₐ[ℤ_[p]] Plane p) (η ζ : Plane p) (u : Matrix (Index n) (Index n) (Plane p)),
      IsTriangular α η ζ ∧ constantCoeff η = t ∧ constantCoeff ζ = s ∧ u.map constantCoeff = 1 ∧
      ∀ i j, ∑ k, coeff d (Θ i k) * ι (u k j) -
        ∑ k, extend α.toRingEquiv (coeff d (Θ k j)) * ι (u i k) ∈ split p := by
  obtain ⟨t', ht⟩ := ht.exists_right_inv
  obtain ⟨α, u, g, hα, hX, hu, hg, e⟩ := h.plane !![t, 0; s, t'] (by simp [ht])
  obtain ⟨η, ζ, h₀⟩ : ∃ η ζ, α (X 0) = η * X 0 + ζ * X 1 := exists_eq_add (hα 0).1
  obtain ⟨ε, h₁⟩ := exists_eq_mul_left_of_dvd (hX 1 (by simp [Fin.forall_fin_two])).dvd
  have hη : constantCoeff η = t := by simpa [h₀, coeff_single_mul_X] using (hα 0).2 0
  have hζ : constantCoeff ζ = s := by simpa [h₀, coeff_single_mul_X] using (hα 0).2 1
  have hε : constantCoeff ε = t' := by simpa [h₁, coeff_single_mul_X] using (hα 1).2 1
  have H : IsTriangular α η ζ := ⟨h₀.trans (add_comm ..), ε, h₁, by rw [hη, hε, ht]⟩
  refine ⟨α, η, ζ, u, H, hη, hζ, hu, fun i j => ?_⟩
  have m₀ : coeff d (g 0 i j) ∈ split p :=
    mem_split_left (prime_X_one.not_dvd_mul not_dvd_X_zero (H.not_dvd not_dvd_X_zero)) ((hg 0).mem ..)
  have m₁ : coeff d (g 1 i j) ∈ split p := by
    obtain ⟨k, a, hk⟩ := away_mono (mul_dvd_mul_left _ H.associated.dvd) ((hg 1).mem i j d)
    exact mem_split_right ⟨k + k, a, by rwa [pow_add, ← mul_pow]⟩
  have c₀ (i j) : constantCoeff (Θ i j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrFun₂ h.isGauge.const i j
  have c₁ (k i j) : constantCoeff (g k i j) = ι (u i j) := congrFun₂ (hg k).const i j
  have r (k) (G) := (congrArg (coeff d) (mul_comm ..)).trans <| coeff_mul_of_leading
    (F := map (extend α.toRingEquiv) (Θ k j)) hd (fun d' a b => by simp [hlow k j d' a b]) G
  have e := congrArg (coeff d) (congrFun₂ e i j)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, coeff_mul_of_leading hd (hlow i _), r,
    Finset.sum_add_distrib, constantCoeff_map, coeff_map, c₀, c₁, apply_ite (extend _), map_one, map_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  convert sub_mem m₁ m₀ using 1
  linear_combination e

theorem eq_zero_of_invariant {k : ℕ} (hk : k ≠ 0) {c : ℕ → ℤ_[p]}
    (h : ∀ t s : ℤ_[p], IsUnit t → ∑ b ∈ .range (k + 1), s ^ b * t ^ (k - b) * k.choose b * c b = c 0)
    {b : ℕ} (hb : b ≤ k) : c b = 0 := by
  have h₀ : c 0 = 0 := by
    have e := h (p + 1 : ℕ) 0 (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp)))
    rw [Finset.sum_eq_single_of_mem 0 (by simp) fun b _ hb => by simp [hb]] at e
    refine (mul_left_eq_self₀.1 e).resolve_left fun e => ?_
    have e : (p + 1) ^ k = 1 := Nat.cast_injective (R := ℤ_[p]) (by simpa using e)
    simp [hk, (Fact.out : p.Prime).ne_zero] at e
  have e : ∑ b ∈ .range (k + 1), Polynomial.monomial b (k.choose b * c b) = 0 :=
    Polynomial.funext fun s => by
      rw [Polynomial.eval_zero, ← h₀, ← h 1 s isUnit_one, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun b _ => by rw [Polynomial.eval_monomial]; ring
  simpa [Polynomial.coeff_monomial, hb, (Nat.choose_pos hb).ne'] using congrArg (·.coeff b) e

end Residue

open Residue in
theorem IsSymmetric.exists_coeff_eq {Θ : Matrix (Index n) (Index n) (Ambient p n)} (h : IsSymmetric Θ)
    (hΘ : IsPolar Θ) {d : Index n →₀ ℕ} (hd : d ≠ 0)
    (hlow : ∀ i j (d' : Index n →₀ ℕ), d' ≠ 0 → d'.degree < d.degree → coeff d' (Θ i j) = 0) (i j : Index n) :
    ∃ c : ℤ_[p], coeff d (Θ i j) = c • (algebraMap (Plane p) (PlaneField p) (X 0 * X 1))⁻¹ := by
  have hle : polar p ≤ .span ℤ_[p] (Set.range (Residue.pole p)) :=
    Submodule.span_mono fun _ ⟨a, b, _, e⟩ => ⟨(a, b), e.symm⟩
  choose c hc using fun i j => Finsupp.mem_span_range_iff_exists_finsupp.1 (hle (hΘ i j d hd))
  have step (k) (hk : k ≠ 0) (H : ∀ i j, ∀ m ∈ (c i j).support, m.1 + m.2 ≤ k) (i j b) (hb : b ≤ k) :
      c i j (k - b, b) = 0 := by
    refine eq_zero_of_invariant (c := fun b => c i j (k - b, b)) hk (fun t s ht => ?_) hb
    obtain ⟨α, η, ζ, u, hα, rfl, rfl, hu, e⟩ := exists_isTriangular h hd hlow ht s
    have hu (i j) : constantCoeff (u i j) = if i = j then 1 else 0 := congrFun₂ hu i j
    have r₁ := HasResidue.sum (s := .univ) fun l _ => (hasResidue_pow_mul (H i l) η ζ).mul (u l j)
    have r₂ := HasResidue.sum (s := .univ) fun l _ =>
      (hα.hasResidue (hasResidue_monomial_mul (a := k) (b := 0) (H l j))).mul (u i l)
    simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hc, ← hα.map_zero] at r₁ r₂
    refine r₁.unique r₂ ?_
    convert mul_mem_split (α (X 0) ^ k) (e i j) using 1
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, map_pow, extend_algebraMap, show ∀ a, α.toRingEquiv a = α a from fun _ => rfl]
    ring
  obtain ⟨k, H⟩ : ∃ k, ∀ i j, ∀ m ∈ (c i j).support, m.1 + m.2 ≤ k := by
    refine Filter.Eventually.exists (f := .atTop) ?_
    simp only [Filter.eventually_all, Filter.eventually_all_finset]
    exact fun _ _ _ _ => Filter.eventually_ge_atTop _
  induction k with
  | zero =>
    refine ⟨c i j 0, ?_⟩
    rw [← hc, Finsupp.sum_eq_single 0 (fun m hm h₀ => ?_) (by simp), Residue.pole_zero, map_mul]
    exact (h₀ (by simpa [Prod.ext_iff] using H i j m (Finsupp.mem_support_iff.2 hm))).elim
  | succ k ih =>
    refine ih fun i j m hm => not_lt.1 fun hlt => Finsupp.mem_support_iff.1 hm ?_
    have := H i j m hm
    rw [← step (k + 1) k.succ_ne_zero H i j m.2 (by omega), show k + 1 - m.2 = m.1 by omega]

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
