import Gln.AnabelianGeometry.CoveringTowers.First.Monad

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First.Horrocks

open IsLocalRing

variable {A R E ι : Type} [CommRing A] [CommRing R] [Algebra A R] (D : Derivation A R R)

section Form

variable [AddCommGroup E] [Module R E] {B : LinearMap.BilinForm R E} {S : Set E}

theorem exists_connection [IsDomain R] (hB : ∀ f g, B f g = B g f)
    (hdvd : ∀ s ≠ 0, ∀ f, (∀ g, s ∣ B f g) → ∃ f', ∀ g, B f g = s * B f' g)
    (hS : ∀ f, ∃ s t, s ≠ 0 ∧ (∀ a, s ∣ t * a → s ∣ a) ∧ D s = 0 ∧ D t = 0 ∧
      s • f ∈ Submodule.span R (S ∪ {n | B n = 0}) ∧ t • f ∈ Submodule.span R (S ∪ {n | B n = 0}))
    (hD : ∀ f ∈ S, ∀ g ∈ S, D (B f g) = 0) :
    ∃ d : E → E, (∀ f, ∀ n ∈ S, D (B f n) = B (d f) n) ∧ ∀ f g, D (B f g) = B (d f) g + B f (d g) := by
  let P (f f' : E) : Prop := ∀ g g', (∀ n ∈ S, D (B g n) = B g' n) → D (B f g) = B f' g + B f g'
  have horizontal {f f' : E} (h : P f f') (n : E) (hn : n ∈ S) : D (B f n) = B f' n := by
    simpa using h n 0 (by simpa using hD n hn)
  suffices ∀ f, ∃ f', P f f' by
    choose d hd using this
    exact ⟨d, fun f => horizontal (hd f), fun f g => hd f _ _ (horizontal (hd g))⟩
  have of_span {f : E} (hf : f ∈ Submodule.span R (S ∪ {n | B n = 0})) : ∃ f', P f f' := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      refine ⟨0, fun g g' h => ?_⟩
      obtain hf | (hf : B f = 0) := hf
      · simp [hB f, h f hf]
      · simp [hf]
    | zero => exact ⟨0, by simp [P]⟩
    | add f₁ f₂ _ _ h₁ h₂ =>
      obtain ⟨⟨f₁', h₁⟩, f₂', h₂⟩ := h₁, h₂
      exact ⟨f₁' + f₂', fun g g' h => by simp [h₁ g g' h, h₂ g g' h]; ring⟩
    | smul a f _ hf =>
      obtain ⟨f', hf⟩ := hf
      exact ⟨a • f' + D a • f, fun g g' h => by simp [hf g g' h]; ring⟩
  intro f
  obtain ⟨s, t, hs, hst, hDs, hDt, hsf, htf⟩ := hS f
  obtain ⟨⟨u, hu⟩, v, hv⟩ := of_span hsf, of_span htf
  have glue : Set.EqOn (t • B u : E →ₗ[R] R) (s • B v : E →ₗ[R] R) (S ∪ {n | B n = 0}) := by
    rintro n (hn | (hn : B n = 0))
    · simp [← horizontal hu n hn, ← horizontal hv n hn, hDs, hDt, mul_left_comm]
    · simp [hB _ n, hn]
  obtain ⟨f', hf'⟩ := hdvd s hs u fun g => hst _ ⟨B v g, by
    obtain ⟨r, -, hr, -, -, -, hg, -⟩ := hS g
    simpa [hr] using LinearMap.eqOn_span glue hg⟩
  exact ⟨f', fun g g' h => mul_left_cancel₀ hs (by simpa [hDs, hf', mul_add] using hu g g' h)⟩

end Form

variable [IsLocalRing R] [Fintype ι] {y z : ι → R}

theorem residue_eq_zero (hy : IsRegularSystem y) (i : ι) : residue R (y i) = 0 :=
  (residue_eq_zero_iff _).2 (hy.mem i)

theorem exists_residue_derivation_ne_zero (hy : IsRegularSystem y) {a : R} (ha : a ∈ maximalIdeal R)
    (hD : IsUnit (D a)) : ∃ i, residue R (D (y i)) ≠ 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hy.span_eq ▸ ha)
  by_contra! h
  exact (hD.map (residue R)).ne_zero (by simp [-residue_eq_zero_iff, h, residue_eq_zero hy])

variable (hy : IsRegularSystem y) (hz : IsRegularSystem z) (h : y ⬝ᵥ z = 0)

include hy hz h

theorem exists_ne_residue_derivation_ne_zero (h₂ : (2 : ResidueField R) ≠ 0) {a : R}
    (ha : a ∈ maximalIdeal R) (hD : IsUnit (D a)) :
    ∃ i k, i ≠ k ∧ residue R (D (y i)) ≠ 0 ∧ residue R (D (z k)) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_residue_derivation_ne_zero D hy ha hD
  obtain ⟨k, hk⟩ := exists_residue_derivation_ne_zero D hz ha hD
  by_contra! H
  obtain rfl : i = k := by_contra fun e => hk (H i k e hi)
  have := congr(residue R (D (D $h)))
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_zero,
    residue_eq_zero hy, residue_eq_zero hz] at this
  rw [Fintype.sum_eq_single i fun j hj => by simp [H i j hj.symm hi]] at this
  exact mul_ne_zero h₂ (mul_ne_zero hi hk) (by linear_combination this)

variable [DecidableEq ι] {S : Submonoid (chainMaps y z)}
  (hS : ∀ i k X, ∃ N : ℕ, y i ^ N • ofMatrix y z i k X ∈ Submodule.span R (S : Set (chainMaps y z)))

variable (y z) in
def traceForm : LinearMap.BilinForm R (chainMaps y z) := (LinearMap.mul R _).compr₂ (hopfTrace y z)

include hS

theorem exists_pow_smul_mem (f : chainMaps y z) (i : ι) :
    ∃ N : ℕ, y i ^ N • f ∈ Submodule.span R (S ∪ {n | traceForm y z n = 0} : Set (chainMaps y z)) := by
  let J : Ideal R := (Submodule.span R (S ∪ {n | traceForm y z n = 0} : Set (chainMaps y z))).comap
    (LinearMap.toSpanSingleton R _ f)
  have (k : ι) : y i * z k ∈ J.radical := by
    obtain ⟨N, hN⟩ := hS i k (coeffs y z i k f.1.2.1)
    refine ⟨N + 2, (Submodule.sub_mem_iff_left _ (Submodule.span_mono Set.subset_union_left
      (Submodule.smul_mem _ (z k ^ N) hN))).1 (Submodule.subset_span (.inr (LinearMap.ext fun g => ?_)))⟩
    simp only [traceForm, LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.toSpanSingleton_apply,
      sub_mul, smul_mul_assoc, LinearMap.zero_apply]
    rw [map_sub, map_smul, map_smul, map_smul, hopfTrace_mul_comm (ofMatrix ..),
      hopfTrace_mul_ofMatrix_coeffs h]
    simp only [smul_eq_mul]
    ring
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hz.span_eq ▸ hy.mem i)
  refine Ideal.mem_radical_of_pow_mem (I := J) (m := 2) ?_
  rw [sq]
  nth_rw 2 [← hc]
  rw [Finset.mul_sum]
  exact Ideal.sum_mem _ fun k _ => mul_left_comm (c k) _ _ ▸ Ideal.mul_mem_left _ _ (this k)

theorem not_isUnit_derivation [IsNoetherianRing R] [IsDomain R] (hι : 4 ≤ Fintype.card ι) {p : ℕ}
    [CharP R p] (hp : p.Prime) (hp' : 5 ≤ p) (hD : ∀ f ∈ S, D (hopfTrace y z f) = 0) {a : R}
    (ha : a ∈ maximalIdeal R) : ¬IsUnit (D a) := by
  intro hu
  have small (n : ℕ) (hn : n ≤ 2) : ((n + 2 : ℕ) : ResidueField R) ≠ 0 :=
    (((CharP.isUnit_natCast_iff (R := R) hp).2
      (Nat.not_dvd_of_pos_of_lt (n := n + 2) (by omega) (by omega))).map (residue R)).ne_zero
  obtain ⟨i, k, hik, hi, hk⟩ := exists_ne_residue_derivation_ne_zero D hy hz h (small 0 (by omega)) ha hu
  obtain ⟨d, hd₁, hd⟩ := exists_connection D (B := traceForm y z) (S := S) hopfTrace_mul_comm
    (fun s hs => exists_hopfTrace_mul_eq_mul hy hz hι hs h)
    (fun f => by
      choose N hN using exists_pow_smul_mem hy hz h hS f
      have hpow (j : ι) := Submodule.smul_mem _ ((y j ^ N j) ^ (p - 1)) (hN j)
      simp only [smul_smul, pow_sub_one_mul hp.ne_zero] at hpow
      refine ⟨_, _, ?_, ?_, ?_, ?_, hpow i, hpow k⟩
      · exact pow_ne_zero _ (pow_ne_zero _ (hy.prime i).ne_zero)
      · simpa [Ideal.mem_span_singleton] using isRegularFamily_self_iff.1
          ((hy.isRegularFamily.pow N).pow fun _ => p) {i} k (by simpa using hik.symm)
      all_goals simp)
    fun f hf g hg => hD _ (S.mul_mem hf hg)
  simp only [traceForm, LinearMap.compr₂_apply, LinearMap.mul_apply'] at hd₁ hd
  have : Nonempty ι := ⟨i⟩
  have key (n : ℕ) (f g) (hf : hopfTrace y z f = 0) : residue R (D^[n] (hopfTrace y z (f * g))) = 0 := by
    induction n generalizing f g with
    | zero => rw [Function.iterate_zero_apply, residue_hopfTrace_mul hy hz, hf, map_zero, zero_mul]
    | succ n ih =>
      rw [Function.iterate_succ_apply, hd, iterate_map_add, map_add, ih f _ hf, ih, add_zero]
      simpa only [mul_one, hf, map_zero] using (hd₁ f 1 S.one_mem).symm
  obtain ⟨f, g, hf, hfg⟩ := exists_hopfTrace_mul_eq (y := y) (z := z) hι hik
  have h₄ := key 4 f g hf
  simp only [hfg, sq, Function.iterate_succ_apply, Function.iterate_zero_apply, Derivation.leibniz,
    smul_eq_mul, map_add, map_mul, residue_eq_zero hy, residue_eq_zero hz, zero_mul, mul_zero, zero_add,
    add_zero] at h₄
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (small 0 (by omega)) (small 1 (by omega))) (small 2 le_rfl))
    (pow_ne_zero 2 (mul_ne_zero hi hk)) ?_
  push_cast
  linear_combination h₄

end MainClauses.AnabelianReciprocity.Tower.First.Horrocks
