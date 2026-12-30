import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Twist.EqualUpToUnit
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Main
namespace ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
open IsLocalRing
variable {Λ R D U : Type} [CommRing Λ] [CommRing R] [CommRing D]

structure Loc (S : Eis Λ U) (𝔶 𝔡 : Ideal Λ) (ι : Λ →+* R) : Prop where
  nodal : S.Nodal 𝔶
  good : S.Good 𝔡
  le : 𝔡 ≤ 𝔶
  mapL : ι S.L = 0
  unit : ∀ s ∉ 𝔡, IsUnit (ι s)
  surj : ∀ z, ∃ s ∉ 𝔡, ∃ r, ι r = z * ι s
  ker : ∀ r, ι r = 0 → ∃ s ∉ 𝔡, S.L ∣ s * r
  lift : ∀ (O : Type) [CommRing O] (f : Λ →+* O), f S.L = 0 → (∀ s ∉ 𝔡, IsUnit (f s)) →
    ∃ F : R →+* O, ∀ r, F (ι r) = f r
  p_regular : ∀ z : R, S.p * z = 0 → z = 0
  regularModP : ∀ z, (S.p : R) ∣ ι S.L' * z → (S.p : R) ∣ z
  jac : ∀ a b : R, IsUnit (1 + (a * ι S.L' + b * S.p))

variable {S : Eis Λ U} {𝔶 𝔡 𝔤 : Ideal Λ} {ι : Λ →+* R} {ψ : Λ →+* D}

theorem J_le : S.J ≤ 𝔤 ↔ (S.p : Λ) ∈ 𝔤 ∧ S.L ∈ 𝔤 ∧ S.L' ∈ 𝔤 := by
  simp [Eis.J, Ideal.span_le, Set.insert_subset_iff]

theorem exists_loc (nodal : S.Nodal 𝔶) (good : S.Good 𝔡) (le : 𝔡 ≤ 𝔶) :
    ∃ (R : Type) (_ : CommRing R) (ι : Λ →+* R), Loc S 𝔶 𝔡 ι := by
  have := good.prime
  let A := Localization.AtPrime 𝔡
  obtain ⟨R, _, m, onto, ker⟩ : ∃ (R : Type) (_ : CommRing R) (m : A →+* R), Function.Surjective m ∧
      ∀ x, m x = 0 ↔ algebraMap Λ A S.L ∣ x :=
    ⟨_, inferInstance, Ideal.Quotient.mk (Ideal.span {algebraMap Λ A S.L}), Ideal.Quotient.mk_surjective,
      fun x => Ideal.Quotient.eq_zero_iff_dvd _ _⟩
  have mL := (ker _).2 dvd_rfl
  obtain ⟨r1, r2, r3⟩ := regular_three (R := A) (a := algebraMap Λ A S.p) (b := algebraMap Λ A S.L)
    (c := algebraMap Λ A S.L') (nodal.mono le good.le).isRegular.toIsWeaklyRegular
  rw [map_natCast] at r1 r2 r3
  refine ⟨R, inferInstance, m.comp (algebraMap Λ A), nodal, good, le, mL,
    fun s hs => (IsLocalization.map_units A (⟨s, hs⟩ : 𝔡.primeCompl)).map m,
    onto.forall.2 fun z => ?_, fun r hr => ?_, fun O _ f hL hu => ?_, onto.forall.2 fun z hz => ?_,
    onto.forall.2 fun z ⟨w, hw⟩ => ?_, onto.forall₂.2 fun a b => ?_⟩
  · obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj 𝔡.primeCompl z
    exact ⟨b, b.2, a, by simpa using congrArg m h.symm⟩
  · obtain ⟨s, hs, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔡.primeCompl A (.span {S.L}) r).1
      (by rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ← ker])
    exact ⟨s, hs, Ideal.mem_span_singleton.1 h⟩
  · obtain ⟨F, hF⟩ : ∃ F : A →+* O, ∀ r, F (algebraMap Λ A r) = f r :=
      ⟨IsLocalization.lift (M := 𝔡.primeCompl) (g := f) fun y => hu y y.2, IsLocalization.lift_eq _⟩
    refine ⟨m.liftOfSurjective onto ⟨F, fun x hx => ?_⟩, fun r =>
      (RingHom.liftOfRightInverse_comp_apply m _ _ _ _).trans (hF r)⟩
    obtain ⟨y, rfl⟩ := (ker x).1 hx
    simp [hF, hL]
  · obtain ⟨y, hy⟩ := (ker (S.p * z)).1 (by simpa using hz)
    obtain ⟨y, rfl⟩ := r2 _ _ hy.symm
    exact (ker _).2 ⟨y, sub_eq_zero.1 (r1 _ (by linear_combination hy))⟩
  · obtain ⟨w, rfl⟩ := onto w
    obtain ⟨y, hy⟩ := (ker (algebraMap Λ A S.L' * z - S.p * w)).1 (by simpa [sub_eq_zero] using hw)
    obtain ⟨a, b, rfl⟩ := r3 z w y (by linear_combination -hy)
    simp [mL]
  · have H (x) := (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔡 x).2
    have := mem2 (H _ (J_le.1 good.le).2.2) (H _ (J_le.1 good.le).1) a b rfl
    have := (isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal A).neg_mem this)).map m
    rw [sub_neg_eq_add] at this
    simpa using this

theorem pair_mono (l : R) {a b : R} (h : a ∣ b) : Ideal.span {l, b} ≤ Ideal.span {l, a} := by
  rw [Ideal.span_insert, Ideal.span_insert]
  exact sup_le_sup_left (Ideal.span_singleton_le_span_singleton.2 h) _

theorem pair_of_dvd {l a b : R} (h : a ∣ b) : b ∈ Ideal.span {l, a} :=
  pair_mono l h (Ideal.subset_span (by simp))

variable (S R) in
theorem q_eq : ∃ n : ℕ, (S.q : R) = S.p ^ (n + 1) := S.pow.imp fun n h => by simp [h]

variable (S R) in
theorem p_dvd_q : (S.p : R) ∣ S.q := let ⟨_, h⟩ := q_eq R S; h ▸ dvd_pow_self _ (by simp)

namespace Loc
variable (H : Loc S 𝔶 𝔡 ι)
include H

theorem cancel_pow (n : ℕ) {x y : R} (h : S.p ^ n * x = S.p ^ n * y) : x = y :=
  (isLeftRegular_of_non_zero_divisor _ H.p_regular).pow n h

theorem cancel {x y : R} (h : S.q * x = S.q * y) : x = y :=
  let ⟨n, e⟩ := q_eq R S; H.cancel_pow (n + 1) (e ▸ h)

theorem dvd {z : R} : (S.q : R) ∣ ι S.L' * z → (S.q : R) ∣ z := by
  obtain ⟨n, e⟩ := q_eq R S
  rw [e]
  induction n + 1 with
  | zero => simp
  | succ k ih =>
    rintro ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := ih ⟨S.p * w, by linear_combination hw⟩
    rw [pow_succ]
    exact mul_dvd_mul_left _ (H.regularModP _ ⟨w, H.cancel_pow k (by linear_combination hw)⟩)

theorem isUnit {x y m : R} (hm : (S.p : R) ∣ m) (h : Rel ι (.span {ι S.L', m}) 𝔡 x y) (hy : IsUnit y) :
    IsUnit x := by
  obtain ⟨s, -, t, ht, h⟩ := h
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 (pair_mono _ hm h)
  obtain ⟨w, hw⟩ := ((H.unit t ht).mul hy).exists_left_inv
  exact isUnit_of_dvd_unit ⟨w * ι s, by linear_combination w * h - hw⟩ (H.jac (w * a) (w * b))

variable (site : S.Site 𝔶 ψ)
include site

theorem mem_iff (k : ℕ) (r : Λ) : ι r ∈ Ideal.span {ι S.L', (S.p : R) ^ k} ↔ (S.p : D) ^ k ∣ ψ r := by
  have P := H.good.prime
  have := site.dom
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 h
    obtain ⟨s, hs, a', ha⟩ := H.surj a
    obtain ⟨t, ht, b', hb⟩ := H.surj b
    obtain ⟨u, hu, c, e⟩ := H.ker (s * t * r - t * a' * S.L' - s * b' * S.p ^ k) (by simp [ha, hb, ← h]; ring)
    have e := congrArg ψ e
    simp only [map_mul, map_sub, site.mapL, site.mapL', map_pow, map_natCast] at e
    exact site.prime.pow_dvd_of_dvd_mul_left k (site.not_dvd H.le H.good.le (P.mul_notMem hu (P.mul_notMem hs ht)))
      ⟨ψ (u * s * b'), by simp only [map_mul]; linear_combination e⟩
  · obtain ⟨s, hs, h⟩ := (site.pow_dvd_iff k r).1 h
    obtain ⟨a, b, c, h⟩ := Submodule.mem_span_triple.1 h
    rw [← Ideal.unit_mul_mem_iff_mem _ (H.unit s fun e => hs (H.le e)), ← map_mul, ← h]
    exact Ideal.mem_span_pair.2 ⟨ι c, ι a, by simp [H.mapL, add_comm]⟩

theorem mem_good (le : 𝔤 ≤ 𝔶) (good : S.Good 𝔤) (r : Λ) (h : ι r ∈ Ideal.span {ι S.L', (S.p : R)}) : r ∈ 𝔤 := by
  have := good.prime
  by_contra hr
  exact site.not_dvd le good.le hr (by simpa using (H.mem_iff site 1 r).1 (by simpa using h))

theorem spread (r : Λ) (h : ι r ∈ Ideal.span {ι S.L', (S.q : R)}) :
    ∃ s ∉ 𝔶, ∃ a b, ι s * ι r = ι a * ι S.L' + ι b * S.q := by
  obtain ⟨n, e⟩ := q_eq R S
  rw [e, H.mem_iff site, site.pow_dvd_iff] at h
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨a, b, c, h⟩ := Submodule.mem_span_triple.1 h
  exact ⟨s, hs, c, a, by rw [← map_mul, ← h]; simp [H.mapL, e, add_comm]⟩

theorem hartogs' {k : ℕ} {x y : R} (hy : IsUnit y)
    (h : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → Rel ι (.span {ι S.L', (S.p : R) ^ k}) 𝔤 x y) :
    ∃ s ∉ 𝔶, ∃ r, ι s * x - ι r * y ∈ Ideal.span {ι S.L', (S.p : R) ^ k} := by
  have := H.good.prime
  obtain ⟨z, rfl⟩ : y ∣ x := hy.dvd
  obtain ⟨d, hd, n, e⟩ := H.surj z
  have key (s r) : ι s * (y * z) - ι r * y ∈ Ideal.span {ι S.L', (S.p : R) ^ k} ↔
      (S.p : D) ^ k ∣ ψ s * ψ n - ψ r * ψ d := by
    rw [← Ideal.unit_mul_mem_iff_mem _ (H.unit d hd),
      show ι d * (ι s * (y * z) - ι r * y) = y * ι (s * n - r * d) by simp [e]; ring,
      Ideal.unit_mul_mem_iff_mem _ hy, H.mem_iff site]
    simp
  simp only [Rel, key] at h ⊢
  exact H.nodal.hartogs site (site.not_dvd H.le H.good.le hd) fun 𝔤 le g _ _ =>
    let ⟨s, hs, r, _, h⟩ := h 𝔤 le g; ⟨s, hs, r, h⟩

theorem hartogs {m x y : R} (hm : ∃ k : ℕ, m = S.p ^ (k + 1)) (hy : IsUnit y)
    (h : ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → Rel ι (.span {ι S.L', m}) 𝔤 x y) : Rel ι (.span {ι S.L', m}) 𝔶 x y := by
  obtain ⟨k, rfl⟩ := hm
  have d : (S.p : R) ∣ S.p ^ (k + 1) := dvd_pow_self _ (by simp)
  obtain ⟨s, hs, r, e⟩ := H.hartogs' site hy h
  obtain ⟨s', hs', r', e'⟩ := H.hartogs' site (H.isUnit d (h _ H.le H.good) hy) fun 𝔤 a b => (h 𝔤 a b).symm
  have := H.le <| H.mem_good site H.le H.good (s * s' - r * r') <| pair_mono _ d <|
    (Ideal.unit_mul_mem_iff_mem _ hy).1 (mem2 e e' (ι r') (ι s) (by simp; ring))
  exact ⟨s, hs, r, fun hr => site.isPrime.mul_notMem hs hs' (mem2 this hr 1 r' (by ring)), e⟩

end Loc
end ArtinAllFields.EisensteinContinuation₃.TrivialisationTwist
