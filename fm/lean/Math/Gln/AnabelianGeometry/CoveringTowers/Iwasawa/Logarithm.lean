import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cotangent
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Filter Topology

section Ring

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {x y l x' y' l' : R}

variable (p) in
def IsLogRatio (x y l : R) : Prop :=
  ∀ n : ℕ, ((p : R) ^ (n + 1)) ^ 2 ∣ x ^ p ^ n - y ^ p ^ n * (1 + p ^ (n + 1) * l)

namespace IsLogRatio

theorem refl (x : R) : IsLogRatio p x x 0 := fun _ => by simp

theorem mul (h : IsLogRatio p x y l) (h' : IsLogRatio p x' y' l') :
    IsLogRatio p (x * x') (y * y') (l + l') := fun n => by
  obtain ⟨c, hc⟩ := h n
  obtain ⟨d, hd⟩ := h' n
  refine ⟨y ^ p ^ n * y' ^ p ^ n * l * l' + c * x' ^ p ^ n + d * y ^ p ^ n * (1 + p ^ (n + 1) * l), ?_⟩
  linear_combination x' ^ p ^ n * hc + y ^ p ^ n * (1 + p ^ (n + 1) * l) * hd

protected theorem map {F : Type*} [FunLike F R S] [RingHomClass F R S] (h : IsLogRatio p x y l)
    (f : F) : IsLogRatio p (f x) (f y) (f l) := fun n => by simpa using map_dvd f (h n)

theorem unique [IsNoetherianRing R] [IsLocalRing R] (h : IsLogRatio p x y l) (h' : IsLogRatio p x y l')
    (hy : IsUnit y) (hreg : IsLeftRegular (p : R)) (hp : ¬IsUnit (p : R)) : l = l' := by
  rw [← sub_eq_zero, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.span_singleton_ne_top hp), Ideal.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← (hy.pow (p ^ n)).dvd_mul_left]
  obtain ⟨c, hc⟩ := dvd_sub (h' n) (h n)
  exact ⟨p * c, hreg.pow (n + 1) (by linear_combination hc)⟩

theorem of_sq_eq_zero {a : R} (ha : a ^ 2 = 0) (c : R) :
    IsLogRatio p ((1 + a) ^ p) (1 + p * c * a) ((1 - c) * a) := fun n => by
  have key (d : R) (m : ℕ) : (1 + d * a) ^ m = 1 + m * d * a := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ]; linear_combination m * d ^ 2 * ha
  rw [← pow_mul (1 + a), key, ← one_mul a, key]
  exact ⟨-c * (1 - c) * a ^ 2, by push_cast; ring⟩

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

private theorem isClosed_dvd {X : Type*} [TopologicalSpace X] (c : R) {f : X → R} (hf : Continuous f) :
    IsClosed {z | c ∣ f z} := by
  simpa only [Set.preimage, Set.mem_range, dvd_def, eq_comm] using
    (isCompact_range (continuous_const_mul c)).isClosed.preimage hf

theorem isClosed {X : Type*} [TopologicalSpace X] {x y l : X → R} (hx : Continuous x)
    (hy : Continuous y) (hl : Continuous l) : IsClosed {z | IsLogRatio p (x z) (y z) (l z)} := by
  simp only [IsLogRatio, Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_dvd _ (by fun_prop)

theorem exists_of_dvd (hp : p.Prime) (hp2 : p ≠ 2) (hy : IsUnit y) (h : (p : R) ∣ x - y) :
    ∃ l, IsLogRatio p x y l := by
  obtain ⟨a, ha⟩ := hy.mul_left_dvd.2 h
  let C (n : ℕ) : Set R := {l | ((p : R) ^ (n + 1)) ^ 2 ∣ (1 + p * a) ^ p ^ n - (1 + p ^ (n + 1) * l)}
  have key (N : ℕ) : ∃ l, (1 + p * a) ^ p ^ N = 1 + p ^ (N + 1) * l ∧ ∀ n < N, l ∈ C n := by
    induction N with
    | zero => exact ⟨a, by simp⟩
    | succ N ih =>
      obtain ⟨l, hl, ih⟩ := ih
      obtain ⟨c, hc⟩ := ZMod.exists_one_add_mul_pow_prime_eq (u := (p : R) ^ (N + 1)) hp dvd_rfl
        (dvd_trans ⟨p ^ N, by ring⟩ (pow_dvd_pow _ (show 3 ≤ p from hp.two_le.lt_of_ne' hp2))) l
      refine ⟨l + p ^ (N + 1) * c, by rw [pow_succ, pow_mul, hl, hc]; ring, fun n hn => ?_⟩
      obtain ⟨d, hd⟩ : l ∈ C n := (Nat.lt_succ_iff_lt_or_eq.1 hn).elim (ih n) fun e => by simp [C, e, hl]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hn)
      exact ⟨d - p ^ k * c, by linear_combination hd⟩
  obtain ⟨l, hl⟩ := CompactSpace.iInter_nonempty (t := C) (fun n => isClosed_dvd _ (by fun_prop))
    fun s => (key (s.sup id + 1)).imp fun l hl =>
      Set.mem_iInter₂.2 fun n hn => hl.2 n (Nat.lt_succ_of_le (s.le_sup (f := id) hn))
  obtain rfl : x = y * (1 + p * a) := by linear_combination ha
  refine ⟨l, fun n => ?_⟩
  rw [mul_pow, ← mul_sub]
  exact Dvd.dvd.mul_left (Set.mem_iInter.1 hl n) _

end IsLogRatio

end Ring

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]
  [CommGroup T'] [TopologicalSpace T'] [IsFree p T'] {u v a b : Iwasawa p T}

def frobeniusLift : Iwasawa p T →ₐ[ℤ_[p]] Iwasawa p T := map p (IsFree.powerMap (p : ℤ_[p]))

@[simp]
theorem frobeniusLift_of (t : T) : frobeniusLift (of p t) = of p t ^ p := by simp [frobeniusLift]

@[fun_prop]
theorem continuous_frobeniusLift : Continuous (frobeniusLift : Iwasawa p T → _) :=
  continuous_ringHom frobeniusLift.toRingHom

theorem map_frobeniusLift (f : T →ₜ* T') (a : Iwasawa p T) :
    map p f (frobeniusLift a) = frobeniusLift (map p f a) := by
  simp only [frobeniusLift, map_map]
  congr 2
  exact DFunLike.ext _ _ (IsFree.map_powerMap f _)

theorem dvd_pow_sub_frobeniusLift (a : Iwasawa p T) : (p : Iwasawa p T) ∣ a ^ p - frobeniusLift a := by
  refine induction_on (P := fun a => (p : Iwasawa p T) ∣ a ^ p - frobeniusLift a) a
    (IsLogRatio.isClosed_dvd _ (by fun_prop)) (by simp) fun a b ⟨c, hc⟩ ⟨d, hd⟩ => ?_
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) a b
  exact ⟨c + d + a * b * r, by rw [map_add]; linear_combination hr + hc + hd⟩

theorem frobeniusLift_sub_mem_pow {n : ℕ} (ha : a ∈ augmentationIdeal p T ^ n) :
    frobeniusLift a - p ^ n * a ∈ augmentationIdeal p T ^ (n + 1) := by
  induction n generalizing a with
  | zero => simp [mem_augmentationIdeal, frobeniusLift, augmentation_map]
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => ?_
    · have h : frobeniusLift b - p • b ∈ augmentationIdeal p T ^ 2 := by
        rw [mem_sq_iff_cotangent, map_sub, map_sub, map_nsmul, map_nsmul, ← of_barycentre,
          frobeniusLift, augmentation_map, barycentre_map]
        simp [mem_augmentationIdeal.1 hb]
      have h₁ := Ideal.mul_mem_mul
        (show frobeniusLift a ∈ _ from map_mem_augmentationIdeal_pow _ ha) h
      have h₂ := Ideal.mul_mem_mul (ih ha) (Ideal.mul_mem_left _ (p : Iwasawa p T) hb)
      rw [← pow_add] at h₁
      rw [← pow_succ] at h₂
      convert add_mem h₁ h₂ using 1
      rw [map_mul, nsmul_eq_mul]
      ring
    · rw [map_add, mul_add, add_sub_add_comm]
      exact add_mem ha hb

theorem isUnit_of_augmentation_eq_one (hu : augmentation p T u = 1) : IsUnit u :=
  .of_map (augmentation p T) u (hu ▸ isUnit_one)

private theorem isUnit_one_sub_pow (n : ℕ) : IsUnit (1 - p ^ (n + 1) : Iwasawa p T) :=
  IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
    (Ideal.pow_mem_of_mem _ (p_mem_maximalIdeal p T) _ n.succ_pos)

private theorem isLeftRegular_quotient (n : ℕ) :
    IsLeftRegular (p : Iwasawa p T ⧸ augmentationIdeal p T ^ n) := by
  refine isLeftRegular_iff_right_eq_zero_of_mul.2 (Ideal.Quotient.mk_surjective.forall.2 fun a h => ?_)
  rw [← nsmul_eq_mul, ← map_nsmul] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, (IsFree.isBasis p T).mem_augmentationIdeal_pow_iff] at h ⊢
  simp only [map_nsmul] at h
  simpa [(Fact.out : p.Prime).ne_zero] using h

def integralLog (u : Iwasawa p T) : Iwasawa p T :=
  Classical.epsilon (IsLogRatio p (u ^ p) (frobeniusLift u))

def integralExp (a : Iwasawa p T) : Iwasawa p T :=
  Function.invFunOn integralLog {u | u - 1 ∈ augmentationIdeal p T ^ 2} a

theorem integralLog_eq (hu : augmentation p T u = 1) (h : IsLogRatio p (u ^ p) (frobeniusLift u) a) :
    integralLog u = a :=
  IsLogRatio.unique (Classical.epsilon_spec ⟨a, h⟩) h ((isUnit_of_augmentation_eq_one hu).map _)
    (IsRegular.of_ne_zero (prime_p p T).ne_zero).left (p_mem_maximalIdeal p T)

@[simp]
theorem integralLog_of (t : T) : integralLog (of p t) = 0 :=
  integralLog_eq (augmentation_of t) (by rw [frobeniusLift_of]; exact .refl _)

@[simp]
theorem integralLog_one : integralLog (1 : Iwasawa p T) = 0 := integralLog_of 1

variable (hp : p ≠ 2)
include hp

theorem isLogRatio_integralLog (hu : augmentation p T u = 1) :
    IsLogRatio p (u ^ p) (frobeniusLift u) (integralLog u) :=
  Classical.epsilon_spec <| IsLogRatio.exists_of_dvd Fact.out hp ((isUnit_of_augmentation_eq_one hu).map _)
    (dvd_pow_sub_frobeniusLift u)

theorem integralLog_mul (hu : augmentation p T u = 1) (hv : augmentation p T v = 1) :
    integralLog (u * v) = integralLog u + integralLog v := by
  refine integralLog_eq (by simp [hu, hv]) ?_
  rw [mul_pow, map_mul]
  exact (isLogRatio_integralLog hp hu).mul (isLogRatio_integralLog hp hv)

theorem map_integralLog (f : T →ₜ* T') (hu : augmentation p T u = 1) :
    map p f (integralLog u) = integralLog (map p f u) := by
  refine (integralLog_eq ((augmentation_map f u).trans hu) ?_).symm
  rw [← map_pow, ← map_frobeniusLift]
  exact (isLogRatio_integralLog hp hu).map _

theorem continuousOn_integralLog : ContinuousOn integralLog {u | augmentation p T u = 1} := by
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_of_isClosed_graph ?_)
  convert IsLogRatio.isClosed (p := p) (X := {u | augmentation p T u = 1} × Iwasawa p T)
    (x := fun z => z.1.1 ^ p) (y := fun z => frobeniusLift z.1.1) (by fun_prop) (by fun_prop)
    continuous_snd using 1
  ext ⟨u, a⟩
  exact ⟨fun h : integralLog u.1 = a => h ▸ isLogRatio_integralLog hp u.2, integralLog_eq u.2⟩

theorem integralLog_sub_mem_pow {n : ℕ} (ha : a ∈ augmentationIdeal p T ^ (n + 1)) :
    integralLog (1 + a) - (1 - p ^ n : Iwasawa p T) * a ∈ augmentationIdeal p T ^ (n + 2) := by
  let π := Ideal.Quotient.mk (augmentationIdeal p T ^ (n + 2))
  have : Nontrivial (Iwasawa p T ⧸ augmentationIdeal p T ^ (n + 2)) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self (by simp)))
  have := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  have hu : augmentation p T (1 + a) = 1 := augmentation_eq_one_of_mem_pow n.succ_ne_zero (by simpa)
  have hsq : π a ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, sq, pow_succ]
    exact Ideal.mul_mem_mul ha (Ideal.pow_le_self n.succ_ne_zero ha)
  have hψ : π (frobeniusLift a) = π (p ^ (n + 1) * a) :=
    Ideal.Quotient.eq.2 (frobeniusLift_sub_mem_pow ha)
  refine Ideal.Quotient.eq.1 (((isLogRatio_integralLog hp hu).map π).unique (l' := π _) ?_
    (((isUnit_of_augmentation_eq_one hu).map _).map _) (isLeftRegular_quotient _)
    fun h => p_mem_maximalIdeal p T (.of_map π _ h))
  simpa only [map_add, map_sub, map_one, map_mul, map_pow, map_natCast, hψ, ← pow_succ'] using
    IsLogRatio.of_sq_eq_zero (p := p) hsq (p ^ n)

theorem integralLog_mem_sq (hu : augmentation p T u = 1) :
    integralLog u ∈ augmentationIdeal p T ^ 2 := by
  have h := integralLog_sub_mem_pow hp (T := T) (n := 0) (a := u - 1)
    (by simp [mem_augmentationIdeal, hu])
  rwa [add_sub_cancel, pow_zero, sub_self, zero_mul, sub_zero, zero_add] at h

theorem eq_of_integralLog_eq (hu : augmentation p T u = 1) (hv : augmentation p T v = 1)
    (hb : barycentre u = barycentre v) (h : integralLog u = integralLog v) : u = v := by
  obtain ⟨w, rfl⟩ : v ∣ u := (isUnit_of_augmentation_eq_one hv).dvd
  rw [map_mul, hv, one_mul] at hu
  rw [barycentre_mul_of_augmentation hv hu, mul_eq_left] at hb
  rw [integralLog_mul hp hv hu, add_eq_left] at h
  have key (n : ℕ) : w - 1 ∈ augmentationIdeal p T ^ (n + 2) := by
    induction n with
    | zero => exact sub_one_mem_sq_iff.2 ⟨hu, hb⟩
    | succ n ih =>
      have := integralLog_sub_mem_pow hp ih
      rwa [add_sub_cancel, h, zero_sub, neg_mem_iff,
        Ideal.unit_mul_mem_iff_mem _ (isUnit_one_sub_pow n)] at this
  have : w - 1 = 0 := (Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top').le
    (Ideal.mem_iInf.2 fun n => Ideal.pow_le_pow_right (n.le_add_right 2) (key n))
  rw [sub_eq_zero.1 this, mul_one]

private theorem isClosed_image_integralLog {s : Set (Iwasawa p T)} (hs : IsClosed s) :
    IsClosed (integralLog '' ({u | u - 1 ∈ augmentationIdeal p T ^ 2} ∩ s)) :=
  ((((isClosed_ideal _).preimage (continuous_sub_right 1)).inter hs).isCompact.image_of_continuousOn
    ((continuousOn_integralLog hp).mono fun _ h => (sub_one_mem_sq_iff.1 h.1).1)).isClosed

theorem bijOn_integralLog : Set.BijOn integralLog {u | u - 1 ∈ augmentationIdeal p T ^ 2}
    (augmentationIdeal p T ^ 2 : Ideal _) := by
  refine ⟨fun u hu => integralLog_mem_sq hp (sub_one_mem_sq_iff.1 hu).1, fun u hu v hv => ?_,
    fun a ha => ?_⟩
  · have hu := sub_one_mem_sq_iff.1 hu
    have hv := sub_one_mem_sq_iff.1 hv
    exact eq_of_integralLog_eq hp hu.1 hv.1 (hu.2.trans hv.2.symm)
  have key (n : ℕ) : ∃ u, u - 1 ∈ augmentationIdeal p T ^ 2 ∧
      integralLog u - a ∈ augmentationIdeal p T ^ (n + 2) := by
    induction n with
    | zero => exact ⟨1, by simpa⟩
    | succ n ih =>
      obtain ⟨u, hu, h⟩ := ih
      obtain ⟨b, hb⟩ := (isUnit_one_sub_pow n).dvd (a := a - integralLog u)
      rw [sub_mem_comm_iff, hb, Ideal.unit_mul_mem_iff_mem _ (isUnit_one_sub_pow n)] at h
      have h₂ := Ideal.pow_le_pow_right (Nat.le_add_left 2 n) h
      refine ⟨u * (1 + b), by convert add_mem hu (Ideal.mul_mem_left _ u h₂) using 1; ring, ?_⟩
      rw [integralLog_mul hp (sub_one_mem_sq_iff.1 hu).1 (by simp [(mem_sq_iff.1 h₂).1])]
      convert integralLog_sub_mem_pow hp h using 1
      linear_combination -hb
  choose u hu h using key
  have lim : Tendsto (fun n => integralLog (u n)) atTop (𝓝 a) :=
    tendsto_sub_nhds_zero_iff.1 <| (hasBasis_nhds_zero_maximalIdeal_pow p T).tendsto_right_iff.2
      fun m _ => (eventually_ge_atTop m).mono fun n hn => Ideal.pow_right_mono
        (augmentationIdeal_lt_maximalIdeal p T).le m (Ideal.pow_le_pow_right (by omega) (h n))
  simpa using (isClosed_image_integralLog hp isClosed_univ).mem_of_tendsto lim
    (.of_forall fun n => ⟨u n, ⟨hu n, trivial⟩, rfl⟩)

theorem integralExp_sub_one_mem_sq (ha : a ∈ augmentationIdeal p T ^ 2) :
    integralExp a - 1 ∈ augmentationIdeal p T ^ 2 := (bijOn_integralLog hp).surjOn.mapsTo_invFunOn ha

theorem augmentation_integralExp (ha : a ∈ augmentationIdeal p T ^ 2) :
    augmentation p T (integralExp a) = 1 := (sub_one_mem_sq_iff.1 (integralExp_sub_one_mem_sq hp ha)).1

theorem barycentre_integralExp (ha : a ∈ augmentationIdeal p T ^ 2) :
    barycentre (integralExp a) = 1 := (sub_one_mem_sq_iff.1 (integralExp_sub_one_mem_sq hp ha)).2

theorem integralLog_integralExp (ha : a ∈ augmentationIdeal p T ^ 2) :
    integralLog (integralExp a) = a := (bijOn_integralLog hp).invOn_invFunOn.2 ha

theorem integralExp_integralLog (hu : u - 1 ∈ augmentationIdeal p T ^ 2) :
    integralExp (integralLog u) = u := (bijOn_integralLog hp).invOn_invFunOn.1 hu

theorem map_integralExp (f : T →ₜ* T') (ha : a ∈ augmentationIdeal p T ^ 2) :
    map p f (integralExp a) = integralExp (map p f a) := by
  have h := map_mem_augmentationIdeal_pow f (integralExp_sub_one_mem_sq hp ha)
  rw [map_sub, map_one] at h
  rw [← integralExp_integralLog hp h, ← map_integralLog hp f (augmentation_integralExp hp ha),
    integralLog_integralExp hp ha]

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
