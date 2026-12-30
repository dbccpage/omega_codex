import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
open Filter Topology Finset
noncomputable section
namespace ArtinSoluble.L.Bdry
variable {α R R' B : Type} [CommRing R] [CommRing R'] [CommRing B] {I : Ideal R} {T : R} {I' : Ideal R'} {T' : R'}
  {x y : Bdry I T} {c c' m m' : ℕ} {b b' : ℕ → R}

theorem pow_mul_inv_pow (j : ℕ) : algebraMap R (Bdry I T) T ^ j * inv I T ^ j = 1 := by
  rw [← mul_pow, T_mul_inv, one_pow]

theorem term_eq (a : R) {i j : ℕ} (h : i ≤ j) :
    algebraMap R _ (T ^ (j - i) * a) * inv I T ^ j = algebraMap R _ a * inv I T ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, map_mul, map_pow]
  linear_combination (algebraMap R _ a * inv I T ^ i) * pow_mul_inv_pow (I := I) (T := T) d

theorem isUnit_inv : IsUnit (inv I T) := Units.isUnit _

theorem algebraMap_mem {k : ℕ} {a : R} (h : a ∈ I ^ k) : algebraMap R _ a ∈ ideal I T ^ k := by
  rw [ideal, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h

variable (I T) in
def toQuot (k : ℕ) : Bdry I T →+* Localization.Away T ⧸ I.map (algebraMap R (Localization.Away T)) ^ k :=
  (AdicCompletion.evalₐ (I.map (algebraMap R (Localization.Away T))) k).toRingHom

theorem toQuot_ofAway (k : ℕ) (a) : toQuot I T k (ofAway I T a) = Ideal.Quotient.mk _ a :=
  (AdicCompletion.evalₐ (I.map (algebraMap R (Localization.Away T))) k).commutes a

theorem exists_of_algebraMap_mem {k : ℕ} {a : R} (h : algebraMap R _ a ∈ ideal I T ^ k) : ∃ j, T ^ j * a ∈ I ^ k := by
  have key (a : R) : toQuot I T k (algebraMap R _ a) = 0 ↔ ∃ s ∈ Submonoid.powers T, s * a ∈ I ^ k := by
    rw [← ofAway_algebraMap, toQuot_ofAway, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers T)]
  have : (I ^ k).map (algebraMap R _) ≤ RingHom.ker (toQuot I T k) :=
    Ideal.map_le_iff_le_comap.2 fun a ha => (key a).2 ⟨1, one_mem _, by rwa [one_mul]⟩
  obtain ⟨_, ⟨j, rfl⟩, h⟩ := (key a).1 (this (by rwa [Ideal.map_pow]))
  exact ⟨j, h⟩

theorem algebraMap_mem_iff [Regular I T] {k : ℕ} {a : R} : algebraMap R _ a ∈ ideal I T ^ k ↔ a ∈ I ^ k := by
  refine ⟨fun h => ?_, algebraMap_mem⟩
  obtain ⟨j, h⟩ := exists_of_algebraMap_mem h
  induction j with
  | zero => simpa using h
  | succ j ih => exact ih (Regular.out (T := T) _ _ (by rwa [← mul_assoc, ← pow_succ']))

theorem term_mem_iff [Regular I T] {k j : ℕ} {a : R} : algebraMap R _ a * inv I T ^ j ∈ ideal I T ^ k ↔ a ∈ I ^ k := by
  rw [Ideal.mul_unit_mem_iff_mem _ (isUnit_inv.pow j), algebraMap_mem_iff]

theorem approx_of_fg (hI : I.FG) (x : Bdry I T) (k : ℕ) :
    ∃ (a : R) (m : ℕ), x - algebraMap R _ a * inv I T ^ m ∈ ideal I T ^ k := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (toQuot I T k x)
  obtain ⟨m, a, h⟩ := IsLocalization.Away.surj T s
  refine ⟨a, m, ?_⟩
  rw [← ofAway_algebraMap, ← h, map_mul, map_pow, ofAway_algebraMap, mul_assoc, pow_mul_inv_pow, mul_one]
  have key (J : Ideal (Localization.Away T)) (hJ : J.FG) (z : AdicCompletion J (Localization.Away T))
      (h0 : AdicCompletion.evalₐ J k z = 0) : z ∈ J.map (algebraMap _ (AdicCompletion J (Localization.Away T))) ^ k := by
    have h := SetLike.ext_iff.1 (AdicCompletion.pow_smul_top_eq_ker_eval (M := Localization.Away T) (n := k) hJ) z
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, LinearMap.mem_ker, Ideal.map_pow] at h
    rw [h, ← AdicCompletion.factor_evalₐ_eq_eval _ z (by simp), h0]; exact RingHom.map_zero _
  have key := key _ (hI.map (algebraMap R _))
  rw [Ideal.map_map] at key
  exact key (x - ofAway I T s) (show toQuot I T k (x - ofAway I T s) = 0 by rw [map_sub, toQuot_ofAway, hs, sub_self])

theorem OrderZero.mul (h : OrderZero x) (k : OrderZero y) : OrderZero (x * y) := by
  obtain ⟨u, hu⟩ := h; obtain ⟨v, hv⟩ := k
  exact ⟨u * v, by rw [Units.val_mul, map_mul]; exact Ideal.mul_sub_mul_mem _ hu hv⟩

theorem OrderZero.of_mul (h : OrderZero (x * y)) (k : OrderZero y) : OrderZero x := by
  obtain ⟨u, hu⟩ := h; obtain ⟨v, hv⟩ := k
  refine ⟨u / v, (Ideal.mul_unit_mem_iff_mem _ (v.isUnit.map (algebraMap R _))).1 ?_⟩
  rw [sub_mul, ← map_mul, ← Units.val_mul, div_mul_cancel]
  convert sub_mem hu (Ideal.mul_mem_left _ x hv) using 1; ring

theorem orderZero_algebraMap {a : R} (h : IsUnit a) : OrderZero (algebraMap R (Bdry I T) a) := ⟨h.unit, by simp⟩
theorem orderZero_one : OrderZero (1 : Bdry I T) := ⟨1, by simp⟩
theorem OrderZero.of_sub_mem (h : OrderZero x) (k : y - x ∈ ideal I T) : OrderZero y :=
  h.imp fun _ h => by simpa using add_mem k h

section
variable [IsNoetherianRing R]
instance instIsNoetherianRing : IsNoetherianRing (Bdry I T) := CA.isNoetherianRing_adicCompletion _
instance instFlat : Module.Flat R (Bdry I T) :=
  Module.Flat.trans R (Localization.Away T) (AdicCompletion (I.map (algebraMap R (Localization.Away T))) (Localization.Away T))

theorem approx (x : Bdry I T) (k : ℕ) : ∃ (a : R) (m : ℕ), x - algebraMap R _ a * inv I T ^ m ∈ ideal I T ^ k :=
  approx_of_fg I.fg_of_isNoetherianRing x k

theorem approx_one (x : Bdry I T) : ∃ (a : R) (m : ℕ), x - algebraMap R _ a * inv I T ^ m ∈ ideal I T := by
  simpa using approx x 1

omit [IsNoetherianRing R] in
theorem map_mem_pow {J : Ideal B} {F : Bdry I T →+* B} (hJ : ∀ a ∈ I, F (algebraMap R _ a) ∈ J) {k : ℕ}
    (h : x ∈ ideal I T ^ k) : F x ∈ J ^ k :=
  Ideal.le_comap_pow F k (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hJ) k h)

theorem hom_ext (J : Ideal B) [IsHausdorff J B] {F F' : Bdry I T →+* B} (hJ : ∀ a ∈ I, F (algebraMap R _ a) ∈ J)
    (h : ∀ a, F (algebraMap R _ a) = F' (algebraMap R _ a)) : F = F' := by
  have hi : F (inv I T) = F' (inv I T) := ((isUnit_T I T).map F).mul_left_cancel <| by
    rw [← map_mul, h, ← map_mul]; simp
  refine RingHom.ext fun x => sub_eq_zero.1 (Iwasawa.Adic.eq_zero J fun k => ?_)
  obtain ⟨a, m, ha⟩ := approx x k
  simpa [h, hi] using sub_mem (map_mem_pow hJ ha) (map_mem_pow (F := F') (fun a ha => h a ▸ hJ a ha) ha)

theorem isUnit_of_sub_mem (h : IsUnit x) (k : y - x ∈ ideal I T) : IsUnit y := by
  have := isLocalHom_of_le_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (ideal I T))
  exact .of_map (Ideal.Quotient.mk (ideal I T)) _ (by rw [Ideal.Quotient.eq.2 k]; exact h.map _)

theorem OrderZero.isUnit (h : OrderZero x) : IsUnit x := h.elim fun u h => isUnit_of_sub_mem (u.isUnit.map _) h

theorem exists_hasExp (c m : ℕ) (h : ∀ k, b k ∈ I ^ k) : ∃ x : Bdry I T, HasExp c m x b := by
  obtain ⟨x, hx⟩ := Iwasawa.Adic.exists_sum (ideal I T) (fun k => algebraMap R _ (b k) * inv I T ^ (c * k + m))
    fun k => by simpa using Ideal.mul_mem_right _ _ (algebraMap_mem (h k))
  exact ⟨x, h, fun K => by simpa using neg_mem (hx K)⟩
end

namespace HasExp
theorem mono (h : HasExp c m x b) (hc : c ≤ c') (hm : m ≤ m') :
    HasExp c' m' x fun k => T ^ (c' * k + m' - (c * k + m)) * b k :=
  ⟨fun k => Ideal.mul_mem_left _ _ (h.mem k), fun K => by
    rw [sum_congr rfl fun k _ => term_eq (b k) (show c * k + m ≤ c' * k + m' by gcongr)]; exact h.sub_mem K⟩

theorem single {k : ℕ} {a : R} (h : a ∈ I ^ k) :
    HasExp c m (algebraMap R _ a * inv I T ^ (c * k + m)) fun j => if j = k then a else 0 := by
  refine ⟨fun j => by split_ifs with e <;> simp [e, h], fun K => ?_⟩
  simp only [apply_ite (algebraMap R (Bdry I T)), map_zero, ite_mul, zero_mul, sum_ite_eq', mem_range]
  split_ifs with e
  · simp
  · simpa using Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (not_lt.1 e) (algebraMap_mem h))

theorem add (h : HasExp c m x b) (k : HasExp c m y b') : HasExp c m (x + y) fun j => b j + b' j :=
  ⟨fun j => add_mem (h.mem j) (k.mem j), fun K => by
    simpa only [map_add, add_mul, sum_add_distrib, add_sub_add_comm] using add_mem (h.sub_mem K) (k.sub_mem K)⟩

theorem smul (h : HasExp c m x b) (a : R) : HasExp c m (algebraMap R _ a * x) fun j => a * b j :=
  ⟨fun j => Ideal.mul_mem_left _ _ (h.mem j), fun K => by
    simpa only [map_mul, mul_sub, mul_sum, mul_assoc] using Ideal.mul_mem_left _ (algebraMap R _ a) (h.sub_mem K)⟩

theorem sub (h : HasExp c m x b) (k : HasExp c m y b') : HasExp c m (x - y) fun j => b j - b' j := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem mul (h : HasExp c m x b) (k : HasExp c m' y b') :
    HasExp c (m + m') (x * y) fun n => ∑ i ∈ range (n + 1), b i * b' (n - i) := by
  refine ⟨fun n => sum_mem fun i hi => ?_, fun K => ?_⟩
  · simpa only [← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.1 hi)] using Ideal.mul_mem_mul (h.mem i) (k.mem (n - i))
  let X i := algebraMap R _ (b i) * inv I T ^ (c * i + m)
  let Y i := algebraMap R _ (b' i) * inv I T ^ (c * i + m')
  have e n : algebraMap R _ (∑ i ∈ range (n + 1), b i * b' (n - i)) * inv I T ^ (c * n + (m + m')) =
      ∑ i ∈ range (n + 1), X i * Y (n - i) := by
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
    simp only [X, Y, Nat.add_sub_cancel_left, map_mul]; ring
  simp only [e]
  rw [sum_range_diag_flip K fun i j => X i * Y j]
  have : (x - ∑ i ∈ range K, X i) * y + ∑ i ∈ range K, X i * (y - ∑ j ∈ range (K - i), Y j) ∈ ideal I T ^ K := by
    refine add_mem (Ideal.mul_mem_right _ _ (h.sub_mem K)) (sum_mem fun i hi => ?_)
    have := Ideal.mul_mem_mul (show X i ∈ _ from Ideal.mul_mem_right _ _ (algebraMap_mem (h.mem i))) (k.sub_mem (K - i))
    rwa [← pow_add, Nat.add_sub_cancel' (mem_range.1 hi).le] at this
  simpa only [sub_mul, mul_sub, sum_sub_distrib, sum_mul, mul_sum, sub_add_sub_cancel] using this

theorem sub_term_mem (h : HasExp c m x b) (K : ℕ) : x - algebraMap R _
    (∑ k ∈ range (K + 1), T ^ (c * K + m - (c * k + m)) * b k) * inv I T ^ (c * K + m) ∈ ideal I T ^ (K + 1) := by
  rw [map_sum, sum_mul, sum_congr rfl fun k hk => term_eq (b k)
    (show c * k + m ≤ c * K + m by gcongr; exact mem_range_succ_iff.1 hk)]
  exact h.sub_mem _
end HasExp

theorem Over.mono (h : Over c m x) (hc : c ≤ c') (hm : m ≤ m') : Over c' m' x := h.elim fun _ h => ⟨_, h.mono hc hm⟩
theorem over_term {k j : ℕ} {a : R} (h : a ∈ I ^ k) (hj : j ≤ c * k + m) : Over c m (algebraMap R _ a * inv I T ^ j) := by
  rw [← term_eq a hj]; exact ⟨_, .single (Ideal.mul_mem_left _ _ h)⟩
theorem over_algebraMap (a : R) : Over c m (algebraMap R (Bdry I T) a) := by
  simpa using over_term (I := I) (T := T) (c := c) (m := m) (k := 0) (a := a) (by simp) (Nat.zero_le _)
theorem over_inv_pow (m : ℕ) : Over c m (inv I T ^ m) := by
  simpa using over_term (I := I) (T := T) (c := c) (m := m) (k := 0) (a := 1) (j := m) (by simp) (by simp)
theorem over_inv : Over c 1 (inv I T) := by simpa using over_inv_pow (I := I) (T := T) (c := c) 1
theorem over_zero : Over c m (0 : Bdry I T) := by simpa using over_algebraMap (I := I) (T := T) (c := c) (m := m) 0
theorem over_one : Over c m (1 : Bdry I T) := by simpa using over_algebraMap (I := I) (T := T) (c := c) (m := m) 1
theorem Over.add (h : Over c m x) (k : Over c m y) : Over c m (x + y) := ⟨_, h.choose_spec.add k.choose_spec⟩
theorem Over.sub (h : Over c m x) (k : Over c m y) : Over c m (x - y) := ⟨_, h.choose_spec.sub k.choose_spec⟩
theorem Over.neg (h : Over c m x) : Over c m (-x) := by simpa using over_zero.sub h
theorem Over.mul (h : Over c m x) (k : Over c m' y) : Over c (m + m') (x * y) := ⟨_, h.choose_spec.mul k.choose_spec⟩
theorem Over.smul (h : Over c m x) (a : R) : Over c m (algebraMap R _ a * x) := ⟨_, h.choose_spec.smul a⟩
theorem Over.pow (h : Over c m x) (n : ℕ) : Over c (n * m) (x ^ n) := by
  induction n with
  | zero => simpa using over_one
  | succ n ih => simpa only [Nat.succ_mul, pow_succ] using ih.mul h
theorem Over.sum (s : Finset α) {x : α → Bdry I T} (h : ∀ i ∈ s, Over c m (x i)) : Over c m (∑ i ∈ s, x i) :=
  sum_induction x _ (fun _ _ => Over.add) over_zero h

theorem over_inv_pow_mul_iff (j : ℕ) : Over c (j + m) (inv I T ^ j * x) ↔ Over c m x := by
  refine ⟨fun ⟨b, h⟩ => ⟨b, h.mem, fun K => ?_⟩, (over_inv_pow j).mul⟩
  rw [← Ideal.unit_mul_mem_iff_mem _ (isUnit_inv.pow j), mul_sub, mul_sum]
  convert h.sub_mem K using 3; ring

theorem Over.exists_eq (h : Over c m x) : ∃ y, Over c 0 y ∧ x = inv I T ^ m * y := by
  obtain ⟨y, rfl⟩ := (isUnit_inv.pow m).dvd (a := x)
  exact ⟨y, (over_inv_pow_mul_iff m).1 h, rfl⟩

theorem Over.isOver (h : Over c m x) : IsOver x := ⟨c, m, h⟩
theorem IsOver.eventually (h : IsOver x) : ∀ᶠ n in atTop, Over n n x := by
  obtain ⟨c, m, h⟩ := h
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop m] with n a b using h.mono a b
theorem isOver_algebraMap (a : R) : IsOver (algebraMap R (Bdry I T) a) := ⟨0, 0, over_algebraMap a⟩
theorem isOver_inv : IsOver (inv I T) := ⟨0, 1, over_inv⟩
theorem IsOver.add (h : IsOver x) (k : IsOver y) : IsOver (x + y) :=
  (h.eventually.and k.eventually).exists.elim fun _ h => (h.1.add h.2).isOver
theorem IsOver.sub (h : IsOver x) (k : IsOver y) : IsOver (x - y) :=
  (h.eventually.and k.eventually).exists.elim fun _ h => (h.1.sub h.2).isOver
theorem IsOver.mul (h : IsOver x) (k : IsOver y) : IsOver (x * y) :=
  (h.eventually.and k.eventually).exists.elim fun _ h => (h.1.mul h.2).isOver

variable (I T) in
def dagger : Subalgebra R (Bdry I T) where
  carrier := {x | IsOver x}
  mul_mem' := IsOver.mul
  add_mem' := IsOver.add
  algebraMap_mem' := isOver_algebraMap

theorem over_iff [Regular I T] : Over c m x ↔
    ∀ k, ∃ a, x - algebraMap R _ a * inv I T ^ (c * k + m) ∈ ideal I T ^ (k + 1) := by
  refine ⟨fun ⟨b, h⟩ k => ⟨_, h.sub_term_mem k⟩, fun h => ?_⟩
  choose a ha using h
  let b : ℕ → R := fun k => k.casesOn (a 0) fun k => a (k + 1) - T ^ (c * (k + 1) + m - (c * k + m)) * a k
  have e k : algebraMap R _ (b (k + 1)) * inv I T ^ (c * (k + 1) + m) =
      algebraMap R _ (a (k + 1)) * inv I T ^ (c * (k + 1) + m) - algebraMap R _ (a k) * inv I T ^ (c * k + m) := by
    rw [← term_eq (a k) (show c * k + m ≤ c * (k + 1) + m by gcongr; simp), ← sub_mul, ← map_sub]
  refine ⟨b, ?_, ?_⟩ <;> rintro (_ | k)
  · simp
  · rw [← term_mem_iff (T := T) (j := c * (k + 1) + m), e]
    simpa using sub_mem (ha k) (Ideal.pow_le_pow_right (Nat.le_succ _) (ha (k + 1)))
  · simp
  · convert ha k using 2
    induction k with
    | zero => simp [b]
    | succ k ih => rw [sum_range_succ, ih, e, add_sub_cancel]

theorem Over.of_approx [Regular I T] (h : ∀ k, ∃ y, Over c m y ∧ x - y ∈ ideal I T ^ k) : Over c m x :=
  over_iff.2 fun k => (h (k + 1)).elim fun _ h => (over_iff.1 h.1 k).imp fun _ ha => by simpa using add_mem h.2 ha

theorem Over.of_mem [Regular I T] (h : Over c m x) (hx : x ∈ ideal I T) : Over (c + m) 0 x := by
  rw [over_iff] at h ⊢
  rintro (_ | k)
  · exact ⟨0, by simpa using hx⟩
  obtain ⟨a, ha⟩ := h (k + 1)
  rw [← term_eq a (show _ ≤ (c + m) * (k + 1) + 0 by nlinarith)] at ha
  exact ⟨_, ha⟩

theorem IsOver.of_mul_eq_one [IsNoetherianRing R] [Regular I T] (h : IsOver x) (e : x * y = 1) : IsOver y := by
  obtain ⟨a, m, ha⟩ := approx_one y
  have h0 c : Over c m (algebraMap R _ a * inv I T ^ m) := (over_inv_pow m).smul a
  generalize algebraMap R _ a * inv I T ^ m = y₀ at ha h0
  have hz : 1 - x * y₀ ∈ ideal I T := by simpa [mul_sub, e] using Ideal.mul_mem_left _ x ha
  obtain ⟨c, m', hc⟩ : IsOver (1 - x * y₀) := .sub ⟨0, 0, over_one⟩ (h.mul (h0 0).isOver)
  refine ⟨c + m', m, .of_approx fun k => ⟨y₀ * ∑ i ∈ range k, (1 - x * y₀) ^ i,
    (h0 _).mul (Over.sum (m := 0) _ fun i _ => (hc.of_mem hz).pow i), ?_⟩⟩
  convert Ideal.mul_mem_left _ y (Ideal.pow_mem_pow hz k) using 1
  linear_combination y * geom_sum_mul (1 - x * y₀) k + (y₀ * ∑ i ∈ range k, (1 - x * y₀) ^ i) * e

theorem Over.anti {i j : ℕ} (h : Over c m (inv I T ^ j * x)) (e : i ≤ j) : Over c m (inv I T ^ i * x) := by
  have := h.smul (T ^ (j - i) * 1)
  rwa [← mul_assoc, term_eq 1 e, map_one, one_mul] at this

theorem Null.mul_left {x y : α → Bdry I T} (h : Null c x) (k : ∀ i, Over c m (y i)) : Null c fun i => y i * x i :=
  ⟨h.bdd.elim fun _ h => ⟨_, fun i => (k i).mul (h i)⟩, fun j => (h.null (m + j)).mono fun i h =>
    (over_inv_pow_mul_iff m).1 (by convert (k i).mul h using 1; ring)⟩

section
variable [IsNoetherianRing R]

theorem exists_tends [IsAdicComplete (Ideal.span {T}) R] {l : Filter α} [l.NeBot] {x : α → Bdry I T}
    (h : ∀ j : ℕ, ∃ s, ∀ᶠ i in l, Over c 0 (inv I T ^ j * (x i - s))) : ∃ y, Tends c x l y := by
  choose s hs using h
  have h j : Over c 0 (inv I T ^ j * (s (j + 1) - s j)) := by
    obtain ⟨i, a, b⟩ := ((hs j).and (hs (j + 1))).exists
    convert a.sub (b.anti j.le_succ) using 1; ring
  choose b hb using h
  have h k : ∃ B ∈ I ^ k, ∀ n, ∃ r ∈ I ^ k, ∑ j ∈ range n, T ^ j * b j k - B = T ^ n * r := by
    have := CA.isAdicComplete_of_finite (M := ↥(I ^ k)) (Ideal.span {T})
    obtain ⟨B, hB⟩ := Iwasawa.Adic.exists_sum (Ideal.span {T}) (fun j => T ^ j • (⟨b j k, (hb j).mem k⟩ : ↥(I ^ k)))
      fun j => Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self T) j) trivial
    refine ⟨B, B.2, fun n => ?_⟩
    have := hB n
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at this
    obtain ⟨r, -, hr⟩ := this
    exact ⟨r, r.2, by simpa using congrArg Subtype.val hr.symm⟩
  choose B hB r hr e using h
  obtain ⟨y, hy⟩ := exists_hasExp (T := T) c 0 hB
  have h n : HasExp c 0 (s n - s 0) fun k => ∑ j ∈ range n, T ^ j * b j k := by
    induction n with
    | zero => simpa using hy.sub hy
    | succ n ih => simpa [sum_range_succ, ← mul_assoc, pow_mul_inv_pow] using ih.add ((hb n).smul (T ^ n))
  have h n : Over c 0 (inv I T ^ n * (s n - s 0 - y)) := by
    refine ⟨(r · n), (hr · n), fun K => (Ideal.unit_mul_mem_iff_mem _ ((isUnit_T I T).pow n)).1 ?_⟩
    rw [mul_sub, ← mul_assoc, pow_mul_inv_pow, one_mul]
    simpa only [e, map_mul, map_pow, mul_sum, mul_assoc] using ((h n).sub hy).sub_mem K
  exact ⟨s 0 + y, fun j => (hs j).mono fun i hi => by convert hi.add (h j) using 1; ring⟩

omit [IsNoetherianRing R] in
theorem Tends.over {l : Filter α} [l.NeBot] {x : α → Bdry I T} (h : Tends c x l y) (k : ∀ᶠ i in l, Over c m (x i)) :
    Over c m y := by
  obtain ⟨i, a, b⟩ := (k.and (h 0)).exists
  simpa using a.sub (b.mono le_rfl m.zero_le)

theorem Null.exists_sum [IsAdicComplete (Ideal.span {T}) R] {x : α → Bdry I T} (h : Null c x) :
    ∃ y, (∃ m, Over c m y) ∧ Tends c (fun s : Finset α => ∑ i ∈ s, x i) atTop y := by
  classical
  refine (exists_tends (c := c) (l := atTop) (x := fun s : Finset α => ∑ i ∈ s, x i) fun j => ?_).imp fun y hy =>
    ⟨h.bdd.imp fun m h => hy.over (.of_forall fun s => .sum s fun i _ => h i), hy⟩
  have hs := eventually_cofinite.1 (h.null j)
  refine ⟨∑ i ∈ hs.toFinset, x i, (eventually_ge_atTop hs.toFinset).mono fun s e => ?_⟩
  rw [← sum_sdiff_eq_sub e, mul_sum]
  exact .sum _ fun i hi => by simpa using (Finset.mem_sdiff.1 hi).2

theorem eq_zero_of_forall_over [Regular I T] [IsAdicComplete (Ideal.span {T}) R]
    (h : ∀ j : ℕ, Over c 0 (inv I T ^ j * x)) : x = 0 := by
  refine Iwasawa.Adic.eq_zero (ideal I T) fun k => Ideal.pow_le_pow_right k.le_succ ?_
  choose a ha using fun j => over_iff.1 (h j) k
  have h1 j : a 0 - T ^ j * a j ∈ I ^ (k + 1) := by
    rw [← term_mem_iff (T := T) (j := c * k + 0), map_sub, map_mul, map_pow]
    convert sub_mem (Ideal.mul_mem_left _ (algebraMap R _ T ^ j) (ha j)) (ha 0) using 1
    linear_combination -x * pow_mul_inv_pow (I := I) (T := T) j
  have := CA.isAdicComplete_of_finite (M := R ⧸ I ^ (k + 1)) (Ideal.span {T})
  have h2 : a 0 ∈ I ^ (k + 1) := Ideal.Quotient.eq_zero_iff_mem.1 <| this.haus _ fun j => by
    rw [SModEq.zero, Ideal.Quotient.eq.2 (h1 j)]
    exact Submodule.smul_mem_smul (n := Ideal.Quotient.mk (I ^ (k + 1)) (a j))
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self T) j) Submodule.mem_top
  simpa using (Submodule.sub_mem_iff_left _ (term_mem_iff.2 h2)).1 (ha 0)

theorem Tends.unique [Regular I T] [IsAdicComplete (Ideal.span {T}) R] {l : Filter α} [l.NeBot] {z : α → Bdry I T}
    (h : Tends c z l x) (k : Tends c' z l y) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_forall_over (c := max c c') fun j => ?_)
  obtain ⟨i, a, b⟩ := ((h j).and (k j)).exists
  convert (b.mono (le_max_right c c') le_rfl).sub (a.mono (le_max_left c c') le_rfl) using 1; ring
end

structure Extends (F : Bdry I T →+* Bdry I' T') (f : R →+* R') : Prop where
  eq : ∀ a, F (algebraMap R _ a) = algebraMap R' _ (f a)
  le : I ≤ I'.comap f

namespace Extends
variable {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'} (h : Extends F f)
include h

theorem mem_pow {k : ℕ} (hx : x ∈ ideal I T ^ k) : F x ∈ ideal I' T' ^ k :=
  map_mem_pow (fun a ha => h.eq a ▸ Ideal.mem_map_of_mem _ (h.le ha)) hx
theorem mem (hx : x ∈ ideal I T) : F x ∈ ideal I' T' := by simpa using h.mem_pow (k := 1) (by simpa using hx)
theorem orderZero (hx : OrderZero x) : OrderZero (F x) := hx.elim fun u hu => ⟨u.map f, by simpa [h.eq] using h.mem hu⟩
theorem primitive (hx : Primitive (F x)) : Primitive x := fun ⟨n, hn⟩ => hx ⟨n, by simpa using h.mem hn⟩

variable [IsNoetherianRing R'] [Regular I' T']

theorem exists_over : ∃ n : ℕ, ∀ c m (x : Bdry I T), Over c m x → Over (n * (c + 1)) (n * m) (F x) := by
  obtain ⟨n, hn⟩ := ((isOver_algebraMap (f T)).of_mul_eq_one (y := F (inv I T))
    (by rw [← h.eq, ← map_mul]; simp)).eventually.exists
  obtain ⟨w, hw, e⟩ := hn.exists_eq
  refine ⟨n, fun c m x ⟨b, hb⟩ => .of_approx fun K => ⟨_, ?_, map_sub F _ _ ▸ h.mem_pow (hb.sub_mem K)⟩⟩
  rw [map_sum]
  refine .sum _ fun k _ => ?_
  rw [map_mul, map_pow, e, h.eq, mul_pow, ← pow_mul, ← mul_assoc]
  exact Over.mul (m := n * m) (m' := 0) (over_term (k := k) (Ideal.le_comap_pow f k (Ideal.pow_right_mono h.le k (hb.mem k)))
    (by nlinarith [Nat.zero_le (n * k)])) ((hw.mono (Nat.le_mul_of_pos_right _ c.succ_pos) le_rfl).pow _)

theorem small (hT : f T ∈ (Ideal.span {T'} ⊔ I').radical) (c : ℕ) :
    ∃ c' e : ℕ, ∀ j (x : Bdry I T), Over c 0 (inv I T ^ (e * j) * x) → Over c' 0 (inv I' T' ^ j * F x) := by
  obtain ⟨n, hn⟩ := h.exists_over
  obtain ⟨e, he⟩ := hT
  obtain ⟨a, b, hb, he⟩ := Ideal.mem_span_singleton_sup.1 he
  have h1 : Over (n * (c + 1) + 1) 0 (inv I' T' * F (algebraMap R _ T ^ e)) := by
    rw [map_pow, h.eq, ← map_pow, ← he, mul_comm (inv _ _), map_add, map_mul, add_mul, mul_assoc, T_mul_inv, mul_one]
    exact (over_algebraMap a).add (by simpa using over_term (I := I') (T := T') (k := 1) (j := 1) (by simpa using hb) (by simp))
  refine ⟨n * (c + 1) + 1, e, fun j x hx => ?_⟩
  have := (h1.pow j).mul ((hn _ _ _ hx).mono (Nat.le_succ _) le_rfl)
  rwa [mul_pow, mul_assoc, ← map_pow, ← map_mul, ← pow_mul, ← mul_assoc, pow_mul_inv_pow, one_mul] at this

end Extends
end ArtinSoluble.L.Bdry
