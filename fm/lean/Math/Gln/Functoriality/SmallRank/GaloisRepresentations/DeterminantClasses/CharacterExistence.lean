import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
section

open scoped Classical

noncomputable section
namespace DworkFamily.Q.LabelSumCharacterExistence
open DworkFamily.CyclotomicEmbeddingExponent
variable {N n u : ℕ}

theorem isUnit_of_memPowersMod₂ (hp : Par N n u) {x : ZMod N} (hx : MemPowersMod N n u x) : IsUnit x := by
  obtain ⟨y, -, h⟩ := memPowersMod_exists_mul_eq_one hp hx
  exact isUnit_iff_exists_inv.2 ⟨y, h⟩

theorem unit_ne (hp : Par N n u) {x : ZMod N} (hx : IsUnit x) : x ≠ 0 := by
  have : Fact (1 < N) := ⟨by have := hp.three; omega⟩
  exact hx.ne_zero

theorem ne_zero_of_memPowersMod₃ (hp : Par N n u) {x : ZMod N} (hx : MemPowersMod N n u x) : x ≠ 0 := unit_ne hp (isUnit_of_memPowersMod₂ hp hx)

variable [NeZero N]

theorem val_neg_add {y : ZMod N} (hy : y ≠ 0) : y.val + (-y).val = N := by
  have : NeZero y := ⟨hy⟩
  have h := ZMod.val_lt y
  rw [ZMod.val_neg_of_ne_zero]
  omega

theorem sum_val (t : ZMod N) (ht : IsUnit t) : 2 * ∑ y : ZMod N, ((t * y).val : ℤ) = N * (N - 1) := by
  obtain ⟨v, rfl⟩ := ht
  have e : ∑ y : ZMod N, (((v : ZMod N) * y).val : ℤ) = ∑ y : ZMod N, (y.val : ℤ) :=
    Equiv.sum_comp (Units.mulLeft v) fun y : ZMod N => (y.val : ℤ)
  have e' : ∑ y : ZMod N, ((-y).val : ℤ) = ∑ y : ZMod N, (y.val : ℤ) :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) fun y : ZMod N => (y.val : ℤ)
  have s : ∑ y : ZMod N, ((y.val : ℤ) + ((-y).val : ℤ)) = ∑ y : ZMod N, (if y = 0 then 0 else (N : ℤ)) :=
    Finset.sum_congr rfl fun y _ => by
      split_ifs with h
      · simp [h]
      · exact_mod_cast val_neg_add h
  rw [Finset.sum_add_distrib, e', Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.filter_not, Finset.filter_eq' Finset.univ (0 : ZMod N), if_pos (Finset.mem_univ _),
    Finset.card_sdiff_of_subset (by simp), Finset.card_univ, ZMod.card, Finset.card_singleton] at s
  have : 1 ≤ N := (NeZero.pos N)
  rw [e, two_mul, s, nsmul_eq_mul, Nat.cast_sub this]
  push_cast
  ring

theorem val_add_split (a b : ZMod N) :
    ((a + b).val : ℤ) = a.val + b.val - N * (if N ≤ a.val + b.val then 1 else 0) := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  rw [ZMod.val_add]
  split_ifs with h
  · have : (a.val + b.val) % N = a.val + b.val - N := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sum_fin (F : ZMod N → ℤ) : ∑ k : Fin N, F (k.val : ZMod N) = ∑ y : ZMod N, F y := by
  have bij : Function.Bijective (fun k : Fin N => (k.val : ZMod N)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, by simp [ZMod.card]⟩
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  exact Function.Bijective.sum_comp bij F

theorem sum_comp_label_add (hp : Par N n u) (F : ZMod N → ℤ) (b : ZMod N) :
    ∑ y : ZMod N, F (lab N n u y + b) = ∑ y : ZMod N, F (y + b) + (n : ℤ) * F b
      - ∑ a ∈ PowerSubgroupFinset N n u, F (a + b) := by
  have z : (0 : ZMod N) ∉ PowerSubgroupFinset N n u := fun h => ne_zero_of_memPowersMod₃ hp (mem_powerSubgroupFinset.1 h) rfl
  have e : ∑ y : ZMod N, (F (lab N n u y + b) - F (y + b)) =
      ∑ y ∈ insert 0 (PowerSubgroupFinset N n u), (F (lab N n u y + b) - F (y + b)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
    have : lab N n u y = y := if_neg fun c => hy (by
      rcases c with c | c
      · simp [c]
      · exact Finset.mem_insert_of_mem (mem_powerSubgroupFinset.2 c))
    rw [this, sub_self]
  rw [Finset.sum_sub_distrib, Finset.sum_insert z] at e
  have l0 : lab N n u 0 = 0 := if_pos (.inl rfl)
  have l1 : ∀ a ∈ PowerSubgroupFinset N n u, lab N n u a = 0 := fun a h => if_pos (.inr (mem_powerSubgroupFinset.1 h))
  have c : ∑ a ∈ PowerSubgroupFinset N n u, F (lab N n u a + b) = n * F b := by
    rw [Finset.sum_congr rfl (fun a h => by rw [l1 a h, zero_add] : ∀ a ∈ PowerSubgroupFinset N n u, F (lab N n u a + b) = F b),
      Finset.sum_const, card_powerSubgroupFinset hp, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, c, l0] at e
  simp only [zero_add] at e
  linarith

theorem natCast_dvd_auxInteger (hp : Par N n u) (t : ZMod N) : (N : ℤ) ∣ XX N n u t := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have s : ∑ a ∈ PowerSubgroupFinset N n u, a = 0 := by
    have g : (1 - (u : ZMod N)) * ∑ a ∈ PowerSubgroupFinset N n u, a = 0 := by
      rw [PowerSubgroupFinset, Finset.sum_image fun a ha b hb e => pow_injOn_Iio_orderOf (x := (u : ZMod N))
        (by simpa [hp.ord] using ha) (by simpa [hp.ord] using hb) e, mul_neg_geom_sum, upow hp, sub_self]
    have hu := hp.unit 1 one_pos hp.np.one_lt
    rw [pow_one] at hu
    exact hu.mul_right_eq_zero.1 g
  have : ∀ a : ZMod N, (((t * a).val : ℤ) : ZMod N) = t * a := fun a => by simp
  simp only [XX, Int.cast_sum, this]
  rw [← Finset.mul_sum, s, mul_zero]

theorem minimalWeight_mul_of_memPowersMod (hp : Par N n u) (t : ZMod N) {a : ZMod N} (ha : MemPowersMod N n u a) : mm N n u (t * a) = mm N n u t := by
  obtain ⟨v, rfl⟩ := isUnit_of_memPowersMod₂ hp ha
  have : XX N n u (t * v) = XX N n u t := by
    refine Finset.sum_equiv (Units.mulLeft v) (fun y => ?_) fun y _ => by simp [mul_assoc]
    show y ∈ PowerSubgroupFinset N n u ↔ (v : ZMod N) * y ∈ PowerSubgroupFinset N n u
    simp only [mem_powerSubgroupFinset]
    refine ⟨memPowersMod_mul₆ hp ha, fun h => ?_⟩
    obtain ⟨b, hb, e⟩ := memPowersMod_exists_mul_eq_one hp ha
    have := memPowersMod_mul₆ hp hb h
    rwa [← mul_assoc, mul_comm b _, e, one_mul] at this
  simp only [mm, this]

theorem minimalWeight_add_neg (hp : Par N n u) {t : ZMod N} (ht : IsUnit t) :
    mm N n u t + mm N n u (-t) = (N : ℤ) - n - 1 := by
  have s : XX N n u t + XX N n u (-t) = n * N := by
    have per : ∀ a ∈ PowerSubgroupFinset N n u, ((t * a).val : ℤ) + ((-t * a).val : ℤ) = N := fun a h => by
      have := val_neg_add (unit_ne hp (ht.mul (isUnit_of_memPowersMod₂ hp (mem_powerSubgroupFinset.1 h))))
      rw [← neg_mul] at this
      exact_mod_cast this
    rw [XX, XX, ← Finset.sum_add_distrib, Finset.sum_congr rfl per, Finset.sum_const, card_powerSubgroupFinset hp]
    simp
  obtain ⟨q, hq⟩ := natCast_dvd_auxInteger hp t
  obtain ⟨q', hq'⟩ := natCast_dvd_auxInteger hp (-t)
  have n0 : (N : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have e : q + q' = n := by
    apply mul_left_cancel₀ n0
    rw [mul_add, ← hq, ← hq', s]; ring
  obtain ⟨r, hr⟩ := hp.odd
  have h2 : ((N : ℤ) - 1) / 2 = r := by rw [hr]; push_cast; omega
  simp only [mm, hq, hq', Int.mul_ediv_cancel_left _ n0, h2]
  rw [hr] at *
  push_cast at *
  omega

theorem sum_val_mul_shiftedExponent (hp : Par N n u) (t b : ZMod N) (ht : IsUnit t) :
    ∑ k, ((t * aa N n u b k).val : ℤ) = (N : ℤ) * (((N : ℤ) - 1) / 2 + cc N n u t b) - XX N n u t := by
  have e1 := sum_fin (N := N) fun y => ((t * (lab N n u y + b)).val : ℤ)
  have e2 := sum_comp_label_add hp (fun y => ((t * y).val : ℤ)) b
  have e3 : ∑ y : ZMod N, ((t * (y + b)).val : ℤ) = ∑ y : ZMod N, ((t * y).val : ℤ) :=
    Equiv.sum_comp (Equiv.addRight b) fun y : ZMod N => ((t * y).val : ℤ)
  have e4 := sum_val t ht
  have e5 : ∑ a ∈ PowerSubgroupFinset N n u, ((t * (a + b)).val : ℤ) =
      XX N n u t + n * ((t * b).val : ℤ) - N * cc N n u t b := by
    have : ∀ a ∈ PowerSubgroupFinset N n u, ((t * (a + b)).val : ℤ) = ((t * a).val : ℤ) + ((t * b).val : ℤ) -
        N * (if N ≤ (t * a).val + (t * b).val then 1 else 0) := fun a _ => by
      rw [mul_add, val_add_split]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      card_powerSubgroupFinset hp, ← Finset.mul_sum, cc, Finset.card_filter]
    simp [XX]
  obtain ⟨r, hr⟩ := hp.odd
  have h2 : ((N : ℤ) - 1) / 2 = r := by rw [hr]; push_cast; omega
  have h3 : (N : ℤ) - 1 = 2 * r := by rw [hr]; push_cast; ring
  rw [h3] at e4
  have e4' : ∑ y : ZMod N, ((t * y).val : ℤ) = N * r := by
    have := e4
    linarith
  simp only [aa]
  rw [e1, e2, e3, e5, e4', h2]
  ring

theorem wt_eq (hp : Par N n u) (t b : ZMod N) (ht : IsUnit t) :
    Z.wt N N (aa N n u b) t = mm N n u t + cc N n u t b - 1 := by
  have n0 : (N : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  obtain ⟨q, hq⟩ := natCast_dvd_auxInteger hp t
  rw [Z.wt, sum_val_mul_shiftedExponent hp t b ht, mm, hq,
    show (N : ℤ) * (((N : ℤ) - 1) / 2 + cc N n u t b) - N * q = N * (((N : ℤ) - 1) / 2 + cc N n u t b - q) by ring,
    Int.mul_ediv_cancel_left _ n0, Int.mul_ediv_cancel_left _ n0]
  ring

theorem shiftedExponent_ne_zero (hp : Par N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (k : Fin N) : aa N n u b k ≠ 0 := fun e => by
  have b0 : b ≠ 0 := fun c => ne_zero_of_memPowersMod₃ hp hb (by simp [c])
  simp only [aa, lab] at e
  split_ifs at e with h
  · exact b0 (by simpa using e)
  · exact h (.inr (by rwa [eq_neg_of_add_eq_zero_left e]))

theorem sum_shiftedExponent_eq_zero (hp : Par N n u) (b : ZMod N) : ∑ k, aa N n u b k = 0 := by
  have := congrArg (Int.cast : ℤ → ZMod N) (sum_val_mul_shiftedExponent hp 1 b isUnit_one)
  obtain ⟨q, hq⟩ := natCast_dvd_auxInteger hp 1
  simpa [hq] using this

theorem cc_rank (hp : Par N n u) (x b w : ZMod N) (hx : IsUnit x) (hb : MemPowersMod N n u (-b)) (hw : MemPowersMod N n u w) :
    cc N n u (x * w) b = ((PowerSubgroupFinset N n u).filter fun a => (x * (w * -b)).val ≤ (x * a).val).card := by
  have w0 := isUnit_of_memPowersMod₂ hp hw
  have b0 : IsUnit b := IsUnit.neg_iff b |>.1 (isUnit_of_memPowersMod₂ hp hb)
  have y0 : x * w * b ≠ 0 := unit_ne hp ((hx.mul w0).mul b0)
  have ev := val_neg_add y0
  have ey : x * (w * -b) = -(x * w * b) := by ring
  obtain ⟨w', hw', e⟩ := memPowersMod_exists_mul_eq_one hp hw
  refine Finset.card_bij (fun a _ => w * a) (fun a ha => ?_) (fun a _ a' _ h => w0.mul_left_cancel h)
    fun a ha => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    refine Finset.mem_filter.2 ⟨mem_powerSubgroupFinset.2 (memPowersMod_mul₆ hp hw (mem_powerSubgroupFinset.1 h1)), ?_⟩
    rw [ey, ← mul_assoc]
    omega
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    have e' : w * (w' * a) = a := by rw [← mul_assoc, e, one_mul]
    refine ⟨w' * a, Finset.mem_filter.2 ⟨mem_powerSubgroupFinset.2 (memPowersMod_mul₆ hp hw' (mem_powerSubgroupFinset.1 h1)), ?_⟩, e'⟩
    rw [mul_assoc x w, e']
    rw [ey] at h2
    omega

theorem weights_orbit_consecutive (hp : Par N n u) {x b : ZMod N} (hx : IsUnit x) (hb : MemPowersMod N n u (-b)) :
    (Finset.univ : Finset (Fin n)).val.map (fun i => Z.wt N N (aa N n u b) (x * (u : ZMod N) ^ i.val)) =
      (Finset.univ : Finset (Fin n)).val.map fun i => mm N n u x + (i.val : ℤ) := by
  set g : ZMod N → ℕ := fun a => (x * a).val with hg
  set rk : ZMod N → ℕ := fun c => ((PowerSubgroupFinset N n u).filter fun a => g c ≤ g a).card with hrk
  have b0 := isUnit_of_memPowersMod₂ hp hb
  have ginj : Set.InjOn g (PowerSubgroupFinset N n u) := fun a _ a' _ e => hx.mul_left_cancel (ZMod.val_injective N e)
  have injf : Function.Injective fun i : Fin n => (u : ZMod N) ^ i.val * -b := fun i j e => by
    have := b0.mul_right_cancel e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := (u : ZMod N)) (by simp [hp.ord]) (by simp [hp.ord]) this)
  have im : (Finset.univ : Finset (Fin n)).image (fun i => (u : ZMod N) ^ i.val * -b) = PowerSubgroupFinset N n u := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact mem_powerSubgroupFinset.2 (memPowersMod_mul₆ hp (memPowersMod_pow₃ hp _) hb)
    · rw [Finset.card_image_of_injective _ injf, card_powerSubgroupFinset hp]; simp
  have r1 : (Finset.univ : Finset (Fin n)).val.map (fun i => rk ((u : ZMod N) ^ i.val * -b)) =
      (Multiset.range n).map (· + 1) := by
    have := map_card_filter_le_eq_range_succ g _ ginj
    rw [card_powerSubgroupFinset hp, ← im, Finset.image_val_of_injOn injf.injOn, Multiset.map_map, im] at this
    exact this
  have e : ∀ i : Fin n, Z.wt N N (aa N n u b) (x * (u : ZMod N) ^ i.val) =
      (fun r : ℕ => mm N n u x + (r : ℤ) - 1) (rk ((u : ZMod N) ^ i.val * -b)) := fun i => by
    have hw := memPowersMod_pow₃ hp (u := u) i.val
    rw [wt_eq hp _ _ (hx.mul (isUnit_of_memPowersMod₂ hp hw)), minimalWeight_mul_of_memPowersMod hp x hw, cc_rank hp x b _ hx hb hw]
  have A : (Finset.univ : Finset (Fin n)).val.map (fun i => Z.wt N N (aa N n u b) (x * (u : ZMod N) ^ i.val)) =
      ((Finset.univ : Finset (Fin n)).val.map fun i => rk ((u : ZMod N) ^ i.val * -b)).map
        fun r : ℕ => mm N n u x + (r : ℤ) - 1 := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => e i
  have C : (Finset.univ : Finset (Fin n)).val.map (fun i => mm N n u x + (i.val : ℤ)) =
      ((Finset.univ : Finset (Fin n)).val.map Fin.val).map fun r : ℕ => mm N n u x + (r : ℤ) := by
    rw [Multiset.map_map]
    rfl
  rw [A, C, r1, val_fin, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp]
  push_cast
  ring


theorem wu [NeZero n] (hp : Par N n u) (i : Fin n) : (u : ZMod N) ^ i.val * (u : ZMod N) ^ (-i).val = 1 := by
  rw [← pow_add, ← pow_mod_orderOf, hp.ord, ← Fin.val_add, add_neg_cancel]
  simp

theorem wt_ms2 [NeZero n] (hp : Par N n u) {x b : ZMod N} (hx : IsUnit x) (hb : MemPowersMod N n u (-b)) :
    (Finset.univ : Finset (Fin n)).val.map (fun i => Z.wt N N (aa N n u b) (x * (u : ZMod N) ^ (-i).val)) =
      (Finset.univ : Finset (Fin n)).val.map fun i => mm N n u x + (i.val : ℤ) := by
  have A : (Finset.univ : Finset (Fin n)).val.map (fun i => Z.wt N N (aa N n u b) (x * (u : ZMod N) ^ (-i).val)) =
      ((Finset.univ : Finset (Fin n)).val.map (Equiv.neg (Fin n))).map
        fun i => Z.wt N N (aa N n u b) (x * (u : ZMod N) ^ i.val) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp
  rw [← weights_orbit_consecutive hp hx hb, A, Multiset.map_univ_val_equiv]

theorem sum_wt [NeZero n] (hp : Par N n u) {x b : ZMod N} (hx : IsUnit x) (hb : MemPowersMod N n u (-b)) :
    ∑ i : Fin n, Z.wt N N (aa N n u b) (x * (u : ZMod N) ^ (-i).val) =
      n * mm N n u x + ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have := congrArg Multiset.sum (wt_ms2 hp hx hb)
  change ∑ i : Fin n, _ = ∑ i : Fin n, _ at this
  rw [this, Finset.sum_add_distrib, sum_fin_val]
  simp

end DworkFamily.Q.LabelSumCharacterExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DworkFamily.Q.LabelSumCharacterExistence
open PolarisedDeformation DworkFamily.CyclotomicEmbeddingExponent
variable {N n u : ℕ}

lemma ex_prim (hN : 0 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  have : NeZero N := ⟨hN.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

lemma exists_exponent_actsOnRootsOfUnityByPow (hN : 0 < N) (g : G) : ∃ a : ZMod N, DworkFamily.ActsOnRootsOfUnityByPow N g a := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 : (g ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨(i : ZMod N), fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

theorem ex_t {K : Type} [Field K] (hN : 0 < N) (f f₀ : Qb →+* K) :
    ∃ t : ZMod N, IsUnit t ∧ ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t.val := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 := hζ.map_of_injective f.injective
  have h0 := hζ.map_of_injective f₀.injective
  obtain ⟨i, hi, e⟩ := h1.eq_pow_of_pow_eq_one h0.pow_eq_one
  refine ⟨(i : ZMod N), ?_, fun z hz => ?_⟩
  · refine (ZMod.isUnit_iff_coprime i N).2 ((h1.pow_iff_coprime hN i).1 ?_)
    rw [e]
    exact h0
  · obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

theorem uniq_t {K : Type} [Field K] (hN : 0 < N) (f f₀ : Qb →+* K) {t t' : ZMod N}
    (h : ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t.val) (h' : ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t'.val) : t = t' := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 := hζ.map_of_injective f.injective
  have e := (h ζ hζ.pow_eq_one).symm.trans (h' ζ hζ.pow_eq_one)
  exact ZMod.val_injective N (h1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e)

theorem embeddingExponent_spec (hN : 0 < N) (φ₀ f : Qb →+* ℂ) {z : Qb} (hz : z ^ N = 1) :
    φ₀ z = f z ^ (tC N φ₀ f).val := by
  obtain ⟨t, -, ht⟩ := ex_t hN f φ₀
  have h : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → φ₀ z = f z ^ t.val := ⟨t, ht⟩
  rw [tC, dif_pos h]
  exact h.choose_spec z hz

theorem isUnit_tC (hN : 0 < N) (φ₀ f : Qb →+* ℂ) : IsUnit (tC N φ₀ f) := by
  obtain ⟨t, t0, ht⟩ := ex_t hN f φ₀
  rw [uniq_t hN f φ₀ (fun z hz => embeddingExponent_spec hN φ₀ f hz) ht]
  exact t0

theorem embeddingExponent_eq_of_forall_pow (hN : 0 < N) (φ₀ f : Qb →+* ℂ) {t : ZMod N}
    (h : ∀ z : Qb, z ^ N = 1 → φ₀ z = f z ^ t.val) : tC N φ₀ f = t :=
  uniq_t hN f φ₀ (fun _ hz => embeddingExponent_spec hN φ₀ f hz) h

theorem tOf_eq {l : ℕ} [Fact l.Prime] (hN : 0 < N) (φ₀ : Qb →+* ℂ) (ι : Ql l ≃+* ℂ) (j : Qb →+* Ql l) :
    Z.tOf N j (jOf ι φ₀) = tC N φ₀ (ι.toRingHom.comp j) := by
  have e : ∀ z : Qb, z ^ N = 1 → jOf ι φ₀ z = j z ^ (tC N φ₀ (ι.toRingHom.comp j)).val := fun z hz => by
    apply ι.injective
    have := embeddingExponent_spec hN φ₀ (ι.toRingHom.comp j) hz
    simpa [jOf] using this
  have h : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → jOf ι φ₀ z = j z ^ t.val := ⟨_, e⟩
  rw [Z.tOf, dif_pos h]
  exact uniq_t hN j _ h.choose_spec e

theorem mul_embeddingExponent_comp (hN : 0 < N) (φ₀ f : Qb →+* ℂ) {g : G} {a : ZMod N} (hg : ActsOnRootsOfUnityByPow N g a) :
    a * tC N φ₀ (f.comp (g : Qb →+* Qb)) = tC N φ₀ f := by
  refine (embeddingExponent_eq_of_forall_pow hN φ₀ f fun z hz => ?_).symm
  have e := embeddingExponent_spec hN φ₀ (f.comp (g : Qb →+* Qb)) hz
  have e' : f (g z) = f z ^ a.val := by rw [hg z hz, map_pow]
  have h1 : (f z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  rw [e]
  show f (g z) ^ _ = _
  rw [e', ← pow_mul, ZMod.val_mul]
  exact pow_eq_pow_mod _ h1


theorem actsOnRootsOfUnityByPow_unique_of_pos (hN : 0 < N) {g : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N g a) (h' : ActsOnRootsOfUnityByPow N g b) : a = b := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  exact ZMod.val_injective N
    (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((h ζ hζ.pow_eq_one).symm.trans (h' ζ hζ.pow_eq_one)))

lemma memPowersMod_of_mem_gal_of_actsByPow (hp : Par N n u) {t : G} (ht : t ∈ Gal (K0 N n u)) {b : ZMod N} (hb : DworkFamily.ActsOnRootsOfUnityByPow N t b) : MemPowersMod N n u b := by
  obtain ⟨a, ha, h⟩ := DworkFamily.G.k0a N n u hp t ht
  rwa [actsOnRootsOfUnityByPow_unique_of_pos (by have := hp.three; omega) hb h]

theorem exists_memPowersMod_actsByPow_neg {L : Fld} (fL : Fd L) (hp : Par N n u) (hK : K0 N n u ≤ L) (s : G) (hs : s ∈ Gal (kp L))
    (hs' : s ∉ Gal L) : ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a) := by
  have hN : 0 < N := by have := hp.three; omega
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨c, hc⟩ := hu.conj_ex
  have sc : s * c ∈ Gal L := fL.1.two s hs c (hu.conj_mem hc) hs' (fL.1.cx c hc)
  obtain ⟨b, hb⟩ := exists_exponent_actsOnRootsOfUnityByPow hN (s * c)
  refine ⟨b, memPowersMod_of_mem_gal_of_actsByPow hp (Gal_anti hK sc) hb, fun z hz => ?_⟩
  have e1 : s z⁻¹ = z ^ b.val := by
    rw [← hb z hz, AlgEquiv.mul_apply, SolubleExtensionTower.conj_root hc hN hz]
  have z0 : z ≠ 0 := fun e => by
    rw [e, zero_pow hN.ne'] at hz
    exact zero_ne_one hz
  have e2 : z ^ (b.val + (-b).val) = 1 := by
    have : N ∣ b.val + (-b).val := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; simp)
    obtain ⟨m, hm⟩ := this
    rw [hm, pow_mul, hz, one_pow]
  rw [map_inv₀] at e1
  rw [pow_add] at e2
  rw [← e1] at e2
  have sz : s z ≠ 0 := (_root_.map_ne_zero _).2 z0
  field_simp at e2
  exact e2.symm


theorem omNegS : ConjActsByNegSquarefree := fun _ _ _ _ fL hp _ hK s hs hs' => exists_memPowersMod_actsByPow_neg fL hp hK s hs hs'

section compat

theorem mono_X {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) (hp : Par N n u)
    (hN : 0 < N) [NeZero n] {f : G} (hf : f ∈ Gal (K0 N n u)) {s : ℕ} (hsn : s < n)
    (ho : ActsOnRootsOfUnityByPow N f ((u : ZMod N) ^ s)) (i k : Fin n) (hik : k ≠ i + ⟨s, hsn⟩) : (gn (F.V0 f 1)).val i k = 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨e, eu, he⟩ := F.v0z
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have z1 := hζ.pow_eq_one
  have fz : (f ζ) ^ N = 1 := by rw [← map_pow, z1, map_one]
  have h1 := F.v0mul f 1 1 ζ hf (one_mem _) (one_pow _) z1
  have h2 := F.v0mul 1 f (f ζ) 1 (one_mem _) hf fz (one_pow _)
  rw [mul_one, one_mul] at h1
  rw [one_mul, map_one, mul_one] at h2
  have h3 := congrArg (fun x => (gn x).val) (h1.symm.trans h2)
  simp only [map_mul, Units.val_mul, he ζ z1, he (f ζ) fz] at h3
  by_contra hne
  have h4 := congrFun (congrFun h3 i) k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h4
  have h5 := mul_right_cancel₀ hne h4
  have hω := hζ.map_of_injective (f := j) j.injective
  have pw : ∀ a b : ZMod N, j ζ ^ (a.val * b.val) = j ζ ^ (a * b).val := fun a b => by
    rw [ZMod.val_mul]; exact pow_eq_pow_mod _ hω.pow_eq_one
  rw [ho ζ z1, map_pow, ← pow_mul, pw] at h5
  have h6 := ZMod.val_injective N (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h5)
  have un : IsUnit e := eu
  have h7 : (u : ZMod N) ^ (i.val + s) = (u : ZMod N) ^ k.val := by
    apply un.mul_left_cancel
    rw [h6, pow_add]; ring
  rw [← pow_mod_orderOf, hp.ord] at h7
  have h8 : (i.val + s) % n = k.val := pow_injOn_Iio_orderOf (x := (u : ZMod N))
    (Set.mem_Iio.2 (by rw [hp.ord]; exact Nat.mod_lt _ hp.np.pos)) (Set.mem_Iio.2 (by rw [hp.ord]; exact k.2)) h7
  exact hik (Fin.ext (by rw [Fin.val_add, ← h8]))

section
variable {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] {φ₀ : Qb →+* ℂ} {ι : Ql l ≃+* ℂ} {ι' : Ql l' ≃+* ℂ}
  {Ja : Jac l (jOf ι φ₀)} {Jb : Jac l' (jOf ι' φ₀)}

theorem det_frob_compatible (Fa : Fam N n u l (jOf ι φ₀) Ja) (Fb : Fam N n u l' (jOf ι' φ₀) Jb) (hp : Par N n u)
    (hN : 0 < N) {L : Fld} (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hl' : (l' : Zb) ∉ P) (hNP : (N : Zb) ∉ P) {φ : G} (hφ : IsFrob L P φ) :
    ι ((dl (Fa.R 1 0) φ⁻¹ : Ol l) : Ql l) = ι' ((dl (Fb.R 1 0) φ⁻¹ : Ol l') : Ql l') := by
  have : P.IsPrime := hP.isPrime
  have : NeZero n := ⟨hp.np.ne_zero⟩
  have : Fact (1 < N) := ⟨by have := hp.three; omega⟩
  have N0 := hN
  have hq : ActsOnRootsOfUnityByPow N φ (GaloisComparison.qq L P : ZMod N) := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast rfl fun z hz => FrobeniusMonomialShape.frob_root hNP hφ hz
  have qA := memPowersMod_of_mem_gal_of_actsByPow hp (Gal_anti hK hφ.1) hq
  have fK : φ⁻¹ ∈ Gal (K0 N n u) := inv_mem (Gal_anti hK hφ.1)
  obtain ⟨a, ha⟩ := exists_exponent_actsOnRootsOfUnityByPow hN φ⁻¹
  obtain ⟨s, hs, rfl⟩ := memPowersMod_of_mem_gal_of_actsByPow hp fK ha
  rw [coe_detChar_eq_det, coe_detChar_eq_det]
  rcases Nat.eq_zero_or_pos s with rfl | s0
  · have h1 : ActsOnRootsOfUnityByPow N φ 1 := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast (b := 1) (by simp) fun z hz => by
      have := ha z hz
      rw [pow_zero, ZMod.val_one N] at this
      have e := congrArg φ this
      simpa using e.symm
    have q1 : (GaloisComparison.qq L P : ZMod N) = 1 := actsOnRootsOfUnityByPow_unique_of_pos hN hq h1
    refine det_eq_of_tr ι ι' _ _ fun k hk => ?_
    have m : GaloisComparison.qq L P ^ k ≡ 1 [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [q1, one_pow]
    rw [frob_tr Fa fd hK N0 hP hl hNP hφ hk m, frob_tr Fb fd hK N0 hP hl' hNP hφ hk m]
  · have m : GaloisComparison.qq L P ^ n ≡ 1 [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      obtain ⟨i, -, e⟩ := qA
      rw [e, ← pow_mul, mul_comm, pow_mul, upow hp, one_pow]
    have sn : (⟨s, hs⟩ : Fin n) ≠ 0 := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have tr : ∀ {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J),
        ((gen (F.R 1 0) φ⁻¹).val ^ n).trace = (n : Ql l) * (gen (F.R 1 0) φ⁻¹).val.det := fun F => by
      have e : gen (F.R 1 0) φ⁻¹ = gn (F.V0 φ⁻¹ 1) := by rw [F.v0R _ fK]; rfl
      rw [e]
      exact mono_tr hp.np hp.n2 _ ⟨s, hs⟩ sn fun i k h => mono_X F hp hN fK hs ha i k h
    have e1 := frob_tr Fa fd hK N0 hP hl hNP hφ hp.np.pos m
    have e2 := frob_tr Fb fd hK N0 hP hl' hNP hφ hp.np.pos m
    rw [tr, map_mul, map_natCast] at e1 e2
    have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hp.np.ne_zero
    exact mul_left_cancel₀ n0 (e1.trans e2.symm)
end
end compat

variable {l : ℕ} [Fact l.Prime]

theorem ind_data {σ : ZMod N} (hp : Par N n u) (hN : 0 < N) (hlN : ¬ l ∣ N) {j₀ : Qb →+* Ql l} {J : Jac l j₀}
    (F : Fam N n u l j₀ J)
    (H : ∀ a : Fin N → ZMod N, (∀ i, a i ≠ 0) → ∑ i, a i = 0 → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.dR 1 l (cyc N) P (c1 (J.th N N a)) fun τ => {Z.wt N N a (σ * Z.tOf N τ j₀)}) :
    ∃ (b : ZMod N) (s : Fin n → G) (χ : Fin n → G → (Ol l)ˣ), MemPowersMod N n u (-b) ∧
      (∀ i, ActsOnRootsOfUnityByPow N (s i) ((u : ZMod N) ^ i.val)) ∧ Iso (Gal (cyc N)) (TensorProductLifting.dg χ) (F.R 1 0) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ i, IsCrystallineCharOfWeight (cyc N) P (χ i) fun j =>
        Z.wt N N (aa N n u b) (σ * Z.tOf N (j.comp (s i : Qb →+* Qb)) j₀) := by
  have : NeZero N := ⟨hN.ne'⟩
  have fdc : FiniteDimensional ℚ (cyc N) := fd_cyc hN
  have fdK : FiniteDimensional ℚ (K0 N n u) := hf.fd_le K0_le
  obtain ⟨θ, b, e, hb, -, rθ, hθ, hind⟩ := F.fer (K0 N n u) 1 fdK le_rfl (one_mem _) one_ne_zero
  obtain ⟨s, hs⟩ := M.MonodromyTraceIdentity.sig_exists hp
  obtain ⟨W, iW, X, hX⟩ := hind s fun i => ⟨(hs i).1, (hs i).2.1⟩
  have sup : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 K0_le
  rw [sup] at iW hθ
  set a := aa N n u b with ha
  have a0 := shiftedExponent_ne_zero hp hb
  have as := sum_shiftedExponent_eq_zero (N := N) hp b
  have th : ∀ g ∈ Gal (cyc N), θ g = J.th N N a g := fun g hg => by
    have h2 := hθ 1 (one_pow _) g hg
    refine Units.ext (Subtype.ext ?_)
    simp only [map_one, div_one, one_pow, mul_one] at h2
    exact h2
  let χ : Fin n → G → (Ol l)ˣ := fun i g => J.th N N a ((s i)⁻¹ * g * s i)
  have dgW : ∀ g ∈ Gal (cyc N), W g = TensorProductLifting.dg χ g := fun g hg => by
    ext i j
    have hK : g ∈ Gal (K0 N n u) := Gal_anti K0_le hg
    rw [iW g hK i j, TensorProductLifting.diagonalCharacters_val₂]
    by_cases c : i = j
    · subst c
      have m : (s i)⁻¹ * g * s i ∈ Gal (cyc N) := cyc_conj hg _
      simp [m, th _ m, χ]
    · rw [if_neg, Matrix.diagonal_apply_ne _ c]
      intro m
      obtain ⟨ζ, hζ⟩ := ex_prim hN
      have z1 := hζ.pow_eq_one
      have w : (s j ζ) ^ N = 1 := by rw [← map_pow, z1, map_one]
      have e1 := mem_Gal_cyc.1 m ζ z1
      have e2 : (s i)⁻¹ (g (s j ζ)) = ζ := e1
      rw [mem_Gal_cyc.1 hg _ w] at e2
      have e3 : s j ζ = s i ζ := by
        have := congrArg (s i) e2
        simpa using this
      rw [(hs i).2.1 ζ z1, (hs j).2.1 ζ z1] at e3
      have e4 := ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e3)
      have e5 : j.val = i.val := pow_injOn_Iio_orderOf (x := (u : ZMod N))
        (Set.mem_Iio.2 (by rw [hp.ord]; exact j.2)) (Set.mem_Iio.2 (by rw [hp.ord]; exact i.2)) e4
      exact c (Fin.ext e5.symm)
  refine ⟨b, s, χ, hb, fun i => (hs i).2.1, ⟨X, fun h hh => ?_⟩, fun P hP hl i => ?_⟩
  · rw [← dgW h hh]
    exact hX h (Gal_anti K0_le hh)
  · set Q := (s i)⁻¹ • P with hQ
    have hQm : Q.IsMaximal := WeilDeligneTheory.A.max_smul hP _
    have hQl : (l : Zb) ∈ Q := nat_smul_mem hl _
    have c0 : IsCrystallineCharOfWeight (cyc N) Q (J.th N N a) fun τ => Z.wt N N a (σ * Z.tOf N τ j₀) :=
      ⟨(J.cris N N a Q hN hlN (by have := hp.three; omega) a0 as hQm hQl).1, H a a0 as Q hQm hQl⟩
    have := c0.conj (s i) fdc (k' := cyc N) (a' := χ i) (fun g hg => cyc_conj hg.2 _) fun g _ => rfl
    rwa [hQ, smul_inv_smul] at this

end DworkFamily.Q.LabelSumCharacterExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.LabelSumCharacterExistence
open PolarisedDeformation DworkFamily.CyclotomicEmbeddingExponent
variable {N n u l : ℕ} [Fact l.Prime]

section
variable {σ : ZMod N} {φ₀ : Qb →+* ℂ} {ι : Ql l ≃+* ℂ} {J : Jac l (jOf ι φ₀)}

theorem twisted_fermatFibre_deRham_local (hp : Par N n u) (hN : 0 < N) (hlN : ¬ l ∣ N) (h1 : l ≡ 1 [MOD N]) (hσ : IsUnit σ)
    (F : Fam N n u l (jOf ι φ₀) J)
    (H : ∀ a : Fin N → ZMod N, (∀ i, a i ≠ 0) → ∑ i, a i = 0 → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.dR 1 l (cyc N) P (c1 (J.th N N a)) fun τ => {Z.wt N N a (σ * Z.tOf N τ (jOf ι φ₀))})
    {L : Fld} (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) {c : Qb} (cL : c ∈ L) (c0 : c ≠ 0)
    {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) {θ : G → (Ol l)ˣ}
    (hθ : IsCrystallineCharOfWeight L P θ fun j => ((n : ℤ) - 1) * mm N n u (σ * tC N φ₀ (ι.toRingHom.comp j))) :
    PadicHodge.cris 1 l L P (c1 (psiOf (F.R 1 0) (n * (n - 1) / 2) θ)) ∧
      PadicHodge.deRhamWithHodgeTateWeights n l L P (TensorProductLifting.tw (F.R c 0) fun g => (psiOf (F.R 1 0) (n * (n - 1) / 2) θ g)⁻¹) (eta l n) := by
  have hl : l.Prime := Fact.out
  have hNP : (N : Zb) ∉ P := LocalLiftingRing.B.not_mem_cop hP hlP ((Nat.Prime.coprime_iff_not_dvd hl).2 hlN).symm
  have hc : Dec P ≤ Gal (cyc N) := dec_cyc hl h1 hP hlP hNP
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero n := ⟨hp.np.ne_zero⟩
  have fdc : FiniteDimensional ℚ (cyc N) := fd_cyc hN
  have t : LocalLiftingRing.At l L P := ⟨fd, hP, hlP⟩
  obtain ⟨b, s, χ, hb, hs, ⟨X, hX⟩, hχ⟩ := ind_data hp hN hlN F H
  set x : (Qb →+* Ql l) → ZMod N := fun j => σ * tC N φ₀ (ι.toRingHom.comp j) with hx
  have x0 : ∀ j, IsUnit (x j) := fun j => hσ.mul (isUnit_tC hN _ _)
  set Wt : Fin n → (Qb →+* Ql l) → ℤ := fun i j => Z.wt N N (aa N n u b) (x j * (u : ZMod N) ^ (-i).val) with hWt
  have cw : ∀ i, IsCrystallineCharOfWeight (cyc N) P (χ i) (Wt i) := fun i => (hχ P hP hlP i).charWeight_congr fun j _ => by
    have e := mul_embeddingExponent_comp hN φ₀ (ι.toRingHom.comp j) (hs i)
    rw [tOf_eq hN φ₀ ι, show ι.toRingHom.comp (j.comp (s i : Qb →+* Qb)) =
      (ι.toRingHom.comp j).comp (s i : Qb →+* Qb) from rfl]
    simp only [hWt, hx]
    rw [← e]
    congr 1
    generalize tC N φ₀ ((ι.toRingHom.comp j).comp (s i : Qb →+* Qb)) = t
    linear_combination (-(σ * t)) * wu hp i
  have le1 : loc L P ≤ loc (cyc N) P := fun g hg => ⟨hg.1, hc hg.1⟩
  have cwL : ∀ i, IsCrystallineCharOfWeight L P (χ i) (Wt i) := fun i => (cw i).res fd le1
  have cΔ : IsCrystallineCharOfWeight L P (dl (F.R 1 0)) fun j => ∑ i, Wt i j :=
    (IsCrystallineCharOfWeight.prod t Finset.univ fun i _ => cwL i).congr fun g hg => by
      rw [detChar_conj X (hX g (hc hg.1)), dl_dg_eq_prod]
  have cψ : IsCrystallineCharOfWeight L P (psiOf (F.R 1 0) (n * (n - 1) / 2) θ) fun j => mm N n u (x j) :=
    ((cΔ.tw _).mul hθ.inv).charWeight_congr fun j _ => by
      rw [sum_wt hp (x0 j) hb]
      ring
  refine ⟨cψ.1, ?_⟩
  set ψ := psiOf (F.R 1 0) (n * (n - 1) / 2) θ with hψ
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  have γ0 : γ ≠ 0 := fun e => c0 (by rw [← hγ, e, zero_pow hN.ne'])
  set k' : Fld := L ⊔ cyc N ⊔ IntermediateField.adjoin ℚ {γ} with hk'
  have fγ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {γ} : Fld) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral γ)
  have fd' : FiniteDimensional ℚ k' := fd_sup (fd_sup fd fdc) fγ
  have Lk : L ≤ k' := le_sup_left.trans le_sup_left
  have ck : cyc N ≤ k' := le_sup_right.trans le_sup_left
  have γk : γ ∈ k' := (le_sup_right : _ ≤ k') (IntermediateField.mem_adjoin_simple_self ℚ γ)
  have sc := F.scale₃ k' 1 0 γ fd' (hK.trans Lk) (one_mem _) (zero_mem _) γk γ0
  rw [one_mul, hγ, zero_mul] at sc
  obtain ⟨Y, hY⟩ := sc
  have t' : LocalLiftingRing.At l k' P := ⟨fd', hP, hlP⟩
  have le2 : loc k' P ≤ loc L P := fun g hg => ⟨hg.1, Gal_anti Lk hg.2⟩
  have le3 : loc k' P ≤ loc (cyc N) P := fun g hg => ⟨hg.1, Gal_anti ck hg.2⟩
  set χ' : Fin n → G → (Ol l)ˣ := fun i g => (ψ g)⁻¹ * χ i g with hχ'
  have d := deRham_diagonal_of_crystallineChars t' (χ := χ') (W := fun i j => -mm N n u (x j) + Wt i j)
    fun i => (cψ.res fd' le2).inv.mul ((cw i).res fd' le3)
  have iso : Iso (loc k' P) (gen (TensorProductLifting.dg χ')) (gen (TensorProductLifting.tw (F.R c 0) fun g => (ψ g)⁻¹)) := by
    refine Iso.gen ⟨Y * X, fun g hg => ?_⟩
    have e1 : F.R c 0 g = (Y * X) * TensorProductLifting.dg χ g * (Y * X)⁻¹ := by
      rw [hY g hg.2, hX g (Gal_anti ck hg.2)]
      group
    exact tw_conj _ _ _ _ _ e1
  have r : IsRep (loc L P) (TensorProductLifting.tw (F.R c 0) fun g => (ψ g)⁻¹) :=
    AutomorphicRepresentationsGL.rep_tw ((F.rep L c 0 fd hK cL (zero_mem _) c0 (by
      rw [zero_pow hN.ne']; exact c0.symm)).mono inf_le_right) (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 cψ.inv.1.1.2.2.2)
  refine deRham_congr_weights (PadicHodge.dR_descent_of_le (PadicHodge.local_admissibility_laws l) t Lk r (PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fd' le_rfl iso d)) fun j _ => ?_
  have A : (Finset.univ : Finset (Fin n)).val.map (fun i => -mm N n u (x j) + Wt i j) =
      ((Finset.univ : Finset (Fin n)).val.map fun i => Wt i j).map (fun y => -mm N n u (x j) + y) := by
    rw [Multiset.map_map]
    rfl
  show _ = (Finset.univ : Finset (Fin n)).val.map fun i => (i.val : ℤ)
  rw [A, wt_ms2 hp (x0 j) hb, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => by simp
end


theorem t_const (hN : 0 < N) (φ₀ : Qb →+* ℂ) (ι : Ql l ≃+* ℂ) {Q : Ideal Zb} (hQ : Dec Q ≤ Gal (cyc N))
    {j j' : Qb →+* Ql l} (hj : PadicHodge.Ind j Q) (hj' : PadicHodge.Ind j' Q) :
    tC N φ₀ (ι.toRingHom.comp j) = tC N φ₀ (ι.toRingHom.comp j') := by
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans l).conj Q j j' hj hj'
  have m : PadicHodge.res j γ ∈ Dec Q := by
    rw [← (PadicHodge.trans l).range Q j hj]
    exact ⟨γ, rfl⟩
  refine (embeddingExponent_eq_of_forall_pow hN φ₀ _ fun z hz => ?_).symm
  have e : j' z = j z := by
    rw [hγ, ← PadicHodge.res_spec, mem_Gal_cyc.1 (hQ m) z hz]
  have := embeddingExponent_spec hN φ₀ (ι.toRingHom.comp j) hz
  simpa [e] using this


theorem ex_prime {L : Fld} (fL : FiniteDimensional ℚ L) (hN : 0 < N) (C : ℕ) :
    ∃ p : ℕ, p.Prime ∧ C < p ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal L ∧ Dec P ≤ Gal (cyc N) := by
  have fc := fd_cyc hN
  have fS : FiniteDimensional ℚ (L ⊔ ⊥ ⊔ cyc N : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fL inferInstance) fc
  have fX : FiniteDimensional ℚ (CyclotomicCompositumGaloisClosure L ⊥ N) := by
    unfold CyclotomicCompositumGaloisClosure
    infer_instance
  have gX : GalOver ⊥ (CyclotomicCompositumGaloisClosure L ⊥ N) := ⟨bot_le, fun g _ x hx => by
    unfold CyclotomicCompositumGaloisClosure at hx ⊢
    have : IsGalois ℚ (IntermediateField.normalClosure ℚ (L ⊔ ⊥ ⊔ cyc N : Fld) Qb) :=
      { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
        to_normal := normalClosure.normal ℚ _ Qb }
    exact ((InfiniteGalois.normal_iff_isGalois _).2 this).conj_mem x hx g⟩
  have leX : (L ⊔ ⊥ ⊔ cyc N : Fld) ≤ CyclotomicCompositumGaloisClosure L ⊥ N := IntermediateField.le_normalClosure _
  obtain ⟨p, pp, Cp, h⟩ := Z.existsSplitPrime_holds _ C fX gX
  exact ⟨p, pp, Cp, fun P hP hp => ⟨(h P hP hp).trans (Gal_anti ((le_sup_left.trans le_sup_left).trans leX)),
    (h P hP hp).trans (Gal_anti (le_sup_right.trans leX))⟩⟩

section
variable {l : ℕ} [Fact l.Prime]

theorem w_conj (hp : Par N n u) (hN : 0 < N) {L : Fld} (fL : Fd L) (hK : K0 N n u ≤ L)
    {σ : ZMod N} (hσ : IsUnit σ) (φ₀ f : Qb →+* ℂ) {g : G} (hg : g ∈ Gal (kp L)) :
    (g ∈ Gal L → wW N n u σ φ₀ f = wW N n u σ φ₀ (f.comp (g : Qb →+* Qb))) ∧
      (g ∉ Gal L → wW N n u σ φ₀ f = ((n : ℤ) - 1) * ((N : ℤ) - n - 1) - wW N n u σ φ₀ (f.comp (g : Qb →+* Qb))) := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨a, ha⟩ := exists_exponent_actsOnRootsOfUnityByPow hN g
  have e := mul_embeddingExponent_comp hN φ₀ f ha
  set t := tC N φ₀ (f.comp (g : Qb →+* Qb)) with ht
  have t0 : IsUnit t := isUnit_tC hN _ _
  refine ⟨fun m => ?_, fun m => ?_⟩
  · have := memPowersMod_of_mem_gal_of_actsByPow hp (Gal_anti hK m) ha
    simp only [wW]
    rw [← e, ← ht, show σ * (a * t) = σ * t * a by ring, minimalWeight_mul_of_memPowersMod hp _ this]
  · obtain ⟨a', h1, h2⟩ := exists_memPowersMod_actsByPow_neg fL hp hK g hg m
    have e1 : a = -a' := actsOnRootsOfUnityByPow_unique_of_pos hN ha h2
    have x0 : IsUnit (σ * t) := hσ.mul t0
    have e2 := minimalWeight_add_neg hp x0
    simp only [wW]
    rw [← e, ← ht, e1, show σ * (-a' * t) = -(σ * t) * a' by ring, minimalWeight_mul_of_memPowersMod hp _ h1]
    have : mm N n u (-(σ * t)) = (N : ℤ) - n - 1 - mm N n u (σ * t) := by linarith
    rw [this]
    ring
end

theorem seed (h25 : WeilDeligneTheory.CMCharacterExistence) (hp : Par N n u) (hN : 0 < N) {L : Fld} (fL : Fd L)
    (hK : K0 N n u ≤ L) {D : Set (Ideal Zb)} (hD : ∀ P ∈ D, P.IsMaximal ∧ Spl L P)
    (hB : ∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P) {σ : ZMod N} (hσ : IsUnit σ) (φ₀ : Qb →+* ℂ) {e : ℕ}
    (he : ((2 * e : ℕ) : ℤ) = ((n : ℤ) - 1) * ((N : ℤ) - n - 1)) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ) (θ : G → (Ol l)ˣ), (∀ P ∈ D, (l : Zb) ∉ P) ∧
      IsRep (Gal L) (c1 θ) ∧
      (∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
        eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q →
        PadicHodge.D.dR 1 l L Q (c1 θ) fun j => {wW N n u σ φ₀ (ι.toRingHom.comp j)}) ∧
      ∀ P ∈ D, Unram L P (c1 θ) := by
  obtain ⟨B, hB⟩ := hB
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have fk : FiniteDimensional ℚ (kp L) := fL.1.tr.1
  obtain ⟨l, pp, Cp, hX⟩ := ex_prime (L := L) fd hN (B.sup id)
  have : Fact l.Prime := ⟨pp⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have lD : ∀ P ∈ D, (l : Zb) ∉ P := fun P hP lP => by
    have := hB P hP
    simp only [Off, not_forall, not_not] at this
    obtain ⟨p, hb, q, m⟩ := this
    have lt : p < l := lt_of_le_of_lt (Finset.le_sup (f := id) hb) Cp
    exact LocalLiftingRing.B.not_mem_cop (hD P hP).1 m ((Nat.coprime_primes pp q).2 (by omega)) lP
  set A : Set (Ideal Zb) := {P | P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)} with hA
  obtain ⟨T, rT, TA, cov⟩ := hf.reps_ex (kp L) fk A (insert l B) fun P hP => by
    rcases hP with h | h
    · exact ⟨(hD P h).1, fun o => hB P h fun p m => o p (Finset.mem_insert_of_mem m)⟩
    · exact ⟨h.1, fun o => o l (Finset.mem_insert_self _ _) pp h.2⟩
  have spl : ∀ P ∈ A, P.IsMaximal ∧ Spl L P := fun P hP => by
    rcases hP with h | h
    · exact hD P h
    · exact ⟨h.1, fun g hg => (hX P h.1 h.2).1 hg.1⟩
  have exj : ∀ i : T, ∃ j : Qb →+* Ql l, (l : Zb) ∈ i.1 → PadicHodge.Ind j i.1 := fun i => by
    by_cases h : (l : Zb) ∈ i.1
    · obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex i.1 (rT.1 _ i.2) h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨ι.symm.toRingHom.comp φ₀, fun c => absurd c h⟩
  choose J hJ using exj
  let c : T → ℤ := fun i => wW N n u σ φ₀ (ι.toRingHom.comp (J i))
  let ψ : T → G → (Ol l)ˣ := fun i => if (l : Zb) ∈ i.1 then fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-c i) else fun _ => 1
  obtain ⟨θ, r, pl, ine⟩ := exists_crystalline_char_extending_inertia h25 fL (I := T) (fun i => i.1) ψ e (fun i => spl _ (TA _ i.2))
    (fun i i' h => Subtype.ext (rT.2 _ i.2 _ i'.2 h))
    (fun Q m lQ => by
      obtain ⟨t, ht, g, hg, rfl⟩ := cov Q (.inr ⟨m, lQ⟩)
      exact ⟨⟨t, ht⟩, g, hg, rfl⟩)
    (fun i => by
      by_cases h : (l : Zb) ∈ i.1
      · have e1 : ψ i = fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-c i) := if_pos h
        rw [e1]
        have := (IsCrystallineCharOfWeight.eps (k := L) ⟨fd, rT.1 _ i.2, h⟩ (-c i)).1
        exact ⟨this.1.2.2.2, fun _ => this⟩
      · have e1 : ψ i = fun _ => 1 := if_neg h
        rw [e1]
        exact ⟨WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 ⟨fun _ _ _ _ => by simp, continuousOn_const.congr fun _ _ => rfl⟩, fun c => absurd c h⟩)
  have ch : ∀ Q : Ideal Zb, TensorProductLifting.IsCh (loc L Q) θ := fun Q =>
    WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 (r.mono inf_le_right)
  have key : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → IsCrystallineCharOfWeight L Q θ fun j => wW N n u σ φ₀ (ι.toRingHom.comp j) := by
    intro Q m lQ
    obtain ⟨t, ht, g, hg, rfl⟩ := cov Q (.inr ⟨m, lQ⟩)
    have lt : (l : Zb) ∈ t := Same.nat (Same.symm ⟨g, hg, rfl⟩) lQ
    obtain ⟨j₁, h1⟩ := (PadicHodge.trans l).ex _ m lQ
    have h2 : PadicHodge.Ind (j₁.comp (g : Qb →+* Qb)) t := fun x => by
      rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), h1]; rfl
    have e2 := t_const hN φ₀ ι (hX t (rT.1 _ ht) lt).2 (hJ ⟨t, ht⟩ lt) h2
    have ci : c ⟨t, ht⟩ = wW N n u σ φ₀ ((ι.toRingHom.comp j₁).comp (g : Qb →+* Qb)) := by
      simp only [c, wW]
      rw [e2]
      rfl
    have wc := w_conj hp hN fL hK hσ φ₀ (ι.toRingHom.comp j₁) hg
    set cQ := wW N n u σ φ₀ (ι.toRingHom.comp j₁) with hcQ
    have ii : ∀ h ∈ WeilDeligneTheory.LocalInertiaGroup L (g • t), θ h = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h ^ (-cQ) := fun h hh => by
      have hy : g⁻¹ * h * g ∈ Ine t ⊓ Gal L := ⟨mem_Ine_smul.1 hh.1, hf.inv_conj_mem_gal_of_fd fL hg hh.2⟩
      have e3 := ine ⟨t, ht⟩ _ hy
      have e4 : ψ ⟨t, ht⟩ = fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-c ⟨t, ht⟩) := if_pos lt
      have e5 : WeilDeligneTheory.A.integralCyclotomicCharacter₂ l (g⁻¹ * h * g) = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h := by
        rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
      rw [e4] at e3
      simp only [e5] at e3
      have tc := th_conj fL r pl hg hh.2
      by_cases c1 : g ∈ Gal L
      · rw [tc.1 c1, e3, ci, ← wc.1 c1]
      · rw [tc.2 c1, e3, wc.2 c1, ← ci, ← he, ← zpow_neg, ← zpow_add]
        congr 1
        ring
    have cw := IsCrystallineCharOfWeight.ine (IsCrystallineCharOfWeight.eps (k := L) (P := g • t) ⟨fd, m, lQ⟩ (-cQ)) (ch _) ii
    refine cw.charWeight_congr fun j hj => ?_
    have e6 := t_const hN φ₀ ι (hX _ m lQ).2 hj h1
    simp only [hcQ, wW]
    rw [e6, neg_neg]
  refine ⟨l, inferInstance, ι, θ, lD, r, pl, fun Q m lQ => (key Q m lQ).2, fun P hP => ?_⟩
  obtain ⟨t, ht, g, hg, rfl⟩ := cov P (.inl hP)
  have nt : (l : Zb) ∉ t := fun c => lD _ hP (Same.nat ⟨g, hg, rfl⟩ c)
  intro h hh
  have hy : g⁻¹ * h * g ∈ Ine t ⊓ Gal L := ⟨mem_Ine_smul.1 hh.1, hf.inv_conj_mem_gal_of_fd fL hg hh.2⟩
  have e3 := ine ⟨t, ht⟩ _ hy
  have e4 : ψ ⟨t, ht⟩ = fun _ => 1 := if_neg nt
  rw [e4] at e3
  have tc := th_conj fL r pl hg hh.2
  have e5 : θ h = 1 := by
    by_cases c1 : g ∈ Gal L
    · rw [tc.1 c1, e3]
    · have eo : WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h = 1 := by
        apply WeilDeligneTheory.A.uq_injective
        apply Units.ext
        simpa [WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter] using LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia (hD _ hP).1 (lD _ hP) hh.1
      rw [tc.2 c1, e3, eo]
      simp
  ext i j
  simp [TensorProductLifting.dg, e5]

end DworkFamily.Q.LabelSumCharacterExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.LabelSumCharacterExistence
open PolarisedDeformation DworkFamily.CyclotomicEmbeddingExponent DworkFamily.Z

theorem nat_mem {P : Ideal Zb} (hP : P.IsMaximal) {N : ℕ} (h0 : 0 < N) (m : (N : Zb) ∈ P) :
    ∃ q : ℕ, (q.Prime ∧ q ∣ N) ∧ (q : Zb) ∈ P := by
  have : P.IsPrime := hP.isPrime
  induction N using Nat.recOnMul with
  | zero => omega
  | one => exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using m)) hP.ne_top
  | prime p hp => exact ⟨p, ⟨hp, dvd_rfl⟩, m⟩
  | mul a b ha hb =>
    have a0 : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at h0
    have b0 : 0 < b := Nat.pos_of_ne_zero fun e => by simp [e] at h0
    rw [Nat.cast_mul] at m
    rcases this.mem_or_mem m with m | m
    · obtain ⟨q, ⟨q1, q2⟩, q3⟩ := ha a0 m
      exact ⟨q, ⟨q1, q2.mul_right b⟩, q3⟩
    · obtain ⟨q, ⟨q1, q2⟩, q3⟩ := hb b0 m
      exact ⟨q, ⟨q1, q2.mul_left a⟩, q3⟩
end DworkFamily.Q.LabelSumCharacterExistence

namespace DworkFamily.Q
open PolarisedDeformation DworkFamily.CyclotomicEmbeddingExponent DworkFamily.Z LabelSumCharacterExistence

theorem psiExS (stk : StickelbergerHodgeTateWeights) (chw : ChW) (cmCharacterExistence_of_cft : WeilDeligneTheory.CMCharacterExistence) : PsiExS := by
  intro N n u φ₀ J Fm L _ c D hpar _ hdvd fL hK cL c0 hD hDN hB
  obtain ⟨σ, hσ, S⟩ := stk
  have σ0 : IsUnit (σ : ZMod N) := by
    rcases hσ with rfl | rfl <;> simp
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have cL' : c ∈ L := fL.1.le cL
  have N0 : 0 < N := by have := hpar.three; omega
  have : NeZero N := ⟨N0.ne'⟩
  have : NeZero n := ⟨hpar.np.ne_zero⟩
  have hle : n + 1 ≤ N := by
    have := Nat.le_of_dvd (by have := hpar.three; omega) hdvd
    have := hpar.three
    omega
  obtain ⟨e, he, ar⟩ := arith (N := N) (hpar.np.odd_of_ne_two hpar.n2) hle
  obtain ⟨l₀, f₀, ι₀, θ, lD, r, pl, dr, un⟩ := seed cmCharacterExistence_of_cft hpar N0 fL hK hD hB σ0 φ₀ he
  obtain ⟨B, hC⟩ := chw l₀ L ι₀ e θ (wW N n u (σ : ZMod N) φ₀) fL r pl dr
  let k := n * (n - 1) / 2
  let th : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → G → (Ol l)ˣ := fun l _ ι => (hC l ι).choose
  let ψ : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → G → (Ol l)ˣ := fun l _ ι =>
    if h : ¬ l ∣ N then psiOf ((Fm l (jOf ι φ₀) N u hpar h).R 1 0) k (th l ι) else fun _ => 1
  have eψ : ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (h : ¬ l ∣ N),
      ψ l ι = psiOf ((Fm l (jOf ι φ₀) N u hpar h).R 1 0) k (th l ι) := fun l _ ι h => dif_pos h
  have unR : ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (h : ¬ l ∣ N) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∉ P →
      (N : Zb) ∉ P → Unram L P ((Fm l (jOf ι φ₀) N u hpar h).R 1 0) := fun l _ ι h P hP hl hNP =>
    (Fm l (jOf ι φ₀) N u hpar h).unr L 1 0 P 1 0 fd hK (one_mem _) (zero_mem _) hP hl hNP (good10 hP N0)
  refine ⟨ψ, B, fun l _ ι hl => ?_⟩
  set F := Fm l (jOf ι φ₀) N u hpar hl with hF
  obtain ⟨t1, t2, t3, t4, t5⟩ := (hC l ι).choose_spec
  have rR := isRep_fermatFibre_one F fd hK N0
  rw [eψ l ι hl]
  refine ⟨WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (WeilDeligneTheory.A.isWeilCharacter_mul (WeilDeligneTheory.A.isWeilCharacter_mul (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _) (isCh_dl rR))
    (WeilDeligneTheory.A.isWeilCharacter_inv (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 t1))), fun s hs hs' g hg => ?_, fun P hP lP => ?_, fun l' _ ι' hl' => ?_,
    fun lB hl₂ h1 _ P hP lP => ?_⟩
  · have pol := F.pol L 1 0 fd hK fL.1 (one_mem _) (zero_mem _) one_ne_zero (by simp [zero_pow N0.ne'])
      (exists_memPowersMod_actsByPow_neg fL hpar hK)
    exact psi_pol fL rR pol ι t2 ar hs hs' hg
  · exact psi_unr (hD P hP).1 lP (unR l ι hl P (hD P hP).1 lP (hDN P hP))
      (t4 P (hD P hP).1 (lD P hP) lP (un P hP))
  · rw [eψ l' ι' hl']
    obtain ⟨-, -, ⟨B₁, b₁⟩, -, -⟩ := (hC l ι).choose_spec
    obtain ⟨-, -, ⟨B₂, b₂⟩, -, -⟩ := (hC l' ι').choose_spec
    refine ⟨B₁ ∪ B₂ ∪ {l₀} ∪ N.primeFactors, fun P hP o lP lP' => ?_⟩
    have o1 : Off B₁ P := fun p m => o p (by simp [m])
    have o2 : Off B₂ P := fun p m => o p (by simp [m])
    have lP₀ : (l₀ : Zb) ∉ P := o l₀ (by simp) f₀.out
    have NP : (N : Zb) ∉ P := fun m => by
      obtain ⟨q, qN, qP⟩ := nat_mem hP N0 m
      exact o q (by simp [qN.1, qN.2, N0.ne']) qN.1 qP
    obtain ⟨-, u1, c1⟩ := b₁ P hP o1 lP₀ lP
    obtain ⟨-, -, c2⟩ := b₂ P hP o2 lP₀ lP'
    refine ⟨psi_unr hP lP (unR l ι hl P hP lP NP) u1, fun φ hφ => ?_⟩
    exact psiOf_compatible hP lP lP' hφ
      (det_frob_compatible F (Fm l' (jOf ι' φ₀) N u hpar hl') hpar N0 fd hK hP lP lP' NP hφ)
      ((c1 φ hφ).symm.trans (c2 φ hφ))
  · obtain ⟨c3, d3⟩ := t5 lB P hP lP
    have H : ∀ a : Fin N → ZMod N, (∀ i, a i ≠ 0) → ∑ i, a i = 0 → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
        PadicHodge.D.dR 1 l (cyc N) P (c1 ((J l (jOf ι φ₀)).th N N a)) fun τ =>
          {wt N N a ((σ : ZMod N) * tOf N τ (jOf ι φ₀))} := fun a a0 as P hP lP =>
      S l (jOf ι φ₀) (J l (jOf ι φ₀)) N N a N0 h1 (by have := hpar.three; omega) a0 as P hP lP
    exact twisted_fermatFibre_deRham_local hpar N0 hl h1 σ0 F H fd hK cL' c0 hP lP ⟨c3, d3⟩
end DworkFamily.Q

end
end
