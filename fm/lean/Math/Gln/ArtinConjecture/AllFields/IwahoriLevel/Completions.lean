import Gln.ArtinConjecture.AllFields.IwahoriLevel.Defs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Loc
section general
variable {F : Type} [NormedField F] {Λ : Type} [CommRing Λ] {e n : ℕ}

theorem IwahoriCompletions.mem_units {u : Fˣ} : u ∈ units F ↔ ‖(u : F)‖ = 1 := Iff.rfl

variable (F) in
def powUnits (e : ℕ) : Subgroup Fˣ := (units F).map (powMonoidHom e)

theorem mem_powUnits {u : Fˣ} : u ∈ powUnits F e ↔ ∃ y ∈ units F, y ^ e = u := Iff.rfl
@[simp] theorem powUnits_one : powUnits F 1 = units F := by ext; simp [mem_powUnits]
theorem powUnits_le : powUnits F e ≤ units F := by rintro _ ⟨y, hy, rfl⟩; exact pow_mem hy e
theorem powUnits_anti (h : e ∣ n) : powUnits F n ≤ powUnits F e := by
  obtain ⟨d, rfl⟩ := h
  rintro _ ⟨y, hy, rfl⟩; exact ⟨y ^ d, pow_mem hy d, (pow_mul' y e d).symm⟩

variable [IsUltrametricDist F]
namespace IwahoriCompletions
open IsUltrametricDist

theorem norm_eq_one {x : F} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)

theorem norm_mul_sub_one {x y : F} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, norm_eq_one hx, one_mul]) hx)

theorem norm_taylor {x : F} (h : ‖x‖ < 1) (m : ℕ) : ‖(1 + x) ^ m - 1 - m * x‖ ≤ ‖x‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (1 + x) ^ (m + 1) - 1 - (m + 1 : ℕ) * x = (1 + x) * ((1 + x) ^ m - 1 - m * x) + m * x ^ 2 by push_cast; ring]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rwa [norm_mul, norm_eq_one (x := 1 + x) (by simpa), one_mul]
    · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one F m)

variable [ProperSpace F]

theorem exists_root (he : ‖(e : F)‖ = 1) {u : Fˣ} (hu : ‖(u : F) - 1‖ < 1) : ∃ y : Fˣ, ‖(y : F) - 1‖ < 1 ∧ y ^ e = u := by
  obtain ⟨y, hy, min⟩ := (Metric.isCompact_of_isClosed_isBounded (IsUltrametricDist.isClosed_ball (1 : F) 1)
    Metric.isBounded_ball).exists_isMinOn ⟨1, by simp⟩ (f := fun y => ‖y ^ e - u‖) (by fun_prop)
  rw [mem_ball_iff_norm] at hy
  replace min : ∀ z : F, ‖z - 1‖ < 1 → ‖y ^ e - u‖ ≤ ‖z ^ e - u‖ := fun z hz => min (mem_ball_iff_norm.2 hz)
  have y1 := norm_eq_one hy
  have y0 : y ≠ 0 := norm_ne_zero_iff.1 (by simp [y1])
  have e0 : (e : F) ≠ 0 := norm_ne_zero_iff.1 (by simp [he])
  obtain ⟨d, hd⟩ : ∃ d : F, u = y ^ e * (1 + e * d) := ⟨(u / y ^ e - 1) / e, by field_simp; ring⟩
  have nd : ‖y ^ e - u‖ = ‖d‖ := by
    rw [show y ^ e - u = -(y ^ e * e * d) by rw [hd]; ring]; simp [y1, he]
  have d1 : ‖d‖ < 1 := nd ▸ (min 1 (by simp)).trans_lt (by rwa [one_pow, norm_sub_rev])
  have := min (y * (1 + d)) (norm_mul_sub_one hy (by simpa))
  rw [nd, show (y * (1 + d)) ^ e - u = y ^ e * ((1 + d) ^ e - 1 - e * d) by rw [hd, mul_pow]; ring, norm_mul, norm_pow, y1,
    one_pow, one_mul] at this
  have d0 : d = 0 := norm_le_zero_iff.1 (by nlinarith [norm_taylor d1 e])
  exact ⟨Units.mk0 y y0, hy, Units.ext (by simp [hd, d0])⟩

structure IsRes {C : Type} [CommGroup C] (ρ : units F →* C) : Prop where
  surj : Function.Surjective ρ
  ker : ∀ u, ρ u = 1 ↔ ‖(u.1 : F) - 1‖ < 1
  card : ‖(Nat.card C : F)‖ = 1

variable {C : Type} [CommGroup C] [IsCyclic C] [Finite C] {ρ : units F →* C}

theorem IsRes.norm (h : IsRes ρ) (he : e ∣ Nat.card C) : ‖(e : F)‖ = 1 := by
  obtain ⟨d, hd⟩ := he
  refine (norm_natCast_le_one F e).antisymm (h.card.ge.trans ?_)
  rw [hd, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one F d)

theorem IsRes.lift (h : IsRes ρ) (he : e ∣ Nat.card C) {u : units F} {c : C} (hc : c ^ e = ρ u) : ∃ y, ρ y = c ∧ y ^ e = u := by
  obtain ⟨x, rfl⟩ := h.surj c
  obtain ⟨y, hy, k⟩ := exists_root (h.norm he) ((h.ker (u / x ^ e)).1 (by simp [hc]))
  refine ⟨⟨y, norm_eq_one hy⟩ * x, by rw [map_mul, (h.ker _).2 hy, one_mul], Subtype.ext ?_⟩
  simp [mul_pow, k]

theorem IsRes.subgroupOf (h : IsRes ρ) (he : e ∣ Nat.card C) :
    (powUnits F e).subgroupOf (units F) = (powMonoidHom e : C →* C).range.comap ρ := by
  ext u
  constructor
  · rintro ⟨y, hy, k⟩
    exact ⟨ρ ⟨y, hy⟩, (map_pow ρ _ e).symm.trans (congrArg ρ (Subtype.ext k))⟩
  · rintro ⟨c, hc⟩
    obtain ⟨y, -, rfl⟩ := h.lift he hc
    exact ⟨y, y.2, rfl⟩

theorem IsRes.relIndex (h : IsRes ρ) (he : e ∣ Nat.card C) : (powUnits F e).relIndex (units F) = e := by
  rw [Subgroup.relIndex, h.subgroupOf he, Subgroup.index_comap_of_surjective _ h.surj, IsCyclic.index_powMonoidHom_range,
    Nat.gcd_eq_right he]

theorem IsRes.isCyclic (h : IsRes ρ) {U : Subgroup Fˣ} (hU : IsTame U) :
    IsCyclic (units F ⧸ U.subgroupOf (units F)) ∧ Finite (units F ⧸ U.subgroupOf (units F)) := by
  let f := ρ.liftOfSurjective h.surj ⟨QuotientGroup.mk' (U.subgroupOf (units F)), fun u hu =>
    (QuotientGroup.eq_one_iff u).2 (hU.mem _ ((h.ker u).1 hu))⟩
  have : Function.Surjective f := fun x => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨ρ u, by simp [f]⟩
  exact ⟨isCyclic_of_surjective f this, .of_surjective f this⟩

theorem IsRes.root (h : IsRes ρ) (he : e * n ∣ Nat.card C) : ∃ ζ ∈ powUnits F e, IsPrimitiveRoot ζ n := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  obtain ⟨z, rfl, hz⟩ := h.lift dvd_rfl (u := 1) (c := c) (by simp)
  have : IsPrimitiveRoot z.1 (Nat.card C) := ⟨congrArg Subtype.val hz, fun l hl =>
    hc ▸ orderOf_dvd_of_pow_eq_one (by rw [← map_pow, show z ^ l = 1 from Subtype.ext hl, map_one])⟩
  obtain ⟨d, hd⟩ := he
  exact ⟨z.1 ^ (d * e), ⟨z.1 ^ d, pow_mem z.2 d, (pow_mul _ d e).symm⟩, this.pow Nat.card_pos (by rw [hd]; ring)⟩
end IwahoriCompletions
end general

open NumberField IsDedekindDomain IsLocalRing
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {Λ : Type} [CommRing Λ] {e n : ℕ}

namespace IwahoriCompletions
theorem norm_lt_one {x : v.adicCompletion K} : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff
theorem norm_le_one {x : v.adicCompletion K} : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff

theorem residue_eq_zero (x : v.adicCompletionIntegers K) : residue _ x = 0 ↔ ‖x.1‖ < 1 := by
  rw [residue_eq_zero_iff, norm_lt_one]; exact Valuation.mem_maximalIdeal_iff _ _

theorem exists_approx {x : v.adicCompletion K} (hx : ‖x‖ ≤ 1) : ∃ r : 𝓞 K, ‖algebraMap K (v.adicCompletion K) r - x‖ < 1 := by
  obtain ⟨y, hy⟩ := (HeightOneSpectrum.denseRange_algebraMap K v).exists_dist_lt x one_pos
  rw [dist_comm, dist_eq_norm] at hy
  have val : ∀ y : K, Valued.v (algebraMap K (v.adicCompletion K) y) = v.valuation K y :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v
  have y1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy.le hx)
  rw [sub_add_cancel, norm_le_one, val] at y1
  obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer y1 1
  rw [Units.val_one, ← val, ← norm_lt_one, map_sub] at hr
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hr hy)
  rw [sub_add_sub_cancel] at this
  exact ⟨r, this⟩

theorem card_res : Nat.card (ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  let f := (residue _).comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have s : Function.Surjective f := fun x => by
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨r, hr⟩ := exists_approx v ((norm_le_one v).2 x.2)
    exact ⟨r, sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((residue_eq_zero v (algebraMap _ _ r - x)).2 hr))⟩
  have k : RingHom.ker f = v.asIdeal := Ideal.ext fun r =>
    (residue_eq_zero v _).trans (FinitePlace.norm_lt_one_iff_mem K v r)
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective s).toEquiv, k]; rfl

theorem finite_res : Finite (ResidueField (v.adicCompletionIntegers K)) :=
  Nat.finite_of_card_ne_zero (by rw [card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

instance properSpace : ProperSpace (v.adicCompletion K) :=
  Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.2
    ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)), finite_res v⟩

def toInt : units (v.adicCompletion K) →* v.adicCompletionIntegers K where
  toFun u := ⟨u.1, (norm_le_one v).1 (mem_units.1 u.2).le⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def res : units (v.adicCompletion K) →* (ResidueField (v.adicCompletionIntegers K))ˣ :=
  ((residue _).toMonoidHom.comp (toInt v)).toHomUnits

theorem isRes : IsRes (res v) := by
  have one : ∀ x : v.adicCompletionIntegers K, residue _ x ≠ 0 → ‖x.1‖ = 1 := fun x h =>
    ((norm_le_one v).2 x.2).eq_of_not_lt (mt (residue_eq_zero v x).2 h)
  refine ⟨fun c => ?_, fun u => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := residue_surjective c.1
    have := one x (hx ▸ c.ne_zero)
    exact ⟨⟨Units.mk0 x.1 (norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)), this⟩, Units.ext hx⟩
  · refine Iff.trans ?_ (residue_eq_zero v (toInt v u - 1))
    rw [map_sub, map_one, sub_eq_zero, Units.ext_iff]; rfl
  · have := finite_res v
    let _ := Fintype.ofFinite (ResidueField (v.adicCompletionIntegers K))
    have := one (Nat.card (ResidueField (v.adicCompletionIntegers K))ˣ : ℕ) (by
      rw [map_natCast, Nat.card_units, Nat.cast_pred Nat.card_pos]; simp)
    simpa using this

theorem card_units : Nat.card (ResidueField (v.adicCompletionIntegers K))ˣ = Ideal.absNorm v.asIdeal - 1 := by
  rw [Nat.card_units, card_res]
end IwahoriCompletions

example : IsUltrametricDist (v.adicCompletion K) := inferInstance

theorem isUniformizer_of_valued {ϖ : (v.adicCompletion K)ˣ} (h : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) : IsUniformizer ϖ := by
  refine ⟨(IwahoriCompletions.norm_lt_one v).2 (by rw [h]; decide), fun x hx => Valued.toNormedField.norm_le_iff.2 ?_⟩
  rw [h, ← WithZero.lt_mul_exp_iff_le (by simp)]
  rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  exact (IwahoriCompletions.norm_lt_one v).1 hx

theorem exists_isUniformizer : ∃ ϖ : (v.adicCompletion K)ˣ, IsUniformizer ϖ := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v (WithZero.exp (-1 : ℤ))
  exact ⟨Units.mk0 x (fun h => WithZero.exp_ne_zero (hx.symm.trans (by rw [h, map_zero]))), isUniformizer_of_valued v hx⟩

theorem isTame_powUnits (h : e ∣ Ideal.absNorm v.asIdeal - 1) : IsTame (powUnits (v.adicCompletion K) e) where
  nontrivial := (exists_isUniformizer v).imp fun _ h => h.1
  norm_eq _ hu := powUnits_le hu
  mem _ hu :=
    have := IwahoriCompletions.finite_res v
    let ⟨y, hy, k⟩ := IwahoriCompletions.exists_root ((IwahoriCompletions.isRes v).norm (e := e) (by rwa [IwahoriCompletions.card_units])) hu
    ⟨y, IwahoriCompletions.norm_eq_one hy, k⟩

theorem isDeep_powUnits (h : e * n ∣ Ideal.absNorm v.asIdeal - 1) (hn : (n : Λ) = 0) : IsDeep Λ (powUnits (v.adicCompletion K) e) := by
  have := IwahoriCompletions.finite_res v
  refine ⟨isTame_powUnits v (dvd_of_mul_right_dvd h), n, ?_⟩
  rw [← IwahoriCompletions.card_units] at h
  exact ⟨(IwahoriCompletions.isRes v).norm (dvd_of_mul_left_dvd h), hn, (IwahoriCompletions.isRes v).root h⟩

theorem isTame_units_adic : IsTame (units (v.adicCompletion K)) := by simpa using isTame_powUnits v (one_dvd _)

theorem isDeep_units_adic (h : n ∣ Ideal.absNorm v.asIdeal - 1) (hn : (n : Λ) = 0) : IsDeep Λ (units (v.adicCompletion K)) := by
  simpa using isDeep_powUnits v (e := 1) (by simpa) hn

theorem relIndex_powUnits (h : e ∣ Ideal.absNorm v.asIdeal - 1) :
    (powUnits (v.adicCompletion K) e).relIndex (units (v.adicCompletion K)) = e :=
  have := IwahoriCompletions.finite_res v
  (IwahoriCompletions.isRes v).relIndex (by rwa [IwahoriCompletions.card_units])

theorem IsTame.isCyclic_diamond {v : HeightOneSpectrum (𝓞 K)} {U : Subgroup (v.adicCompletion K)ˣ} (hU : IsTame U) :
    IsCyclic (units (v.adicCompletion K) ⧸ U.subgroupOf (units _)) :=
  have := IwahoriCompletions.finite_res v
  ((IwahoriCompletions.isRes v).isCyclic hU).1

theorem IsTame.finite_diamond {v : HeightOneSpectrum (𝓞 K)} {U : Subgroup (v.adicCompletion K)ˣ} (hU : IsTame U) :
    Finite (units (v.adicCompletion K) ⧸ U.subgroupOf (units _)) :=
  have := IwahoriCompletions.finite_res v
  ((IwahoriCompletions.isRes v).isCyclic hU).2
end ArtinAllFields.Loc
