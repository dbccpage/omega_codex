import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
noncomputable section
open scoped Classical Pointwise
open Matrix NumberField
namespace ArtinAllFields.Cx
variable {p N i : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} {v : Pl K}

variable (p R S v) in
def heckeFn (i : ℕ) (x : GA K N) : R := if i ≤ N ∧ ∃ u₁ ∈ cong p K N, ∃ u₂ ∈ cong p K N,
  x = part Sᶜ u₁ * (diag fun j => if j.1 < i then (unif v)⁻¹ else 1) * part Sᶜ u₂ then (-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2 else 0

open HeckeOperators Lc Dvr

theorem heckeFn_contra (x : GA K N) : heckeFn p R S v i (contra x) = heckeFn p R S v i x⁻¹ := by
  have c (u : GA K N) : contra (part Sᶜ u) = part Sᶜ (contra u) := ga_ext fun w => by by_cases h : w ∈ S <;> simp [h]
  have {t} {x y : GA K N} (e : y = (contra x)⁻¹) : (∃ u₁ ∈ cong p K N, ∃ u₂ ∈ cong p K N, x = part Sᶜ u₁ * diag t * part Sᶜ u₂) →
      ∃ u₁ ∈ cong p K N, ∃ u₂ ∈ cong p K N, y = part Sᶜ u₁ * diag t * part Sᶜ u₂ := fun ⟨a, ha, b, hb, h⟩ =>
    ⟨_, inv_mem (contra_mem_cong hb), _, inv_mem (contra_mem_cong ha), by simp [e, h, c, contra_diag, mul_assoc]⟩
  exact if_congr (and_congr_right' ⟨this (by simp [contra_eq]), this (by simp)⟩) rfl rfl

theorem HeckeOperators.std_transpose (y : Mat K N N) : (stdTest yᵀ : R) = stdTest y := if_congr ⟨fun h i j => h j i, fun h i j => h j i⟩ rfl rfl
theorem HeckeOperators.std_mul (y : Mat K N N) (a : GA K N) :
    (stdTest (y * a.val) : R) = if ∀ w : Pl K, (completionValuationRing w).IsIntegralMatrix₁₅ (y.map (ev w) * (evG w a).val) then 1 else 0 :=
  if_congr (integral_iff_forall_place.trans (by simp only [Matrix.map_mul, val_evalGL])) rfl rfl
theorem HeckeOperators.std_inv (y : Mat K N N) : ∀ u ∈ cong p K N, ∀ a, (stdTest (y * (a * part Sᶜ u).val) : R) = stdTest (y * a.val) := fun u m a => by
  rw [Units.val_mul, ← mul_assoc, std_mul]
  exact if_congr (.trans (forall₂_congr fun w _ => in_mul (mem_one.1 (cong_anti (one_dvd p) (part_mem_cong _ m)) w)) integral_iff_forall_place.symm) rfl rfl
theorem HeckeOperators.stdTest_mul_put (y : Mat K N N) (g) : (stdTest (y * (put v g).val) : R) =
    (if (completionValuationRing v).IsIntegralMatrix₁₅ (y.map (ev v) * g.val) then 1 else 0) * if ∀ w ≠ v, (completionValuationRing w).IsIntegralMatrix₁₅ (y.map (ev w)) then 1 else 0 := by
  rw [std_mul, ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by rw [← and_forall_ne v]; simp +contextual) rfl rfl

variable [Fact p.Prime]
theorem heckeFn_compact : HasCompactSupport (heckeFn p R S v i : GA K N → R) :=
  have c := (isCompact_cong (p := p) (K := K) (N := N)).image (continuous_part Sᶜ)
  .intro ((c.mul (isCompact_singleton (x := diag fun j => if j.1 < i then (Cx.unif v)⁻¹ else 1))).mul c)
    fun _ h => if_neg fun ⟨_, a, ha, b, hb, e⟩ => h (e ▸ Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_image_of_mem _ ha) rfl) (Set.mem_image_of_mem _ hb))
theorem heckeFn_inv : ∀ u₁ ∈ cong p K N, ∀ u₂ ∈ cong p K N, ∀ x, heckeFn p R S v i (part Sᶜ u₁ * x * part Sᶜ u₂) = heckeFn p R S v i x := by
  refine fun u hu u' hu' x => if_congr (and_congr_right' ⟨fun ⟨a, ha, b, hb, e⟩ => ?_, fun ⟨a, ha, b, hb, e⟩ => ?_⟩) rfl rfl
  · exact ⟨_, mul_mem (inv_mem hu) ha, _, mul_mem hb (inv_mem hu'),
      by simpa [mul_assoc] using eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq e)⟩
  · exact ⟨_, mul_mem hu ha, _, mul_mem hb hu', by simp [e, mul_assoc]⟩

theorem HeckeOperators.sum_left (y : Mat K N N) :
    ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), heckeFn p R S v i x.out⁻¹ * stdTest (x.out⁻¹.val * y) =
      ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), heckeFn p R S v i x.out * stdTest (yᵀ * x.out.val) := by
  refine finsum_eq_of_bijective (fun x => QuotientGroup.mk (contra x.out)) (Function.Involutive.bijective fun x => ?_) fun x => ?_
  · refine (apply_out (Φ := fun x : GA K N => (contra x : GA K N ⧸ (cong p K N).map (part Sᶜ))) ?_ _).trans (by simp [contra_eq])
    rintro _ ⟨u, m, rfl⟩ a
    rw [map_mul]
    exact QuotientGroup.mk_mul_of_mem _ ⟨_, contra_mem_cong m, ga_ext fun w => by by_cases h : w ∈ S <;> simp [h]⟩
  rw [apply_out (Φ := fun x => heckeFn p R S v i x * stdTest (yᵀ * x.val)), heckeFn_contra, ← std_transpose, transpose_mul]
  · rfl
  rintro _ ⟨u, m, rfl⟩ a
  rw [std_inv _ u m, ← heckeFn_inv 1 (one_mem _) u m a, map_one, one_mul]

variable (lev : IsLev p S) (hv : v ∉ S)
include lev hv
theorem heckeFn_supp (x : GA K N) (h : heckeFn p R S v i x ≠ 0) : part S x = 1 ∧ IsSUnit S (x.det / (unif v ^ i)⁻¹) := by
  obtain ⟨le, a, ha, b, hb, rfl⟩ := (ite_ne_right_iff.1 h).1
  rw [diag_unif_inv_eq_put_dia]
  refine ⟨by simp [part_singleAt₂, hv, part_part], fun w m => ?_⟩
  have := isSUnit_det_put_mul_unif_pow (S := S) (g := (completionValuationRing v).uniformiserDiagonal₃ N i) (i := i) (by rw [det_uniformiserDiagonal₂ le, map_pow, Dvr.unif, ← WithZero.exp_nsmul]; simp) w m
  simpa only [div_inv_eq_mul, map_mul, Units.val_mul, isSUnit_det S (part_mem_cong Sᶜ ha) w m, isSUnit_det S (part_mem_cong Sᶜ hb) w m,
    one_mul, mul_one] using this

theorem sum_heckeFn {f : GA K N → W} (hf : ∀ u ∈ cong p K N, ∀ a, f (a * part Sᶜ u) = f a) (a) :
    ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), heckeFn p R S v i x.out • f (a * x.out) = heckeP v i f a := by
  rw [(sph_of lev hv hf).heckeP R, hp_apply]
  obtain l | le := lt_or_ge N i
  · simp [gr_big l, heckeFn, l.not_ge]
  have o := apply_out (U := (cong p K N).map (part Sᶜ)) (Φ := fun x => f (a * x)) (by rintro _ ⟨u, m, rfl⟩ x; rw [← mul_assoc, hf u m])
  have := (isMax_lev lev hv).sum_orbit le fun x => ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2 : R) • f (a * x.out)
  simp only [o] at this
  rw [Finset.smul_sum, ← this]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_if, heckeFn, ite_smul, zero_smul]
  refine if_congr ?_ rfl rfl
  rw [diag_unif_inv_eq_put_dia]
  constructor
  · rintro ⟨-, u, hu, u', hu', e⟩
    rw [← QuotientGroup.out_eq' x, e, QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem _ hu')]
    exact ⟨⟨_, u, hu, rfl⟩, rfl⟩
  · rintro ⟨⟨_, u, hu, rfl⟩, rfl⟩
    obtain ⟨⟨_, u', hu', rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((cong p K N).map (part Sᶜ)) (part Sᶜ u * put v ((completionValuationRing v).uniformiserDiagonal₃ N i))
    exact ⟨le, u, hu, u', hu', e⟩

theorem HeckeOperators.sum_right (y : Mat K N N) : ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), heckeFn p R S v i x.out * stdTest (y * x.out.val) =
    (-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2 * (completionValuationRing v).cnt i (y.map (ev v)) * if ∀ w ≠ v, (completionValuationRing w).IsIntegralMatrix₁₅ (y.map (ev w)) then 1 else 0 := by
  have := sum_heckeFn (R := R) (i := i) lev hv (f := fun a => (stdTest (y * a.val) : R)) (std_inv y) 1
  rw [(sph_of lev hv (std_inv y)).heckeP R, hp_apply] at this
  simpa only [one_mul, smul_eq_mul, stdTest_mul_put, ← Finset.sum_mul, Finset.sum_boole, Dvr.cnt, mul_assoc] using this

theorem heckeFn_std (y : Mat K N N) :
    ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), heckeFn p R S v i x.out⁻¹ * stdTest (x.out⁻¹.val * y) =
      ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), heckeFn p R S v i x.out * stdTest (y * x.out.val) := by
  simp only [HeckeOperators.sum_left, HeckeOperators.sum_right lev hv, transpose_map, cnt_transpose, intg_transpose_iff]

theorem heckeFn_tamagawa (y : Mat K N N) :
    ∑ i ∈ Finset.range (N + 1), ∑ᶠ x : GA K N ⧸ (cong p K N).map (part Sᶜ), heckeFn p R S v i x.out⁻¹ * stdTest (x.out⁻¹.val * y) =
      if ArtinSoluble.Z.K.Ad.val v y.det = 1 then stdTest y else 0 := by
  have t := congrArg (Int.cast : ℤ → R) (tamagawa (D := completionValuationRing v) (y.map (ev v)))
  have s := stdTest_mul_put (R := R) (v := v) y 1
  have d : (completionValuationRing v).v (y.map (ev v)).det = ArtinSoluble.Z.K.Ad.val v y.det := by rw [valuationRing_valuation, ArtinSoluble.Z.K.Ad.val_eq, RingHom.map_det]; rfl
  simp only [map_one, Units.val_one, mul_one] at s
  push_cast [card_residueField_completionValuationRing] at t
  simp only [heckeFn_std lev hv, HeckeOperators.sum_right lev hv, ← Finset.sum_mul, t, s, d]
  by_cases h : ArtinSoluble.Z.K.Ad.val v y.det = 1 <;> simp [h]

end ArtinAllFields.Cx
