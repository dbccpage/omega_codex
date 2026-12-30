import Gln.ArtinConjecture.GaloisFields.LFunctions.WickPairings.LineIntegral
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.TameData
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma tame_piece {n : ℕ} {a : B.P → ℂ} (h : Tame W c i n a) (lo hi : ℝ) : Tame W c i n (part lo hi a) := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := h
  refine ⟨m, s, d, u, fun k => J k ∩ Set.Ioc lo hi, hm,
    fun k => ⟨(hk k).1, (hk k).2.1, (hk k).2.2.1.inter Set.ordConnected_Ioc, (hk k).2.2.2⟩, ?_⟩
  funext p
  simp only [part, Set.mem_inter_iff, Set.mem_Ioc]
  split_ifs with hY <;> simp [hY]

lemma tame_off (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) {n : ℕ} {a : B.P → ℂ} (h : Tame W c i n a) (p : B.P) (hp : a p ≠ 0) :
    pl p ∉ W.S := by
  intro hS
  obtain ⟨m, s, d, u, J, -, hk, rfl⟩ := h
  refine hp (Finset.sum_eq_zero fun k _ => ?_)
  have hd : d k p = 0 := by
    have hb : pl (bar p) = pl p := ((hm B.toPlaces hW.pl).1 p).2.2.1
    rcases (hk k).2.2.2 with h | h | ⟨π, -, h⟩ <;> rw [h] <;> simp [TowerWithFamilies.φ, TowerWithFamilies.dat, st, off, hS, hb]
  split_ifs <;> simp [sh, hd]

lemma supp_part (lo hi : ℝ) (a : B.P → ℂ) : Supp lo hi (part lo hi a) := fun p hp => by
  by_contra h
  exact hp (if_neg h)

lemma supp_sh {lo hi : ℝ} {a : B.P → ℂ} (h : Supp lo hi a) (u : ℂ) : Supp lo hi (sh a u) :=
  fun p hp => h p (left_ne_zero_of_mul hp)

lemma small_part_of_normSq_le (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) {n : ℕ} {K Z : ℝ} {a : B.P → ℂ} (h : Tame W c i n a) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hhi : hi ≤ Z) (hK : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) (hs : Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    (h1 : nsq (sh a (W.ι i / 2 : ℝ)) ≤ W.𝓛 i) (h2 : nsq (part 0 Z a) ≤ W.𝓛 i) : Sm W c i K (part lo hi a) := by
  have hpos : ∀ p : B.P, (0 : ℝ) < nm p := fun p => lt_of_lt_of_le one_pos (one_le_placeNorm_cast hW.pl p)
  have le1 : ∀ p, ‖part lo hi a p‖ ≤ ‖part 0 Z a p‖ := fun p => by
    simp only [part]
    split_ifs with h h' <;> first | (simp; done) | exact absurd ⟨hpos p, h.2.trans hhi⟩ h'
  have le2 : ∀ p, ‖part lo hi a p‖ ≤ ‖a p‖ := fun p => by
    simp only [part]; split_ifs <;> simp
  have fZ : (Function.support (part 0 Z a)).Finite := ArtinGaloisProofs.A6Wick.fin_part hm hW.pl Z a
  refine ⟨fZ.subset fun p hp => ?_, fun p hp => tame_off hm hW h p ?_, fun p => (le2 p).trans (hK p), ?_, ?_⟩
  · exact norm_pos_iff.1 ((norm_pos_iff.2 hp).trans_le (le1 p))
  · exact norm_pos_iff.1 ((norm_pos_iff.2 hp).trans_le (le2 p))
  · refine le_trans (Summable.tsum_le_tsum (fun p => ?_) (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hs) hs) h1 <;>
    · simp only [sh, norm_mul]
      gcongr
      exact le2 p
  · refine le_trans (Summable.tsum_le_tsum (fun p => ?_)
      (summable_of_hasFiniteSupport (fZ.subset fun p hp => ?_)) (summable_of_hasFiniteSupport (fZ.subset fun p hp => ?_))) h2
    · exact pow_le_pow_left₀ (norm_nonneg _) (le1 p) 2
    · refine fun h0 => hp ?_
      have := le1 p
      rw [h0, norm_zero] at this
      simp [le_antisymm this (norm_nonneg _)]
    · exact fun h0 => hp (by simp [h0])

section long
variable {R : Type} [CommRing R]

def Big (x : ℝ) (Φ : MvPowerSeries B.P R) : Prop := ∀ μ, MvPowerSeries.coeff μ Φ ≠ 0 → x ≤ (len μ : ℝ)

lemma len_one_le (hB : B.toPlaces.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : (1 : ℝ) ≤ len μ := by
  unfold len Finsupp.prod
  push_cast
  exact Finset.one_le_prod₀ fun p _ => one_le_pow₀ (one_le_placeNorm_cast hB p)

lemma len_plus (μ ν : B.P →₀ ℕ) : len (μ + ν) = len μ * len ν :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

lemma Big.mul {x y : ℝ} (hy : 0 ≤ y) {Φ Ψ : MvPowerSeries B.P R} (h : Big x Φ) (h' : Big y Ψ) : Big (x * y) (Φ * Ψ) := by
  intro μ hμ
  rw [MvPowerSeries.coeff_mul] at hμ
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hq), len_plus, Nat.cast_mul]
  exact mul_le_mul (h _ (left_ne_zero_of_mul hne)) (h' _ (right_ne_zero_of_mul hne)) hy (Nat.cast_nonneg _)

lemma Big.one (hB : B.toPlaces.HasBoundedNormMultiplicity) (Φ : MvPowerSeries B.P R) : Big 1 Φ := fun μ _ => len_one_le hB μ

lemma Big.pow (hB : B.toPlaces.HasBoundedNormMultiplicity) {x : ℝ} (hx : 0 ≤ x) {Φ : MvPowerSeries B.P R} (h : Big x Φ) : ∀ r : ℕ, Big (x ^ r) (Φ ^ r)
  | 0 => by rw [pow_zero]; exact Big.one hB _
  | r + 1 => by rw [pow_succ, pow_succ]; exact (Big.pow hB hx h r).mul hx h

lemma big_lin [Algebra ℂ R] (Y : ℝ) (l : B.P → R) : Big Y (res (fun p => Y < (nm p : ℝ)) (lin l)) := by
  intro μ hμ
  change (if ∀ p ∈ μ.support, Y < (nm p : ℝ) then lin l μ else 0) ≠ 0 at hμ
  split_ifs at hμ with hQ
  · obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show lin l μ ≠ 0 from hμ)
    have e : μ = Finsupp.single p 1 := by by_contra e; exact hne (if_neg e)
    have := hQ p hp
    rw [e, len, Finsupp.prod_single_index (h := fun p k => nm p ^ k) (pow_zero _), pow_one]
    exact this.le
  · exact absurd rfl hμ
end long

theorem legSer_zero (h : W.Ax c) (he : Env W c i) (hN : 0 < W.N) {e₁ e₂ : ℝ} {r₁ r₂ k : ℕ} (hr : 2 * c.A < r₂)
    (a : B.P → ℂ) : cut (legSer W c i e₁ e₂ r₁ r₂ k) a (W.X i ^ (c.A - 1)) = 0 := by
  have hT : 1 ≤ W.T i := by linarith [he.hT]
  have hX : 1 ≤ W.X i := X_one (i := i) h
  have hB : Big (W.X i ^ (1 / 2 : ℝ)) _ := big_lin (W.X i ^ (1 / 2 : ℝ)) fun p (z : W.Pt i) => W.x i p z.2 - β W c i e₂ p z
  have hall : Big ((1 * 1) * (W.X i ^ (1 / 2 : ℝ)) ^ r₂ * 1) (legSer W c i e₁ e₂ r₁ r₂ k) :=
    (((Big.one h.pl _).mul zero_le_one (Big.one h.pl _)).mul (by positivity)
      (hB.pow h.pl (by positivity) r₂)).mul zero_le_one (Big.one h.pl _)
  refine finsum_eq_zero_of_forall_eq_zero fun μ => ?_
  by_cases hc : MvPowerSeries.coeff μ (legSer W c i e₁ e₂ r₁ r₂ k) = 0
  · rw [hc, smul_zero]
  have hl := hall μ hc
  have hp : (W.X i ^ (1 / 2 : ℝ)) ^ (2 * c.A + 1) ≤ (W.X i ^ (1 / 2 : ℝ)) ^ r₂ :=
    pow_le_pow_right₀ (Real.one_le_rpow hX (by norm_num)) hr
  have hXT : (3 : ℝ) ≤ W.X i ^ (1 / 2 : ℝ) := by
    have h1 : W.T i ≤ W.X i := by
      show W.T i ≤ W.T i ^ W.N
      exact le_self_pow₀ hT hN.ne'
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith [he.hT])
  have key : W.X i ^ (1 / 2 : ℝ) * W.X i ^ (c.A - 1) ≤ (len μ : ℝ) := by
    refine le_trans ?_ (le_trans hp (by simpa using hl))
    rw [← Real.rpow_natCast (W.X i ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by linarith), ← Real.rpow_natCast (W.X i) (c.A - 1),
      ← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hX ?_
    have : ((c.A - 1 : ℕ) : ℝ) ≤ c.A := by exact_mod_cast Nat.sub_le _ _
    push_cast; linarith
  have hY : 0 < W.X i ^ (c.A - 1) := by positivity
  have h3 : Real.exp 1 ≤ (len μ : ℝ) / W.X i ^ (c.A - 1) := by
    rw [le_div_iff₀ hY]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hY.le) key
  have h0 : η₀ (Real.log ((len μ : ℝ) / W.X i ^ (c.A - 1))) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := Real.log_le_log (Real.exp_pos _) h3
    rw [Real.log_exp] at this
    linarith
  rw [h0]; simp

end ArtinGaloisProofs.A6Legs
