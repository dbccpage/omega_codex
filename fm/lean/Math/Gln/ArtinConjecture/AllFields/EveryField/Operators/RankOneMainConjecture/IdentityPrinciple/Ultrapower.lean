import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Convergence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundarySize
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Integers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Rings
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneIdentityPrinciple
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Function Filter Topology PowerSeries Bdry
open Val (𝔪 C_dvd)

class Big (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsCNL R] where
  e : R →+* Ultra ℂ_[p]
  point : IsPoint e
  inj : Injective e
  pid : IsPrincipalIdealRing R

local instance instCharZeroUltraPadicComplex {p : ℕ} [Fact p.Prime] : CharZero (Ultra ℂ_[p]) := charZero_of_injective_algebraMap (algebraMap ℂ_[p] _).injective

variable (p : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R] [IsCNL R] [PComplete p R] [ι : Big p R]

theorem norm_le (a : R) : ‖ι.e a‖ ≤ 1 :=
  let ⟨M, _, _, _, h⟩ := ι.point; le_of_pow_le_mul_pow (M := M) one_pos fun n => by simpa using h 0 (a ^ n)

theorem norm_lt {a : R} (m : a ∈ maximalIdeal R) : ‖ι.e a‖ < 1 := by
  obtain ⟨M, ρ, a, b, h⟩ := ι.point
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (squeeze_zero_norm (a := fun n => M * ρ ^ n) (fun n => by simpa using h n _ (Ideal.pow_mem_pow m n))
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul M))

variable (R) in
theorem exists_gen : ∃ π : R, π ≠ 0 ∧ ‖ι.e π‖ < 1 ∧ (∀ a ∈ maximalIdeal R, π ∣ a) ∧ ∀ k a, a ∈ 𝔪 R ^ k ↔ .C π ^ k ∣ a := by
  obtain ⟨π, (e : _ = Ideal.span _)⟩ := ι.pid.principal (maximalIdeal R)
  have := ι.e.charZero
  have d (a) (m : a ∈ maximalIdeal R) := Ideal.mem_span_singleton.1 (e.le m)
  exact ⟨π, ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero) (d _ (PComplete.mem_maximalIdeal p R)), norm_lt p (e.ge (Ideal.subset_span rfl)), d,
    fun k a => by rw [𝔪, e, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton]⟩

variable (R) in
include p in
theorem regular : Bdry.Regular (𝔪 R) X := ⟨fun k a h => by
  obtain ⟨π, -, -, -, e⟩ := exists_gen p R
  rw [e, ← map_pow, C_dvd] at h ⊢
  exact fun n => by simpa using h (n + 1)⟩

variable {p}

def ser (t : Ultra ℂ_[p]) (s : R⟦X⟧) : Ultra ℂ_[p] := ∑' k, ι.e (s.coeff k) * t ^ k

variable (R) in
theorem exists_hom {t : Ultra ℂ_[p]} (h : ‖t‖ < 1) : ∃ f : R⟦X⟧ →+* Ultra ℂ_[p], ser t = f ∧ f X = t ∧ (∀ a, f (.C a) = ι.e a) ∧ ∀ {a b}, a ∣ b → ‖f b‖ ≤ ‖f a‖ := by
  have le (a k) : ‖ι.e a * t ^ k‖ ≤ ‖t‖ ^ k := by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_le p a)
  have su (s : R⟦X⟧) := (summable_geometric_of_lt_one (norm_nonneg _) h).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => le (s.coeff k) k
  have c (a : R) : ser t (.C a) = ι.e a := by simp [ser, coeff_C, apply_ite ι.e]
  refine ⟨.mk' ⟨⟨ser t, by simpa using c 1⟩, fun a b => ?_⟩ fun a b => ?_, rfl, show ser t X = t by simp [ser, coeff_X], c, ?_⟩
  · refine (tsum_congr fun n => ?_).trans (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (su a) (su b)).symm
    rw [coeff_mul, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [← show i.1 + i.2 = n by simpa using m, map_mul]; ring
  · exact (tsum_congr fun n => by simp [add_mul]).trans ((su a).of_norm.tsum_add (su b).of_norm)
  · rintro a _ ⟨b, rfl⟩
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (le _ k).trans (pow_le_one₀ (norm_nonneg _) h.le))

def Takes (t : ℕ → Ultra ℂ_[p]) (x : Bdry (𝔪 R) X) (v : ℕ → Ultra ℂ_[p]) : Prop := IsOver x ∧ ∀ᶠ n in atTop, val (ser (t n)) (t n) x = v n

variable {t : ℕ → Ultra ℂ_[p]} (far : Tendsto (fun n => ‖t n‖) atTop (𝓝[<] 1)) {x y : Bdry (𝔪 R) X}
include far

theorem near {r : ℝ} (h : r < 1) (c : ℕ) : ∀ᶠ n in atTop, ‖t n‖ < 1 ∧ r < ‖t n‖ ^ c :=
  have k := tendsto_nhdsWithin_iff.1 far; k.2.and ((k.1.pow c).eventually_const_lt (by simpa))

variable (R) in
theorem conv (c : ℕ) : ∀ᶠ n in atTop, Conv (𝔪 R) X c (ser (t n)) (t n) := by
  obtain ⟨π, -, lt, -, e⟩ := exists_gen p R
  filter_upwards [near far lt c, near far one_pos 1] with n ⟨a, b⟩ ⟨_, pos⟩
  obtain ⟨f, hf, fX, fC, le⟩ := exists_hom R a
  rw [hf]
  exact ⟨⟨f, rfl⟩, fX, by simpa using pos, a, 1, _, norm_nonneg _, b, fun k a m => by simpa [fC] using le ((e k a).1 m)⟩

theorem eq_zero (h : Takes t x fun _ => 0) : x = 0 := by
  obtain ⟨⟨c, m, b, hb⟩, h⟩ := h
  have := regular p R
  obtain ⟨π, ne, lt, dv, e⟩ := exists_gen p R
  have const {s : R⟦X⟧} {c} (h : ∀ᶠ n in atTop, ‖ser (t n) (X ^ c * s)‖ ≤ ‖ι.e π‖) : π ∣ constantCoeff s := dv _ fun u => by
    obtain ⟨n, h, a, b⟩ := (h.and (near far lt c)).exists
    obtain ⟨f, hf, fX, -, le⟩ := exists_hom R a
    exact b.not_ge (by simpa [fX] using (le ((isUnit_iff_constantCoeff.2 u).mul_right_dvd.2 (dvd_refl (X ^ c)))).trans (hf ▸ h))
  have all (k) {s : R⟦X⟧} (c) (h : ∀ᶠ n in atTop, ‖ser (t n) (X ^ c * s)‖ ≤ ‖ι.e π‖) : π ∣ s.coeff k := by
    induction k generalizing s c with
    | zero => simpa using const h
    | succ k ih =>
      refine (ih (c + 1) ?_).trans (coeff_mk k fun k => s.coeff (k + 1)).dvd
      filter_upwards [h, near far lt c] with n hn a
      obtain ⟨f, hf, -, fC, le⟩ := exists_hom R a.1
      rw [pow_succ, mul_assoc, ← sub_const_eq_X_mul_shift, sub_eq_add_neg, mul_add, hf, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf ▸ hn) (fC π ▸ le ((map_dvd PowerSeries.C (const h)).neg_right.mul_left _)))
  refine IsHausdorff.haus' (I := ideal (𝔪 R) X) x fun K => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  induction K with
  | zero => simp
  | succ K ih =>
    have sub := hb.sub_term_mem K
    obtain ⟨s, hs⟩ := (e _ _).1 (term_mem_iff.1 ((Submodule.sub_mem_iff_right _ ih).1 (Ideal.pow_le_pow_right K.le_succ sub)))
    refine (Submodule.sub_mem_iff_left _ (term_mem_iff.2 ?_)).1 sub
    rw [e, hs, pow_succ]
    refine mul_dvd_mul_left _ (C_dvd.2 fun k => all k c ?_)
    filter_upwards [h, conv R far c, near far lt c] with n z cv ⟨a, big⟩
    have tail := (hasSum_nat_add_iff' (K + 1)).2 (cv.hasSum hb)
    obtain ⟨f, hf, fX, fC, le⟩ := exists_hom R a
    rw [z, zero_sub, ← Finset.sum_congr rfl fun i h => cv.term_eq (b i) (show c * i + m ≤ c * K + m by gcongr; exact Finset.mem_range_succ_iff.1 h),
      ← Finset.smul_sum, hf, ← map_sum, hs] at tail
    have pos := cv.pos
    have r0 : 0 < ‖ι.e π‖ := norm_pos_iff.2 ((map_ne_zero_iff _ ι.inj).2 ne)
    have := (congrArg norm tail.tsum_eq).ge.trans (IsUltrametricDist.norm_tsum_le_of_forall_le (C := (‖t n‖ ^ m)⁻¹ * (‖ι.e π‖ / ‖t n‖ ^ c) ^ (K + 1)) fun i => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ big.le (by positivity)) (Nat.le_add_left _ i)) (by positivity))
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left (le ((e _ _).1 (hb.mem _))) (norm_nonneg _)).trans_eq ?_
      simp only [norm_inv, norm_pow, map_pow, fC]; ring)
    simp only [hf, norm_neg, norm_smul, norm_inv, norm_pow, map_pow, fC, fX, map_mul, norm_mul] at this ⊢
    rw [← le_div_iff₀' (by positivity), ← mul_le_mul_iff_right₀ (show 0 < (‖t n‖ ^ (c * K + m))⁻¹ * ‖ι.e π‖ ^ K by positivity), mul_assoc]
    exact this.trans_eq (by ring)

theorem Takes.ext {u v} (a : Takes t x u) (b : Takes t y v) (h : ∀ᶠ n in atTop, u n = v n) : x = y := by
  have := regular p R
  obtain ⟨c, hx, hy⟩ := (a.1.eventually.and b.1.eventually).exists
  refine sub_eq_zero.1 (eq_zero far ⟨a.1.sub b.1, ?_⟩)
  filter_upwards [a.2, b.2, h, conv R far c] with n a b h cv
  rw [cv.val_sub hx hy, a, b, h, sub_self]

theorem Takes.smul {v} (a : Takes t x v) (s : R⟦X⟧) : Takes t (algebraMap R⟦X⟧ _ s * x) fun n => ser (t n) s * v n := by
  have := regular p R
  obtain ⟨c, h⟩ := a.1.eventually.exists
  refine ⟨(h.smul s).isOver, ?_⟩
  filter_upwards [a.2, conv R far c] with n a cv
  rw [cv.val_mul (over_algebraMap (m := 0) s) h, a, cv.val_algebraMap]

omit far
variable {O : Type} [CommRing O] [IsCNL O] [PComplete p O]

theorem hasExp_map {A B : Type} [CommRing A] [CommRing B] {I I' T T'} {f : A →+* B} {F : Bdry I T →+* Bdry I' T'} (e : Extends F f) (t : f T = T') {c m x b} (h : HasExp c m x b) :
    HasExp c m (F x) fun k => f (b k) := by
  have : F (inv I T) = inv I' T' := (isUnit_T I' T').mul_left_cancel (by
    simpa only [pow_one, map_mul, e.eq, t] using ((congrArg F (pow_mul_inv_pow 1)).trans F.map_one).trans (pow_mul_inv_pow 1).symm)
  exact ⟨fun k => Ideal.le_comap_pow f k (Ideal.pow_right_mono e.le k (h.mem k)), fun K => by simpa only [map_sub, map_sum, map_mul, map_pow, this, e.eq] using e.mem_pow (h.sub_mem K)⟩

theorem point_ser {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (f : O⟦X⟧ →+* K) (le : ∀ {a b}, a ∣ b → ‖f b‖ ≤ ‖f a‖) (x : ‖f X‖ < 1)
    (c : ∀ a ∈ maximalIdeal O, ‖f (.C a)‖ < 1) : IsPoint f := isPoint_of_norm (fun a => by simpa using le (one_dvd a)) fun s m => by
  rw [eq_X_mul_shift_add_const s, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((le (dvd_mul_right ..)).trans_lt x) (c _ (mt isUnit_iff_constantCoeff.2 m)))

theorem exists_lift {e : O →+* Ultra ℂ_[p]} (lt : ∀ a ∈ maximalIdeal O, ‖e a‖ < 1) (h : ∀ a, ∃ b, ι.e b = e a) : ∃ f : O →+* R, IsLocalHom f ∧ ∀ a, ι.e (f a) = e a := by
  choose f h using h
  refine ⟨.mk' ⟨⟨f, ι.inj (by simp [h])⟩, fun a b => ι.inj (by simp [h])⟩ fun a b => ι.inj (by simp [h]), ⟨fun a u => by_contra fun m => ?_⟩, h⟩
  obtain ⟨b, (k : f a * b = 1)⟩ := u.exists_right_inv
  exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (lt a m) (norm_le p b)).ne (by rw [← h, ← norm_mul, ← map_mul, k, map_one, norm_one])

variable [κ : Ints p O]

variable (p O) in
theorem exists_dv_range : ∃ π, Fam.IsClosedDiscreteValuationRing κ.e.range π := by
  obtain ⟨π, ne, lt, dv, -⟩ := Val.exists_gen p O
  have := Ints.isDomain p O; have := Ints.isDiscreteValuationRing_integers₂ p O
  have ne' := (map_ne_zero_iff _ κ.inj).2 ne
  have md {k : ℕ} {a b : O} : a ≡ b [SMOD maximalIdeal O ^ k • (⊤ : Ideal O)] ↔ dist (κ.e a) (κ.e b) ≤ ‖κ.e π‖ ^ k := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, show maximalIdeal O = Ideal.span {π} from le_antisymm (fun a m => Ideal.mem_span_singleton.2 (dv a m))
      ((Ideal.span_singleton_le_iff_mem _).2 (Ints.norm_lt_iff.1 lt)), Ideal.span_singleton_pow, Ideal.mem_span_singleton, dist_eq_norm, ← map_sub]
    generalize a - b = c
    refine ⟨by rintro ⟨d, rfl⟩; simpa using mul_le_of_le_one_right (norm_nonneg (κ.e π ^ k)) (Val.norm_le p d), fun h => ?_⟩
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      obtain ⟨d, rfl⟩ := dv c (Ints.norm_lt_iff.1 (h.trans_lt (pow_lt_one₀ (norm_nonneg _) lt k.succ_ne_zero)))
      rw [pow_succ'] at h ⊢
      rw [map_mul, norm_mul] at h
      exact mul_dvd_mul_left _ (ih _ (le_of_mul_le_mul_left h (norm_pos_iff.2 ne')))
  refine ⟨κ.e π, ⟨π, rfl⟩, ne', lt, by rintro _ ⟨a, rfl⟩; exact Val.norm_le p a, isClosed_of_closure_subset fun z m => ?_, ?_⟩
  · choose a h using fun k : ℕ => (Metric.mem_closure_range_iff (e := κ.e)).1 m _ (pow_pos (norm_pos_iff.2 ne') k)
    obtain ⟨b, l⟩ := IsPrecomplete.prec' (I := maximalIdeal O) a fun {m n} le => md.2 ((IsUltrametricDist.dist_triangle_max _ z _).trans
      (max_le ((dist_comm ..).trans_le (h m).le) ((h n).le.trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le le))))
    exact ⟨b, (dist_le_zero.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt) fun k =>
      (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le (h k).le (md.1 (l k))))).symm⟩
  rintro _ ⟨a, rfl⟩
  by_cases u : IsUnit a
  · exact u.exists_right_inv.elim fun b e => ⟨_, ⟨b, rfl⟩, .inr (by rw [← map_mul, e, map_one])⟩
  · exact (dv a u).elim fun b e => ⟨_, ⟨b, rfl⟩, .inl (by rw [← map_mul, e])⟩

variable (p O) in
theorem exists_big : ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : PComplete p R) (ι : Big p R), ∀ z, (∃ r, ι.e r = z) ↔ ∃ a : ℕ → ℂ_[p], (∀ m, a m ∈ κ.e.range) ∧ Ultra.HasLim a z := by
  obtain ⟨π, d⟩ := exists_dv_range p O
  generalize κ.e.range = V at d
  obtain ⟨W, h⟩ : ∃ W : Subring (Ultra ℂ_[p]), ∀ z, z ∈ W ↔ ∃ a : ℕ → ℂ_[p], (∀ m, a m ∈ V) ∧ Ultra.HasLim a z :=
    ⟨{ carrier := {z | ∃ a : ℕ → ℂ_[p], (∀ m, a m ∈ V) ∧ Ultra.HasLim a z}
       mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, fun m => mul_mem (a m) (c m), b.mul d⟩
       add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, fun m => add_mem (a m) (c m), b.add d⟩
       one_mem' := ⟨_, fun _ => one_mem V, by simpa using Ultra.HasLim.const (1 : ℂ_[p])⟩
       zero_mem' := ⟨_, fun _ => zero_mem V, by simpa using Ultra.HasLim.const (0 : ℂ_[p])⟩
       neg_mem' := fun ⟨_, a, b⟩ => ⟨_, fun m => neg_mem (a m), b.neg⟩ }, fun _ => .rfl⟩
  replace d := d.ultra h
  have := d.isDiscreteValuationRing₂; have := d.complete
  have : IsCNL W := {}
  exact ⟨W, _, this, .of_mem (J := maximalIdeal _) (d.nonunit (a := p) (by simpa using (norm_algebraMap' (Ultra ℂ_[p]) (p : ℂ_[p])).trans_lt Ints.norm_p)),
    ⟨W.subtype, d.point, Subtype.val_injective, inferInstance⟩, fun z => Iff.trans ⟨fun ⟨r, e⟩ => e ▸ r.2, fun m => ⟨⟨z, m⟩, rfl⟩⟩ (h z)⟩

variable {f : O →+* R} (he : ∀ a, ι.e (f a) = algebraMap ℂ_[p] _ (κ.e a))
include he

theorem ser_map (t : ℂ_[p]) (s : O⟦X⟧) : ser (algebraMap _ (Ultra ℂ_[p]) t) (s.map f) = algebraMap _ _ (Val.ser t s) := by
  rw [Val.ser, (algebraMap_isometry ℂ_[p] (Ultra ℂ_[p])).isClosedEmbedding.map_tsum]; simp [ser, he]

theorem eq_mul [IsLocalHom f] {t : ℕ → ℂ_[p]} (far : Tendsto (fun n => ‖t n‖) atTop (𝓝[<] 1)) {x y : Bdry (𝔪 O) X} (ox : IsOver x) (oy : IsOver y) (s : R⟦X⟧)
    (h : ∀ᶠ n in atTop, algebraMap ℂ_[p] _ (val (Val.ser (t n)) (t n) x) = ser (algebraMap _ (Ultra ℂ_[p]) (t n)) s * algebraMap ℂ_[p] _ (val (Val.ser (t n)) (t n) y)) :
    𝕆.map f x = 𝕆.of R s * 𝕆.map f y := by
  have far' : Tendsto (fun n => ‖algebraMap _ (Ultra ℂ_[p]) (t n)‖) atTop (𝓝[<] 1) := by simpa only [norm_algebraMap'] using far
  have := regular p R; have := Val.regular p O
  suffices ∀ F : Bdry (𝔪 O) X →+* Bdry (𝔪 R) X, Extends F (PowerSeries.map f) → F x = algebraMap R⟦X⟧ _ s * F y from
    this (𝕆.map f) ⟨𝕆.map_of f, Ideal.map_le_of_le_comap fun a m => by simpa using Ideal.mem_map_of_mem (PowerSeries.C (R := R)) (map_nonunit f a m)⟩
  intro F e
  have key {x} : IsOver x → Takes (fun n => algebraMap _ (Ultra ℂ_[p]) (t n)) (F x) fun n => algebraMap ℂ_[p] _ (val (Val.ser (t n)) (t n) x) := fun ⟨c, m, b, hb⟩ => by
    have hb' := hasExp_map e (map_X f) hb
    refine ⟨⟨c, m, _, hb'⟩, ?_⟩
    filter_upwards [conv R far' c, Val.conv O far c] with n u v
    exact (u.hasSum hb').unique (by simpa [comp_def, ser_map he] using (v.hasSum hb).map _ (continuous_algebraMap ℂ_[p] (Ultra ℂ_[p])))
  exact (key ox).ext far' ((key oy).smul far' s) h

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneIdentityPrinciple
