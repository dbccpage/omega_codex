import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Convergence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundarySize
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.MC.Val
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Function Filter Topology PowerSeries Bdry
variable (p : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R] [IsCNL R] [PComplete p R] [ι : Ints p R]

theorem norm_le (a : R) : ‖ι.e a‖ ≤ 1 :=
  let ⟨M, _, _, _, h⟩ := ι.point; le_of_pow_le_mul_pow (M := M) one_pos fun n => by simpa using h 0 (a ^ n)

theorem norm_lt {a : R} (m : a ∈ maximalIdeal R) : ‖ι.e a‖ < 1 := by
  obtain ⟨M, ρ, a, b, h⟩ := ι.point
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (squeeze_zero_norm (a := fun n => M * ρ ^ n) (fun n => by simpa using h n _ (Ideal.pow_mem_pow m n))
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul M))

variable (R) in
theorem exists_ext (m : ℕ) [NeZero m] : ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (_ : PComplete p O) (κ : Ints p O) (i : R →+* O),
    IsLocalHom i ∧ κ.e.comp i = ι.e ∧ ∃ z : O, IsPrimitiveRoot z m := by
  have := ι.inj.isDomain; have := ι.pid; have := ι.e.charZero
  obtain ⟨O, _, _, _, _, _, z⟩ : ∃ (O : Type) (_ : CommRing O) (_ : Algebra R O), IsDedekindDomain O ∧ Module.Finite R O ∧ Module.IsTorsionFree R O ∧
      ∃ z : O, IsPrimitiveRoot z m := by
    have h := IsCyclotomicExtension.zeta_spec m (FractionRing R) (CyclotomicField m (FractionRing R))
    have := IsCyclotomicExtension.finiteDimensional {m} (FractionRing R) (CyclotomicField m (FractionRing R))
    exact ⟨integralClosure R (CyclotomicField m (FractionRing R)), inferInstance, inferInstance, integralClosure.isDedekindDomain R (FractionRing R) _,
      IsIntegralClosure.finite R (FractionRing R) (CyclotomicField m (FractionRing R)) _, inferInstance,
      ⟨IsCyclotomicExtension.zeta m (FractionRing R) _, IsIntegral.of_pow (NeZero.pos m) (by rw [h.pow_eq_one]; exact isIntegral_one)⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  have fin : (algebraMap R O).Finite := RingHom.finite_algebraMap.2 ‹_›
  have := isCNL_of_finite_of_isDomain _ fin
  have rad := radical_map_maximalIdeal fin.to_isIntegral
  have l : IsLocalHom (algebraMap R O) := ((local_hom_TFAE (algebraMap R O)).out 1 3).2 (Ideal.le_radical.trans rad.le)
  obtain ⟨e, he⟩ : ∃ e : O →+* ℂ_[p], ∀ a, e (algebraMap R O a) = ι.e a := by
    let _ := ι.e.toAlgebra
    have : FaithfulSMul R ℂ_[p] := (faithfulSMul_iff_algebraMap_injective _ _).2 ι.inj
    exact ⟨(IsAlgClosed.lift (R := R)).toRingHom, AlgHom.commutes _⟩
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := O)
  have le (a) : ‖e a‖ ≤ 1 := le_of_pow_le_mul_pow (M := ∑ i, ‖e (s i)‖) one_pos fun k => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hs.ge (x := a ^ k) trivial)
    rw [← norm_pow, ← map_pow, ← hc, map_sum, one_pow, mul_one]
    exact norm_sum_le_of_le _ fun i _ => by rw [Algebra.smul_def, map_mul, he, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_le p _)
  refine ⟨O, _, ‹_›, .of_mem (maximalIdeal O) (by simpa using map_nonunit (algebraMap R O) _ (PComplete.mem_maximalIdeal p R)),
    { e, unr := (algebraMap R O).comp ι.unr, pid := inferInstance, e_unr a := (he _).trans (ι.e_unr a), point := isPoint_of_norm le fun a m => ?_, inj := ?_ },
    _, l, RingHom.ext he, z⟩
  · obtain ⟨k, h⟩ := rad.ge m
    rw [← Ideal.span_singleton_generator (maximalIdeal R), Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
    obtain ⟨b, h⟩ := h
    refine lt_of_pow_lt_pow_left₀ k zero_le_one ?_
    rw [← norm_pow, ← map_pow, h, map_mul, he, norm_mul, one_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (le b)).trans_lt (norm_lt p (Submodule.IsPrincipal.generator_mem _))
  · exact (RingHom.injective_iff_ker_eq_bot e).2 (CompatibilityTheory.Ideal.eq_bot_of_comap_eq_bot (R := R) (bot_unique fun a m => (map_eq_zero_iff _ ι.inj).1 ((he a).symm.trans m)))

variable (R) in
abbrev 𝔪 : Ideal R⟦X⟧ := (maximalIdeal R).map (PowerSeries.C (R := R))

variable (R) in
theorem exists_gen : ∃ π : R, π ≠ 0 ∧ ‖ι.e π‖ < 1 ∧ (∀ a ∈ maximalIdeal R, π ∣ a) ∧ ∀ k a, a ∈ 𝔪 R ^ k ↔ .C π ^ k ∣ a := by
  obtain ⟨π, (e : _ = Ideal.span _)⟩ := ι.pid.principal (maximalIdeal R)
  have := ι.e.charZero
  have d (a) (m : a ∈ maximalIdeal R) := Ideal.mem_span_singleton.1 (e.le m)
  exact ⟨π, ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero) (d _ (PComplete.mem_maximalIdeal p R)), norm_lt p (e.ge (Ideal.subset_span rfl)), d,
    fun k a => by rw [𝔪, e, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton]⟩

theorem C_dvd {a : R} {s : R⟦X⟧} : .C a ∣ s ↔ ∀ n, a ∣ s.coeff n :=
  ⟨by rintro ⟨t, rfl⟩; simp, fun h => by choose c e using h; exact ⟨.mk c, by ext; simp [e]⟩⟩

variable (R) in
include p in
theorem regular : Bdry.Regular (𝔪 R) X := ⟨fun k a h => by
  obtain ⟨π, -, -, -, e⟩ := exists_gen p R
  rw [e, ← map_pow, C_dvd] at h ⊢
  exact fun n => by simpa using h (n + 1)⟩

theorem exists_far : ∃ ζ : ℕ → ℂ_[p], (∀ n, IsPrimitiveRoot (ζ n) (p ^ (2 * n))) ∧ Tendsto (fun n => ‖ζ n - 1‖) atTop (𝓝[<] 1) := by
  choose ζ h using fun n => HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have e (n) := ArtinSoluble.L.Blk.StrictBoundaryNorm.norm_root (h (n + 1))
  have p1 := hp.out.one_lt
  have lt (n) : ‖ζ (n + 1) - 1‖ < 1 := lt_of_pow_lt_pow_left₀ _ zero_le_one ((e n).trans_lt (by rw [one_pow]; exact inv_lt_one_of_one_lt₀ (mod_cast p1)))
  refine ⟨_, fun n => h (2 * n), ((tendsto_add_atTop_iff_nat (f := fun n => ‖ζ n - 1‖) 1).1 (tendsto_nhdsWithin_iff.2
    ⟨tendsto_order.2 ⟨fun r k => ?_, fun r k => .of_forall fun n => (lt n).trans k⟩, .of_forall lt⟩)).comp (tendsto_id.const_mul_atTop' two_pos)⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (p : ℝ)⁻¹ by positivity) k
  filter_upwards [eventually_ge_atTop m] with n le
  exact lt_of_pow_lt_pow_left₀ m (norm_nonneg _) (hm.trans_le ((e n).ge.trans (pow_le_pow_of_le_one (norm_nonneg _) (lt n).le
    ((le.trans (Nat.lt_pow_self p1).le).trans (Nat.le_mul_of_pos_right _ (by omega))))))

variable {p}

def ser (t : ℂ_[p]) (s : R⟦X⟧) : ℂ_[p] := ∑' k, ι.e (s.coeff k) * t ^ k

variable (R) in
theorem exists_hom {t : ℂ_[p]} (h : ‖t‖ < 1) : ∃ f : R⟦X⟧ →+* ℂ_[p], ser t = f ∧ f X = t ∧ (∀ a, f (.C a) = ι.e a) ∧ ∀ {a b}, a ∣ b → ‖f b‖ ≤ ‖f a‖ := by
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

def Takes (t : ℕ → ℂ_[p]) (x : Bdry (𝔪 R) X) (v : ℕ → ℂ_[p]) : Prop := IsOver x ∧ ∀ᶠ n in atTop, val (ser (t n)) (t n) x = v n

variable {t : ℕ → ℂ_[p]} (far : Tendsto (fun n => ‖t n‖) atTop (𝓝[<] 1)) {x y : Bdry (𝔪 R) X}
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

theorem takes_prod {J : Type} {x : J → Bdry (𝔪 R) X} (h : ∀ j, IsOver (x j)) (s : Finset J) :
    Takes t (∏ j ∈ s, x j) fun n => ∏ j ∈ s, val (ser (t n)) (t n) (x j) := by
  have := regular p R
  induction s using Finset.cons_induction with
  | empty => exact ⟨⟨0, 0, over_one⟩, (conv R far 0).mono fun _ h => h.val_one⟩
  | cons j s n ih =>
    obtain ⟨c, hx, hy⟩ := ((h j).eventually.and ih.1.eventually).exists
    simp only [Finset.prod_cons]
    exact ⟨(h j).mul ih.1, by filter_upwards [ih.2, conv R far c] with n e cv; rw [cv.val_mul hx hy, e]⟩

end ArtinAllFields.EF.MC.Val
