import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.ArtinSchreier
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Part02
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.LevelCardinality
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemNormalization
open HE TestFunctionFixedPoints ComplexPowerSumRoots ArtinSchreierMonodromy
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K}
theorem geo_symm {R R' : Sys C l S} (h : R.GeoEq R') : R'.GeoEq R := fun g hg g' e => (h g' (by show g'.1 ∈ barPart C.p ⊤; rw [← e]; exact hg) g e.symm).symm
theorem th_add (a b : ℕ) (z : ClosureCoordinateTuple C) : th C a (th C b z) = th C (a + b) z := by
  ext i; simp only [th]; rw [← pow_mul, ← pow_add]; congr 2; ring
theorem th_zero (z : ClosureCoordinateTuple C) : th C 0 z = z := by ext i; simp [th]
theorem th_mem (hA : PointsAndPlaces l ka C S) {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) (b : ℕ) : th C b z ∈ RationalChartPoints C S n := by
  induction b with
  | zero => rwa [th_zero]
  | succ b ih => rw [add_comm, ← th_add]; exact ((hA.1 n hn).2 _ ih).1
theorem ev_per (hA : PointsAndPlaces l ka C S) (R : Sys C l S) {n} (hn : 1 ≤ n) (hd : R.c ∣ n) {z} (hz : z ∈ RationalChartPoints C S n) (a k : ℕ) : R.ev n (th C (R.c * k + a) z) = R.ev n (th C a z) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← ih, ← (((hA.2.2.2.2 R).1 n hn _ (th_mem hA hn hz (R.c * k + a))).1 hd).2.2.1, th_add]; congr 2; ring
theorem ev_zero' (R : Sys C l S) (z) : R.ev 0 z = 0 := dif_neg fun ⟨_, _, _, h⟩ => by simpa using h.1
def ConstantFieldCardinality₂ (C : CoordinateChart K) (n : ℕ) : ℝ := (C.p ^ (C.f * n) : ℕ)
def ip (io : PadicAlgCl l →+* ℂ) (R R' : Sys C l S) (n : ℕ) : ℂ := (∑ᶠ z ∈ RationalChartPoints C S n, io (R.tr n z) * (starRingEnd ℂ) (io (R'.tr n z))) / ConstantFieldCardinality₂ C n
variable (hO : OrthogonalityOnCurve) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
include h
theorem tendsto_constantFieldCardinality_atTop {c : ℕ} (hc : 1 ≤ c) : Tendsto (fun n => ConstantFieldCardinality₂ C (c * (n + 1))) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt h.1.one_lt).comp
    (((tendsto_add_atTop_nat 1).const_mul_atTop' hc).const_mul_atTop' (f_pos h)))
include hO hl
theorem orth {N : ℕ} (R : Fin N → Sys C l S) (hR : IsSimplePureDistinctList R) (io) (i j) {c : ℕ} (hc : 1 ≤ c) (hi : (R i).c ∣ c) (hj : (R j).c ∣ c) :
    Tendsto (fun n => ip io (R i) (R j) (c * (n + 1))) atTop (𝓝 (if i = j then 1 else 0)) := by
  obtain ⟨B, de, hde, H⟩ := hO l ka K C S N R io h hl hR
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using ((tendsto_rpow_neg_atTop hde).comp (tendsto_constantFieldCardinality_atTop h hc)).const_mul B)
  have hQ : 0 < ConstantFieldCardinality₂ C (c * (n + 1)) := Nat.cast_pos.2 (pow_pos h.1.pos _)
  have := H _ (Nat.mul_pos hc n.succ_pos) i j (hi.mul_right _) (hj.mul_right _)
  change _ ≤ B * ConstantFieldCardinality₂ C (c * (n + 1)) ^ _ at this
  rw [sub_eq_add_neg 1, Real.rpow_add hQ, Real.rpow_one, mul_left_comm B, ← div_le_iff₀' hQ] at this
  refine le_of_eq_of_le ?_ this
  rw [← Real.norm_of_nonneg hQ.le, ← Complex.norm_real, ← norm_div, sub_div, ip]
  congr 2
  split_ifs
  · exact (div_self (by exact_mod_cast (pow_pos h.1.pos _).ne')).symm
  · simp
theorem tendsto_inner_self_one_of_simple_pure {R : Sys C l S} (hR : R.Simple ∧ R.Pure) (io) {c : ℕ} (hc : 1 ≤ c) (hi : R.c ∣ c) : Tendsto (fun n => ip io R R (c * (n + 1))) atTop (𝓝 1) := by
  simpa using orth hO h hl (fun _ : Fin 1 => R) ⟨fun _ => hR, fun _ _ _ => Subsingleton.elim _ _⟩ io 0 0 hc hi hi
theorem tendsto_inner_zero_of_not_geoEq {R R' : Sys C l S} (hR : R.Simple ∧ R.Pure) (hR' : R'.Simple ∧ R'.Pure) (hn : ¬ R.GeoEq R') (io) {c : ℕ} (hc : 1 ≤ c) (hi : R.c ∣ c) (hj : R'.c ∣ c) :
    Tendsto (fun n => ip io R R' (c * (n + 1))) atTop (𝓝 0) := by
  simpa using orth hO h hl ![R, R'] ⟨Fin.forall_fin_two.2 ⟨hR, hR'⟩, Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun e => (hn e).elim⟩,
    Fin.forall_fin_two.2 ⟨fun e => (hn (geo_symm e)).elim, fun _ => rfl⟩⟩⟩ io 0 1 hc hi hj
theorem of_geo (hM : Mrg l C S) {R R' : Sys C l S} (hR : R.Simple ∧ R.Pure) (hR' : R'.Simple ∧ R'.Pure) (hg : R.GeoEq R') :
    ∃ κ : PadicAlgCl l, (∀ io : PadicAlgCl l →+* ℂ, ‖io κ‖ = 1) ∧ ∀ n, 1 ≤ n → R.c ∣ n → R'.c ∣ n → ∀ z ∈ RationalChartPoints C S n, R.ev n z = (R'.ev n z).map (κ ^ n * ·) := by
  obtain ⟨κ, H⟩ := hM.2.1 R R' hR.1 hR'.1 hg
  refine ⟨κ, fun io => ?_, H⟩
  have hc := Nat.mul_pos R.hc R'.hc
  obtain ⟨n, hn⟩ := ((tendsto_inner_self_one_of_simple_pure hO h hl hR io hc (dvd_mul_right _ _)).eventually_ne one_ne_zero).exists
  obtain ⟨z, hz, h0⟩ := exists_ne_zero_of_finsum_mem_ne_zero (div_ne_zero_iff.1 hn).1
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := R.ev (R.c * R'.c * (n + 1)) z) fun e => h0 (by simp [Sys.tr, e])
  have h1 := hR.2 io _ z hz a ha
  rw [H _ (Nat.mul_pos hc n.succ_pos) ((dvd_mul_right _ _).mul_right _) ((dvd_mul_left _ _).mul_right _) z hz] at ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  rw [map_mul, norm_mul, hR'.2 io _ z hz b hb, mul_one, map_pow, norm_pow] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_pos hc n.succ_pos).ne').1 h1
omit hO h hl
def ConjugatesAgreeUpToTwist (T T' : Sys C l S) (a b : ℕ) : Prop := ∃ (m : ℕ) (κ : PadicAlgCl l), 1 ≤ m ∧ (∀ io : PadicAlgCl l →+* ℂ, ‖io κ‖ = 1) ∧
  ∀ n, 1 ≤ n → m ∣ n → ∀ z ∈ RationalChartPoints C S n, T.ev n (th C a z) = (T'.ev n (th C b z)).map (κ ^ n * ·)
theorem ConjugatesAgreeUpToTwist.symm {T T' : Sys C l S} {a b} (h : ConjugatesAgreeUpToTwist T T' a b) : ConjugatesAgreeUpToTwist T' T b a := by
  obtain ⟨m, κ, h1, h2, h3⟩ := h
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  have : κ ≠ 0 := by rintro rfl; simpa using h2 io
  exact ⟨m, κ⁻¹, h1, fun io => by simp [h2], fun n hn hd z hz => by simp [h3 n hn hd z hz, this]⟩
theorem ConjugatesAgreeUpToTwist.trans {T T' T'' : Sys C l S} {a b c} (h : ConjugatesAgreeUpToTwist T T' a b) (h' : ConjugatesAgreeUpToTwist T' T'' b c) : ConjugatesAgreeUpToTwist T T'' a c := by
  obtain ⟨m, κ, h1, h2, h3⟩ := h
  obtain ⟨m', κ', k1, k2, k3⟩ := h'
  exact ⟨m * m', κ * κ', Nat.mul_pos h1 k1, fun io => by simp [h2, k2], fun n hn hd z hz => by
    simp [h3 n hn ((dvd_mul_right _ _).trans hd) z hz, k3 n hn ((dvd_mul_left _ _).trans hd) z hz, mul_pow, mul_assoc]⟩
theorem ConjugatesAgreeUpToTwist.shift (hA : PointsAndPlaces l ka C S) {T T' : Sys C l S} {a b} (h : ConjugatesAgreeUpToTwist T T' a b) (k : ℕ) : ConjugatesAgreeUpToTwist T T' (a + k) (b + k) := by
  obtain ⟨m, κ, h1, h2, h3⟩ := h
  exact ⟨m, κ, h1, h2, fun n hn hd z hz => by rw [← th_add, ← th_add]; exact h3 n hn hd _ (th_mem hA hn hz k)⟩
theorem ConjugatesAgreeUpToTwist.per (hA : PointsAndPlaces l ka C S) (T : Sys C l S) {a b : ℕ} (h : a ≡ b [MOD T.c]) : ConjugatesAgreeUpToTwist T T a b :=
  ⟨T.c, 1, T.hc, by simp, fun n hn hd z hz => by
    rw [← Nat.div_add_mod a T.c, ← Nat.div_add_mod b T.c, ev_per hA T hn hd hz, ev_per hA T hn hd hz, h]; simp⟩
def IsConjugateSystem (X T : Sys C l S) (a : ℕ) : Prop := (X.Simple ∧ X.Pure) ∧ X.c = T.c ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, X.ev n z = T.ev n (th C a z)
include h hl
theorem exists_conjugate_system (hX : ConjugateInductionRestriction) (hA : PointsAndPlaces l ka C S) {T : Sys C l S} (hT : T.Simple ∧ T.Pure) (a : ℕ) : ∃ X, IsConjugateSystem X T a := by
  induction a with
  | zero => exact ⟨T, hT, rfl, fun n _ z _ => by rw [th_zero]⟩
  | succ a ih =>
    obtain ⟨X, h1, h2, h3⟩ := ih
    obtain ⟨Y, y1, -, y2, y3⟩ := (hX l ka K C S h hl X).1
    refine ⟨Y, ⟨y2 h1.1, fun io n z hz x hx => ?_⟩, y1.trans h2, fun n hn z hz => by rw [y3 n hn z hz, h3 n hn _ (th_mem hA hn hz 1), th_add]⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ev_zero'] at hx
    · exact h1.2 io n _ (th_mem hA hn hz 1) x (y3 n hn z hz ▸ hx)
include hO
theorem geo_iff (hM : Mrg l C S) {X Y T T' : Sys C l S} {a b} (hX : IsConjugateSystem X T a) (hY : IsConjugateSystem Y T' b) : X.GeoEq Y ↔ ConjugatesAgreeUpToTwist T T' a b := by
  constructor
  · intro hg
    obtain ⟨κ, h1, h2⟩ := of_geo hO h hl hM hX.1 hY.1 hg
    exact ⟨X.c * Y.c, κ, Nat.mul_pos X.hc Y.hc, h1, fun n hn hd z hz => by
      rw [← hX.2.2 n hn z hz, ← hY.2.2 n hn z hz, h2 n hn ((dvd_mul_right _ _).trans hd) ((dvd_mul_left _ _).trans hd) z hz]⟩
  · rintro ⟨m, κ, h1, h2, h3⟩
    by_contra hn
    obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
    have hc := Nat.mul_pos (Nat.mul_pos X.hc Y.hc) h1
    have a0 := (tendsto_inner_zero_of_not_geoEq hO h hl hX.1 hY.1 hn io hc ((dvd_mul_right _ _).mul_right _) ((dvd_mul_left _ _).mul_right _)).norm
    have a1 := (tendsto_inner_self_one_of_simple_pure hO h hl hY.1 io hc ((dvd_mul_left _ _).mul_right _)).norm
    have := tendsto_nhds_unique a0 (a1.congr fun n => by
      have hp := Nat.mul_pos hc n.succ_pos
      rw [← one_mul ‖ip io Y Y _‖, ← one_pow (X.c * Y.c * m * (n + 1)), ← h2 io, ← norm_pow, ← norm_mul, ip, ip, ← mul_div_assoc, mul_finsum_mem]
      congr 2
      refine finsum_mem_congr rfl fun z hz => ?_
      rw [Sys.tr, Sys.tr, hX.2.2 _ hp z hz, h3 _ hp ((dvd_mul_left _ _).mul_right _) z hz, ← hY.2.2 _ hp z hz, Multiset.sum_map_mul_left]
      simp [mul_assoc])
    simp at this

theorem norm (hD : EquidistributionDescent) (hX : ConjugateInductionRestriction) (hA : PointsAndPlaces l ka C S) (hM : Mrg l C S) {N : ℕ} (R : Fin N → Sys C l S) (hR : IsSimplePureDistinctList R) :
    ∃ (N' : ℕ) (o : Fin N → Fin N') (T : Fin N' → Sys C l S) (X : (i : Fin N') × Fin (T i).c → Sys C l S), Function.Surjective o ∧ (∀ i i', (R i).c = 1 → o i = o i' → i = i') ∧
      (∀ i, IsConjugateSystem (X i) (T i.1) i.2) ∧ (∀ i j, (X i).GeoEq (X j) → i = j) ∧ ∀ i, (T (o i)).c ∣ (R i).c ∧ ∃ (κ : PadicAlgCl l) (b : ℕ), (∀ io : PadicAlgCl l →+* ℂ, ‖io κ‖ = 1) ∧
        ∀ n, 1 ≤ n → (R i).c ∣ n → ∀ z ∈ RationalChartPoints C S n, (R i).tr n z = κ ^ n * (T (o i)).tr n (th C b z) := by
  choose T t1 t2 t3 t4 t5 t6 using fun i => hD l ka K C S (R i) h hl (hR.1 i).1
  have hT : ∀ i, (T i).Simple ∧ (T i).Pure := fun i => ⟨t1 i, t2 i (hR.1 i).2⟩
  choose X hX using fun i a => exists_conjugate_system h hl hX hA (hT i) a
  have c0 : ∀ {T : Sys C l S}, T.Simple ∧ T.Pure → IsConjugateSystem T T 0 := fun hT => ⟨hT, rfl, fun n _ z _ => by rw [th_zero]⟩
  have sh : ∀ {T T' : Sys C l S} {a b}, ConjugatesAgreeUpToTwist T T' a b → ConjugatesAgreeUpToTwist T T' (a + (T'.c - 1) * b) 0 := fun {T T' a b} e =>
    (e.shift hA _).trans (ConjugatesAgreeUpToTwist.per hA T' (Nat.modEq_zero_iff_dvd.2 ⟨b, by have := T'.hc; zify [this]; ring⟩))
  have md : ∀ i a b, ConjugatesAgreeUpToTwist (T i) (T i) a b → a ≡ b [MOD (T i).c] := by
    intro i a b e
    have e1 := (ConjugatesAgreeUpToTwist.per hA (T i) (Nat.mod_modEq _ _)).trans (sh e)
    have e2 : (T i).c ∣ a + ((T i).c - 1) * b := by
      by_contra hn
      exact t6 i _ (X i _) (Nat.pos_of_ne_zero fun e => hn (Nat.dvd_of_mod_eq_zero e)) (Nat.mod_lt _ (T i).hc) (hX i _).2.1 (hX i _).2.2 ((geo_iff hO h hl hM (hX i _) (c0 (hT i))).2 e1)
    refine Nat.ModEq.add_right_cancel' (((T i).c - 1) * b) ((Nat.modEq_zero_iff_dvd.2 e2).trans (Nat.modEq_zero_iff_dvd.2 ⟨b, ?_⟩).symm)
    have := (T i).hc; zify [this]; ring
  have dv : ∀ i j a b, ConjugatesAgreeUpToTwist (T i) (T j) a b → (T i).c ∣ (T j).c := fun i j a b e => by
    have := md i _ _ (((e.shift hA (T j).c).trans (ConjugatesAgreeUpToTwist.per hA _ Nat.add_modEq_right)).trans e.symm)
    exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' a this)
  let s : Setoid (Fin N) := ⟨fun i j => ∃ a b, ConjugatesAgreeUpToTwist (T i) (T j) a b, fun i => ⟨0, 0, ConjugatesAgreeUpToTwist.per hA _ rfl⟩, fun ⟨a, b, e⟩ => ⟨b, a, e.symm⟩,
    fun ⟨a, b, e⟩ ⟨a', b', e'⟩ => ⟨_, _, (e.shift hA a').trans (add_comm a' b ▸ e'.shift hA b)⟩⟩
  let q := Finite.equivFin (Quotient s)
  have rt : ∀ i, ConjugatesAgreeUpToTwist (R i) (T i) 0 0 := fun i => (geo_iff hO h hl hM (c0 (hR.1 i)) (c0 (hT i))).1 (t4 i)
  refine ⟨_, fun i => q (Quotient.mk s i), fun o => T (q.symm o).out, fun i => X (q.symm i.1).out i.2, q.surjective.comp Quotient.mk_surjective, fun i i' h1 e => ?_,
    fun i => hX _ _, ?_, fun i => ?_⟩
  · obtain ⟨a, b, e⟩ := Quotient.exact (q.injective e)
    refine hR.2 i i' ((geo_iff hO h hl hM (c0 (hR.1 i)) (c0 (hR.1 i'))).2 ((((rt i).trans (ConjugatesAgreeUpToTwist.per hA _ ?_)).trans (sh e)).trans (rt i').symm))
    rw [show (T i).c = 1 from Nat.dvd_one.1 (h1 ▸ t3 i)]; exact Nat.modEq_one
  · rintro ⟨i, a⟩ ⟨j, b⟩ e
    have e' := (geo_iff hO h hl hM (hX _ _) (hX _ _)).1 e
    obtain rfl : i = j := q.symm.injective (Quotient.out_equiv_out.1 ⟨_, _, e'⟩)
    exact congrArg _ (Fin.ext (Nat.ModEq.eq_of_lt_of_lt (md _ _ _ e') a.2 b.2))
  · simp only [q.symm_apply_apply]
    obtain ⟨a, b, e⟩ := Quotient.mk_out (s := s) i
    have d := (dv _ _ _ _ e).trans (t3 i)
    obtain ⟨κ, k1, k2⟩ := of_geo hO h hl hM (hR.1 i) (hX _ _).1 ((geo_iff hO h hl hM (c0 (hR.1 i)) (hX _ _)).2 ((rt i).trans (sh e).symm))
    exact ⟨d, κ, a + ((T i).c - 1) * b, k1, fun n hn hd z hz => by
      rw [Sys.tr, k2 n hn hd ((hX _ _).2.1.dvd.trans (d.trans hd)) z hz, (hX _ _).2.2 n hn z hz, Multiset.sum_map_mul_left, Multiset.map_id']; rfl⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemNormalization
