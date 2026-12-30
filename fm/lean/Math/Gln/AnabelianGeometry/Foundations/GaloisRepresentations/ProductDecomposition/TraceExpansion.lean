import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.Normalization
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CharpolyRootsInverse
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.TraceExpansion
open HE ArtinSchreierMonodromy LocalSystemNormalization
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K}
theorem conj (hx : ConjugateInductionRestriction) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (hA : PointsAndPlaces l ka C S) (W : Sys C l S) (h1 : W.Simple) (h2 : W.Pure) (m : ℕ) :
    ∃ W' : Sys C l S, W'.c = W.c ∧ (W'.Simple ∧ W'.Pure) ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, W'.ev n z = W.ev n (th C m z) := by
  induction m with
  | zero => exact ⟨W, rfl, ⟨h1, h2⟩, fun n _ z _ => by rw [th_zero]⟩
  | succ m ih =>
    obtain ⟨U, u1, u2, u3⟩ := ih
    obtain ⟨V, v1, -, v2, v3⟩ := (hx l ka K C S h hl U).1
    refine ⟨V, v1.trans u1, ⟨v2 u2.1, fun io n z hz a ha => ?_⟩, fun n hn z hz => by rw [v3 n hn z hz, u3 n hn _ (th_mem hA hn hz 1), th_add]⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ev_zero'] at ha
    · exact u2.2 io n _ (th_mem hA hn hz 1) a (v3 n hn z hz ▸ ha)
theorem tr_per (hA : PointsAndPlaces l ka C S) (R : Sys C l S) {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) {L : ℕ} (hL : R.c ∣ L) : R.tr n (th C L z) = R.tr n z := by
  obtain ⟨k, rfl⟩ := hL
  unfold Sys.tr
  by_cases hd : R.c ∣ n
  · simpa [th_zero] using congrArg Multiset.sum (ev_per hA R hn hd hz 0 k)
  · rw [((hA.2.2.2.2 R).1 n hn _ (th_mem hA hn hz _)).2 hd, ((hA.2.2.2.2 R).1 n hn _ hz).2 hd]
theorem th_fix {n} {z} (hz : z ∈ RationalChartPoints C S n) (m : ℕ) : th C (n * m) z = z := funext fun i => fx_of_dvd (dvd_mul_right n m) (hz.2 i)
theorem asm (hx : ConjugateInductionRestriction) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (hA : PointsAndPlaces l ka C S) (hM : Mrg l C S) (j : HR.Qb →+* PadicAlgCl l) (h0 : ∃ n, 1 ≤ n ∧ ∃ z, z ∈ RationalChartPoints C S n)
    {ι : Type} [Fintype ι] {s : ℕ} (co : ι → HR.Qb) (ga ze : ι → PadicAlgCl l) (c : ι → ℕ) (W : ι → Fin s → Sys C l S) (h1 : ∀ t, Cyc (co t) ∧ 1 ≤ c t)
    (h2 : ∀ t, ga t ≠ 0 ∧ IsAlgebraic ℚ (ga t) ∧ ze t ≠ 0 ∧ IsAlgebraic ℚ (ze t)) (h3 : ∀ t i, (W t i).c = c t ∧ (W t i).Simple ∧ (W t i).Pure)
    (h4 : ∀ t L, (∀ i n, 1 ≤ n → c t ∣ n → ∀ z ∈ RationalChartPoints C S n, (W t i).tr n (th C L z) = (W t i).tr n z) → c t ∣ L) :
    ∃ (N : ℕ) (R : Fin N → Sys C l S) (P : (Fin s → Fin N) → List (HR.Qb × HR.Qbˣ)), IsSimplePureDistinctList R ∧ (∀ I, ∀ x ∈ P I, Cyc x.1) ∧ ∀ n, 1 ≤ n → ∀ x : Fin s → ClosureCoordinateTuple C, (∀ i, x i ∈ RationalChartPoints C S n) →
      ∑ t, j (co t) * ga t ^ n * (if c t ∣ n then ze t ^ (n / c t) * ∑ m : Fin (c t), ∏ i, (W t i).tr n (th C m (x i)) else 0) =
        ∑ I : Fin s → Fin N, j (exponentialPolynomialValue (P I) (n / Finset.univ.lcm fun i => (R (I i)).c)) * ∏ i, (R (I i)).tr n (x i) := by
  choose U u1 u2 u3 using fun p : ((t : ι) × Fin (c t)) × Fin s => conj hx h hl hA (W p.1.1 p.2) (h3 _ _).2.1 (h3 _ _).2.2 p.1.2
  have u1 : ∀ p, (U p).c = c p.1.1 := fun p => (u1 p).trans (h3 _ _).1
  obtain ⟨N, R, o, κ, r1, r2⟩ : ∃ (N : ℕ) (R : Fin N → Sys C l S) (o : _ → Fin N) (κ : _ → PadicAlgCl l), IsSimplePureDistinctList R ∧ ∀ p, (R (o p)).c ∣ (U p).c ∧
      ∀ n, 1 ≤ n → (U p).c ∣ n → ∀ z ∈ RationalChartPoints C S n, (U p).ev n z = ((R (o p)).ev n z).map (κ p ^ n * ·) := by
    let q := Fintype.equivFin (((t : ι) × Fin (c t)) × Fin s)
    obtain ⟨N, R, o, κ, r1, r2⟩ := hM.1 _ (fun i => U (q.symm i)) fun i => u2 _
    refine ⟨N, R, o ∘ q, κ ∘ q, r1, fun p => ?_⟩
    have := r2 (q p)
    rw [q.symm_apply_apply] at this
    exact ⟨this.1, this.2.2⟩
  simp only [u1] at r2
  have t : ∀ p n, 1 ≤ n → c p.1.1 ∣ n → ∀ z ∈ RationalChartPoints C S n, (W p.1.1 p.2).tr n (th C p.1.2 z) = κ p ^ n * (R (o p)).tr n z := fun p n hn hd z hz => by
    rw [Sys.tr, ← u3 p n hn z hz, (r2 p).2 n hn hd z hz, Multiset.sum_map_mul_left]; simp [Sys.tr]
  have k1 : ∀ p (io : PadicAlgCl l →+* ℂ), ‖io (κ p)‖ = 1 := fun p io => by
    obtain ⟨n, hn, z, hz⟩ := h0
    have hz := ((hA.1 n hn).2 z hz).2.1 (c p.1.1)
    have hn := Nat.mul_pos hn (h1 p.1.1).2
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 ((r1.1 (o p)).1.1.trans_eq (((hA.2.2.2.2 _).1 _ hn z hz).1 ((r2 p).1.mul_left n)).1.symm)
    have := (u2 p).2 io _ z hz _ (by rw [(r2 p).2 _ hn (dvd_mul_left _ _) z hz]; exact Multiset.mem_map_of_mem _ hy)
    rw [map_mul, norm_mul, (r1.1 _).2 io _ z hz y hy, mul_one, map_pow, norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
  have lc : ∀ a, (Finset.univ.lcm fun i => (R (o (a, i))).c) = c a.1 := fun a => Nat.dvd_antisymm (Finset.lcm_dvd fun i _ => (r2 (a, i)).1) (h4 _ _ fun i n hn hd z hz => by
    have hz' := th_mem hA hn hz (n * a.2 - a.2)
    have e : th C a.2 (th C (n * a.2 - a.2) z) = z := by rw [th_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ hn), th_fix hz]
    generalize th C (n * a.2 - a.2) z = y at hz' e
    rw [← e, th_add, add_comm, ← th_add, t (a, i) n hn hd _ (th_mem hA hn hz' _), t (a, i) n hn hd _ hz', tr_per hA _ hn hz' (Finset.dvd_lcm (f := fun i => (R (o (a, i))).c) (Finset.mem_univ i))])
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  have : ∀ a : (t : ι) × Fin (c t), ∃ γ : HR.Qbˣ, j γ = ze a.1 * (ga a.1 * ∏ i, κ (a, i)) ^ c a.1 := fun a => by
    obtain ⟨y, hy⟩ := mem_range_of_isAlgebraic_padicAlgCl j _ ((h2 a.1).2.2.2.mul (((h2 a.1).2.1.mul (IsIntegral.prod (s := Finset.univ) (fun i => κ (a, i)) fun i _ =>
      (RealPushforwardRoots.alg_abs (k1 _)).isIntegral).isAlgebraic).pow (c a.1)))
    refine ⟨.mk0 y fun e => mul_ne_zero (h2 a.1).2.2.1 (pow_ne_zero _ (mul_ne_zero (h2 a.1).1 (Finset.prod_ne_zero_iff.2 fun i _ e => ?_))) (by rw [← hy, e, map_zero]), hy⟩
    simpa [e] using k1 (a, i) io
  choose γ hγ using this
  refine ⟨N, R, fun I => (Finset.univ.filter fun a => (fun i => o (a, i)) = I).toList.map fun a => (co a.1, γ a), r1, fun I x hx => ?_, fun n hn x hx => ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact (h1 _).1
  simp only [exponentialPolynomialValue, List.map_map, Finset.sum_map_toList, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl (g := fun a => j (co a.1 * γ a ^ (n / c a.1)) * ∏ i, (R (o (a, i))).tr n (x i)) fun a ha => by
    rw [← (Finset.mem_filter.1 ha).2, lc]; rfl, Finset.sum_fiberwise, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hd
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.prod_congr rfl fun i _ => t (⟨a, m⟩, i) n hn hd _ (hx i), map_mul, map_pow, hγ, mul_pow, ← pow_mul, Nat.mul_div_cancel' hd, Finset.prod_mul_distrib, Finset.prod_pow]
    ring
  · rw [mul_zero]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    have : ¬ ∀ i ∈ Finset.univ, (R (o (⟨a, m⟩, i))).c ∣ n := fun e => hd (lc ⟨a, m⟩ ▸ Finset.lcm_dvd e)
    push Not at this
    obtain ⟨i, hi, e⟩ := this
    rw [Finset.prod_eq_zero hi (by rw [Sys.tr, ((hA.2.2.2.2 _).1 n hn _ (hx i)).2 e, Multiset.sum_zero]), mul_zero]
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.TraceExpansion
