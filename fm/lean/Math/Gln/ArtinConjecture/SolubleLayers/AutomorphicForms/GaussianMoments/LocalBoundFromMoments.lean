import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.GaussianMoments.Bessel
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.LocalBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalMoments.TraceBound
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
noncomputable section
namespace ArtinSoluble.X.A1.Herm
open Filter Topology MeasureTheory ComplexConjugate ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.GaussianLocalMoments
variable {B : ArtinGalois.AW.Base} (W : TowerWithFamilies B)

local instance instCompactSpaceSubtypeMatrixFinHAddNatHMulOfNatComplexMemSubmonoidUNSubgroupGrp (n sp) : CompactSpace (grp n sp) := ArtinGaloisProofs.A6Grp.cpt n sp
local instance instBorelSpaceSubtypeMatrixFinHAddNatHMulOfNatComplexMemSubmonoidUNSubgroupGrp (n sp) : BorelSpace (grp n sp) := ⟨rfl⟩

def code (v : B.V) : {p : B.P // pl p = v} ↪ Bool × ℕ := ⟨fun p => (p.1.1.2.1, deg p.1), fun p q h =>
  Subtype.ext (Subtype.ext (Prod.ext (p.2.trans q.2.symm) (Prod.ext (Prod.mk.inj h).1 (PNat.eq (Prod.mk.inj h).2))))⟩

theorem bar_spec (p : B.P) : pl (bar p) = pl p ∧ deg (bar p) = deg p ∧ bar (bar p) = p := by
  by_cases h : B.split p.1.1
  · rw [show bar p = _ from dif_pos h]
    exact ⟨rfl, rfl, (dif_pos h).trans (Subtype.ext (by simp))⟩
  · simp [show bar p = p from dif_neg h]

def sys (i : W.Fam) (v : B.V) : Sys {p : B.P // pl p = v} C(grp W.n (B.split v), ℂ) where
  deg p := deg p.1
  bar p := ⟨bar p.1, (bar_spec _).1.trans p.2⟩
  x p := ⟨_, (ArtinGaloisProofs.LocalMomentDerivative.x_cont W i p.1).comp (ArtinGaloisProofs.LocalMomentDerivative.continuous_gpt W v)⟩
  pos _ := PNat.ne_zero _
  bar_bar _ := Subtype.ext (bar_spec _).2.2
  deg_bar _ := (bar_spec _).2.1
  fin N := ((Set.finite_univ.prod (Set.finite_Iic N)).preimage (code v).injective.injOn).subset fun _ h => ⟨trivial, h⟩

theorem tsum_loc {M : Type} [NormedAddCommGroup M] (v) (f : B.P → M) (h : ∀ p, pl p ≠ v → f p = 0) : ∑' p, f p = ∑' p : {p // pl p = v}, f p :=
  (tsum_subtype_eq_of_support_subset (s := {p | pl p = v}) fun p => not_imp_comm.1 (h p)).symm

theorem loc_val (v) (a : B.P → ℂ) (p : {p // pl p = v}) : loc v a p = a p := if_pos p.2

theorem localGroupFactor_eq (i v a g) : LocalGroupFactor W i v a g =
    Complex.exp (∑' p, a (Subtype.val p) * (sys W i v).x p g - (∑' p, a (Subtype.val p) * a ((sys W i v).bar p)) / 2) := by
  rw [LocalGroupFactor, TowerWithFamilies.NormalizedExponentialFunction, pr, tsum_loc v _ fun p h => by simp [loc, h], tsum_loc v _ fun p h => by simp [loc, h]]
  simp only [← loc_val v a]; rfl

theorem lmono_mem (i v) (μ : B.P →₀ ℕ) (h : ∀ p ∈ μ.support, pl p = v) : ∃ d, len μ = B.q v ^ d ∧ ∃ f ∈ (sys W i v).F d, ⇑f = localMonomial₂ W i v μ := by
  refine ⟨∑ p : μ.support, μ p • deg p.1, ?_, _, SetLike.prod_mem_graded _ _ _ fun p _ =>
    SetLike.pow_mem_graded (μ p) ((sys W i v).x_mem ⟨p, h p p.2⟩), funext fun g => ?_⟩
  · rw [← Finset.prod_pow_eq_pow_sum, len, Finsupp.prod, ← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun p _ => by rw [nm, h p p.2, smul_eq_mul, pow_mul']
  · rw [ContinuousMap.prod_apply, localMonomial₂, mono, Finsupp.prod, ← Finset.prod_coe_sort μ.support]; rfl

theorem norm_rpow_eq_pow_deg (p : B.P) (x : ℝ) : (nm p : ℝ) ^ x = ((B.q (pl p) : ℝ) ^ x) ^ deg p := by
  rw [nm, Nat.cast_pow, Real.rpow_pow_comm (by positivity)]

theorem exists_bound (hq : ∀ v, 2 ≤ B.q v) {ϑ : ℝ} (h : 0 < ϑ) (M : ℝ) : ∃ A ≥ 0, ∀ v (a : B.P → ℂ), (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-ϑ / 2)) →
    ∀ T : Finset {p : B.P // pl p = v}, ∑ p ∈ T, ‖a p‖ * ((B.q v : ℝ) ^ (ϑ / 4)) ^ deg p.1 ≤ A / 2 := by
  obtain ⟨A, su⟩ : Summable fun k : Bool × ℕ => |M| * ((2 : ℝ) ^ (-ϑ / 2 + ϑ / 4)) ^ k.2 :=
    Summable.mul_of_nonneg (f := fun _ : Bool => |M|) .of_finite (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))) (fun _ => abs_nonneg M) fun _ => pow_nonneg (by positivity) _
  refine ⟨A * 2, mul_nonneg (su.nonneg fun _ => by positivity) zero_le_two, fun v a ha T => ?_⟩
  have q : (2 : ℝ) ≤ B.q v := mod_cast hq v
  grw [mul_div_cancel_right₀ _ two_ne_zero, ← sum_le_hasSum (T.map (code v)) (fun _ _ => by positivity) su, Finset.sum_map]
  refine Finset.sum_le_sum fun p _ => ?_
  grw [ha, norm_rpow_eq_pow_deg, p.2, mul_assoc, ← mul_pow, ← Real.rpow_add (by linarith)]
  exact mul_le_mul (le_abs_self M) (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_nonpos two_pos q (by linarith)) _)
    (by positivity) (abs_nonneg M)

variable {W} [∀ v, IsProbabilityMeasure (W.hμ v)]

theorem gauss (h : LocalMeanExpansion W) (i v) : (sys W i v).Gauss W.n (mean (W.hμ v)) := fun N a => by
  classical
  obtain ⟨b, hb⟩ : ∃ b : B.P →₀ ℂ, ∀ p, b (Subtype.val p) = if p ∈ (sys W i v).T N then a p else 0 :=
    ⟨(Finsupp.indicator ((sys W i v).T N) fun p _ => a p).mapDomain Subtype.val, fun p => by
      simp [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]⟩
  obtain ⟨C, hC⟩ := h i v b b.support (by simp)
  refine .of_bound C (mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun z hz => ?_)
  have this (g) : LocalGroupFactor W i v (zs b z) g = (sys W i v).V N ((sys W i v).zs a z) g := by
    rw [localGroupFactor_eq, tsum_eq_sum (s := (sys W i v).T N) fun p m => by simp [zs, hb, m],
      tsum_eq_sum (s := (sys W i v).T N) fun p m => by simp [zs, hb, m], Sys.V, exp_apply, ContinuousMap.sum_apply,
      Finset.sum_div, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p m => ?_)
    rw [Sys.mem_T] at m
    simp only [zs, hb, Sys.mem_T, Sys.deg_bar, m, if_true]
    exact congrArg _ (mul_one _).symm
  simpa [phi, this, mean_eq] using hC z (by simpa using hz)

theorem localGradedOrthonormalSystem_of_localMeanExpansion [∀ v, (W.hμ v).IsOpenPosMeasure] (hq : ∀ v, 2 ≤ B.q v) (h : LocalMeanExpansion W) (c : Consts) {m : ℕ} (hm : 8 ≤ m * c.ϑ)
    (le : 2 * m ≤ W.n) : LocalGradedOrthonormalBesselBound W c := by
  classical
  choose I e s ad using fun i v => (sys W i v).exists_basis (W.hμ v) fun p g => (ArtinGaloisProofs.A6Poly.x_conj W i p.1 _).symm
  refine ⟨I, fun i v k => e i v k, s, fun i v k => ⟨(e i v k).continuous.measurable, _, (e i v k).norm_coe_le_norm⟩,
    fun i v k k' => ?_, fun i v μ hμ => ?_, fun M => ?_⟩
  · have := orthonormal_iff_ite.1 (ad i v).ortho k k'
    rwa [inner_eq, mul_comm (e i v k'), mean_eq] at this
  · obtain ⟨d, hd, f, m, eq⟩ := lmono_mem W i v μ hμ
    rw [← eq, hd]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (ContinuousMap.coeFnLinearMap ℂ) ((ad i v).span d m))
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, (Nat.cast_le (α := ℝ)).2 (Nat.pow_le_pow_right (two_pos.trans_le (hq v)) hk), rfl⟩
  have ϑ0 : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  obtain ⟨A, A0, hA⟩ := exists_bound hq ϑ0 M
  have C0 : (0 : ℝ) ≤ 2 * W.n + 2 := by positivity
  obtain ⟨K, K0, eK⟩ : ∃ K ≥ 0, 2 * Real.exp (A * (2 * W.n + 2 + A / 2)) = K := ⟨_, by positivity, rfl⟩
  refine ⟨4 * K + 4 * K ^ 2, fun i v a ha => ?_⟩
  have q : (1 : ℝ) < B.q v := mod_cast hq v
  have hx (p) : ‖(sys W i v).x p‖ ≤ 2 * W.n + 2 := (ContinuousMap.norm_le _ C0).2 fun _ => ArtinGaloisProofs.LocalMomentDerivative.x_bound W i _ _
  have hr : 1 < (B.q v : ℝ) ^ (c.ϑ / 4) := Real.one_lt_rpow q (by positivity)
  have err : K / ((B.q v : ℝ) ^ (c.ϑ / 4)) ^ (m + 1) ≤ K * (B.q v : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q.le (by push_cast; linarith)) K0
  specialize hA v a ha
  obtain ⟨f, lim, ef⟩ := Sys.exists_lim (a := fun p => a (Subtype.val p)) C0 hx hr hA
  simp only [localGroupFactor_eq, ← ef]
  refine ⟨le_of_tendsto' ((((mean (W.hμ v)).continuous.tendsto' f _ (mean_eq _ f)).comp lim).sub_const 1).norm fun N => ?_, fun x x0 J => ?_⟩
  · refine (Sys.mean_V C0 hx hr ((hA _).trans (half_le_self A0)) (gauss h i v) le).trans ?_
    grw [eK, err]; gcongr; nlinarith only [K0]
  let t : ℂ := ((B.q v : ℝ) ^ (-x) : ℝ)
  have nt : ‖t‖ = (B.q v : ℝ) ^ (-x) := Complex.norm_of_nonneg (by positivity)
  have ht : ‖t‖ ≤ 1 := nt ▸ Real.rpow_le_one_of_one_le_of_nonpos q.le (by linarith)
  have nsq (T) : ∑ p ∈ T, ‖(sys W i v).zs (a ·) t p‖ ^ 2 ≤ nsq (sh (loc v a) x) := by
    rw [nsq, tsum_loc v _ fun p h => by simp [sh, loc, h]]
    refine ((summable_of_sum_le (c := (A / 2) ^ 2) (fun _ => sq_nonneg _) fun T => ?_).sum_le_tsum T fun _ _ => sq_nonneg _).trans (tsum_congr fun p => ?_).le
    · grw [Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _, ← hA T]
      gcongr
      grw [Sys.zs, norm_mul, norm_pow, ht.trans hr.le]; rfl
    · rw [Sys.zs, sh, norm_mul, norm_mul, norm_pow, nt, loc_val, Complex.norm_natCast_cpow_of_pos (n := nm p.1) (pow_pos (two_pos.trans_le (hq _)) _),
        norm_rpow_eq_pow_deg, p.2]; rfl
  have ct : Continuous fun f => ∑ k ∈ J, ‖t ^ s i v k * mean (W.hμ v) (e i v k * f)‖ ^ 2 := by fun_prop
  refine (Finset.sum_congr rfl fun k _ => ?_).trans_le (le_of_tendsto ((ct.tendsto f).comp lim) ((eventually_ge_atTop W.n).mono fun N hN => ?_))
  · rw [norm_mul, mul_pow, mean_eq, mul_comm, norm_pow, nt, ← pow_mul, ← Real.rpow_mul_natCast (by positivity)]
    congr 2; push_cast; ring
  refine (Sys.bessel C0 hx hr (gauss h i v) le (fun p g => (ArtinGaloisProofs.A6Poly.x_conj W i p.1 _).symm) (hA _) hN (ad i v) ht J).trans ?_
  grw [eK, err, nsq]
  have : (0 : ℝ) ≤ B.q v ^ (-2 : ℝ) * (1 - B.q v ^ (-2 : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos q.le (by norm_num)))
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg (sq_nonneg K) this]) (by positivity)

theorem openPos {n sp} (μ : Measure (grp n sp)) (h : IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant) : μ.IsOpenPosMeasure :=
  let ⟨_, _⟩ := h; isOpenPosMeasure_of_mulLeftInvariant_of_compact _ isCompact_univ (by simp)

theorem hLoc_of (ax : ArtinGalois.PW.PlAx) (mom : LowDegreeMomentsGaussian) : LocalMomentBound := by
  intro k k' L K _ _ _ _ hS T c
  obtain ⟨m, hm⟩ := exists_nat_ge (8 / c.ϑ)
  refine ⟨4 * m, fun Tw n gc D _ e le hP => @localGradedOrthonormalSystem_of_localMeanExpansion _ _ hP (fun v => ?_) (ax k).1 (mom k k' L K hS T Tw n gc D hP) c m
    ((div_le_iff₀ (by unfold Consts.ϑ; positivity)).1 hm) (show 2 * m ≤ n by omega)⟩
  have h : ∃ μ : Measure (grp n ((ArtinGalois.PW.places k).split v)), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant :=
    by_contra fun h => (hP v).ne_zero _ (dif_neg h)
  rw [show (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).hμ v = h.choose from dif_pos h]
  exact openPos _ h.choose_spec

end ArtinSoluble.X.A1.Herm
