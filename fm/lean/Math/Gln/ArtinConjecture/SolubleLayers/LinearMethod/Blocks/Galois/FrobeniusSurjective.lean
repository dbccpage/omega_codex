import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.GalAux
open Tilt
open PadicHodge (Cfl)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R n : Type} [NormedCommRing R] [Algebra (Unr p) R]
  [hR : Coef p R] [Fintype n] [DecidableEq n] {r : K.fixingSubgroup →ₜ* Matrix n n R} {ρ : ContinuousWeilRep K R n} {J : Ivl} {C M : ℝ} {Φ : weil K}
  {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]

theorem le_add {x y : A} (a : ‖x‖ ≤ M) (b : ‖y‖ ≤ M) : ‖x + y‖ ≤ M := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem le_sub {x y : A} (a : ‖x‖ ≤ M) (b : ‖y‖ ≤ M) : ‖x - y‖ ≤ M := sub_eq_add_neg x y ▸ le_add a (by rwa [norm_neg])

theorem mat_le [Module R A] [IsBoundedSMul R A] {m : Matrix n n R} (C0 : 0 ≤ C) (h : ∀ i j, ‖m i j‖ ≤ C) (x : n → A) :
    ‖fun i => ∑ j, m i j • x j‖ ≤ C * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_smul_le _ _).trans (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) C0)

variable (J) in
def ν : (n → Per p R) →+ n → Ann p R J := (Per.res J).toAddMonoidHom.compLeft n
@[simp] theorem ν_apply (x : n → Per p R) (i) : ν J x i = Per.res J (x i) := rfl
theorem continuous_ν : Continuous (ν J : (n → Per p R) → _) := Continuous.piMap fun _ => Per.continuous_res J

variable (p) in
def cst : (n → R) →+ n → Per p R := (algebraMap R (Per p R)).toAddMonoidHom.compLeft n
@[simp] theorem cst_apply (v : n → R) (i) : cst p v i = algebraMap _ _ (v i) := rfl
theorem cst_emb : IsEmbedding (cst p : (n → R) → _) := .piMap fun _ => Per.isClosedEmbedding_algebraMap.isEmbedding
theorem norm_cst (v : n → R) : ‖ν J (cst p v)‖ = ‖v‖ := by simp [Pi.norm_def, ← norm_toNNReal]

def mon (a : n → R) (y : Cfl p) (i : n) : Per p R := a i • Per.tch R y

theorem tw_mon (w a y) : tw ρ w (mon a y) = mon (ρ w *ᵥ a) (w.1 • y) := by
  ext; simp [mon, tw_apply, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul, smul_comm w.1 (_ : R)]
theorem tw_cst (w a) : tw ρ w (cst p a) = cst p (ρ w *ᵥ a) := by
  have (a : n → R) : cst p a = mon a 1 := by ext; simp [mon, Algebra.algebraMap_eq_smul_one]
  rw [this, this, tw_mon, smul_one]

theorem vec_le (a : n → R) {x : Ann p R J} (h : ‖x‖ ≤ M) : ‖fun i => a i • x‖ ≤ ‖a‖ * M :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans h))).2 fun i =>
    (norm_smul_le _ _).trans (by gcongr; exact norm_le_pi_norm a i)

theorem mon_le {m : Matrix n n R} (C0 : 0 ≤ C) (h : ∀ i j, ‖m i j‖ ≤ C) (a) {x y : Cfl p} (le : ‖x‖ ≤ ‖y‖) :
    ‖ν J (mon (m *ᵥ a) x)‖ ≤ C * (‖a‖ * gw J y) := by
  have := hR.ultra
  rw [show ν J (mon (m *ᵥ a) x) = fun i => (m *ᵥ a) i • Ann.tch R J x by ext; simp [mon], ← mul_assoc]
  exact (vec_le _ ((Ann.norm_teichmuller_le_gw x).trans (gaussWeight_mono le))).trans (mul_le_mul_of_nonneg_right (mat_le C0 h a) (gaussWeight_nonneg₂ _))

variable {ι : Type} {f : ι → n → Per p R} {x : n → Per p R}

theorem summable {g : Ivl → ι → ℝ} (h : ∀ J i, ‖ν J (f i)‖ ≤ g J i) (t : ∀ J, Tendsto (g J) cofinite (𝓝 0)) : Summable f := Pi.summable.2 fun j => by
  have e := (Per.isUniformEmbedding (p := p) (R := R)).isClosedEmbedding
  obtain ⟨y, hy⟩ : Summable fun i J => Per.res J (f i j) := Pi.summable.2 fun J =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun i => (norm_le_pi_norm _ j).trans (h J i)) (t J))
  simp only [HasSum, Finset.sum_fn, ← map_sum] at hy
  obtain ⟨x, rfl⟩ := e.isClosed_range.mem_of_tendsto hy (.of_forall fun _ => ⟨_, rfl⟩)
  exact ⟨x, e.tendsto_nhds_iff.2 hy⟩

theorem sum_le [Nonempty ι] (s : HasSum f x) (h : ∀ i, ‖ν J (f i)‖ ≤ M) : ‖ν J x‖ ≤ M :=
  (s.map (ν J) continuous_ν).tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le h

def co (y : basis p) : (n → Per p R) →+ n → R := .mk' (fun x i => Ann.coef y (Per.res (.pure 0) (x i))) fun _ _ => by ext; simp

theorem co_eq (J y i) : co y x i = Ann.coef y (Per.res J (x i)) := by
  rw [← Ann.res_res (le_sup_left (b := .pure 0)), Ann.coef_res, ← Ann.coef_res le_sup_right, Ann.res_res]; rfl

theorem co_le (J y) : ‖co y x‖ * gw J y.1 ≤ ‖ν J x‖ := by
  have := gaussWeight_pos (J := J) (basis_pos y)
  rw [← le_div_iff₀ this, pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => by rw [le_div_iff₀ this, co_eq J]; exact (Ann.coef_le _ _).trans (norm_le_pi_norm (ν J x) i)

theorem tendsto_co (J) : Tendsto (fun y => ‖co y x‖ * gw J y.1) cofinite (𝓝 0) := by
  have := tendsto_finsetSum .univ fun i _ => Ann.tendsto_coef (Per.res J (x i))
  simp only [← co_eq, Finset.sum_const_zero, ← Finset.sum_mul] at this
  exact squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (gaussWeight_nonneg₂ _)) (fun y => mul_le_mul_of_nonneg_right
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (f := (‖co y x ·‖)) (by simp) (by simp)) (gaussWeight_nonneg₂ _)) this

theorem hasSum_co : HasSum (fun y => mon (co y x) y.1) x := Pi.hasSum.2 fun i =>
  Per.isUniformEmbedding.isEmbedding.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun J =>
    Tendsto.congr (by simp [mon, co_eq J]) (Ann.hasSum_coef (Per.res J (x i))))

def pr : (n → Per p R) →+ n → Per p R := .id _ - (cst p).comp (co 1)
theorem nonconstPart_apply : pr x = x - cst p (co 1 x) := rfl
theorem pr_cst_eq_zero (v : n → R) : pr (cst p v) = 0 := by ext; simp [nonconstPart_apply, co]
theorem nonconstPart_idem : pr (pr x) = pr x := by nth_rw 2 [nonconstPart_apply]; rw [map_sub, pr_cst_eq_zero, sub_zero]
theorem norm_nonconstPart_le : ‖ν J (pr x)‖ ≤ ‖ν J x‖ := by rw [nonconstPart_apply, map_sub]; exact le_sub le_rfl (by simpa [norm_cst] using co_le (x := x) J 1)
theorem continuous_nonconstPart : Continuous (pr : (n → Per p R) → _) :=
  continuous_id.sub (cst_emb.continuous.comp (Continuous.piMap fun _ => (Ann.coef 1).continuous.comp (Per.continuous_res _)))

theorem hasSum_err {g : ι → n → Per p R} {b} (s : HasSum g b) (t : HasSum f x) :
    HasSum (fun i => pr (g i - (tw ρ Φ (f i) - f i))) (pr (b - (tw ρ Φ x - x))) := (s.sub ((t.mapL (tw ρ Φ)).sub t)).map pr continuous_nonconstPart

theorem norm_pow_smul {m : ℕ} (h : deg Φ.1 = m) (i : ℕ) (y : Cfl p) : ‖(Φ ^ i).1 • y‖ = ‖y‖ ^ p ^ (i * m) := by
  rw [norm_weil_smul, Subgroup.coe_pow, deg_pow, h]; norm_cast

theorem solve_small (C0 : 0 ≤ C) (hC : ∀ w i j, ‖ρ w i j‖ ≤ C) {m : ℕ} (h : deg Φ.1 = m) (m0 : 0 < m) (a : n → R) {y : Cfl p} (lt : ‖y‖ < 1) :
    ∃ x, (∀ J, ‖ν J x‖ ≤ C * (‖a‖ * gw J y)) ∧ tw ρ Φ x = x - mon a y := by
  have t : Tendsto (fun i : ℕ => (Φ ^ i).1 • y) cofinite (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by
    simp only [norm_pow_smul h, Nat.cofinite_eq_atTop]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).comp ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).comp (tendsto_id.atTop_mul_const' m0)))
  obtain ⟨x, s⟩ := summable (f := fun i : ℕ => tw ρ (Φ ^ i) (mon a y)) (g := fun J i => C * (‖a‖ * gw J ((Φ ^ i).1 • y)))
    (fun J i => by rw [tw_mon]; exact mon_le C0 (hC _) a le_rfl) fun J => by
      simpa using ((((continuous_gaussWeight (J := J)).tendsto 0).comp t).const_mul ‖a‖).const_mul C
  refine ⟨x, fun J => sum_le s fun i => ?_, (s.mapL (tw ρ Φ)).unique (by simpa [pow_succ', tw_mul] using (hasSum_nat_add_iff' 1).2 s)⟩
  rw [tw_mon]; exact mon_le C0 (hC _) a (by rw [norm_pow_smul h]; exact pow_le_of_le_one (norm_nonneg _) lt.le (NeZero.ne _))

scoped instance instCompactSpaceSubtypeAlgEquivPadicPadicAlgClMemSubgroupFixingSubgroup_artinConjecture : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact

theorem exists_pow (Φ : weil K) {P : K.fixingSubgroup → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∃ N : ℕ, P (weilToGalois (Φ ^ N)) ∧ 0 < N := by
  simpa only [map_pow] using (((mapClusterPt_one_atTop_pow (weilToGalois Φ)).frequently h).and_eventually (eventually_gt_atTop 0)).exists

open PadicHodge in
theorem eventually_frob {y : Cfl p} (h : 1 ≤ ‖y‖) : ∀ᶠ g in 𝓝 1, ∀ (w : Weil p) (m : ℕ), gal w = g → deg w = m → ‖w • y - y ^ p ^ m‖ ≤ 1 := by
  obtain ⟨a, e⟩ := Tilt.exists_algebraMap_eq_of_norm_le_one₂ (x := y⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
  have t : Tendsto (fun g : PadicAbsoluteGaloisGroup₂ p => algebraMap _ (Cfl p) (σF g a)) (𝓝 1) (𝓝 y⁻¹) := Metric.tendsto_nhds.2 fun ε e0 => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 (norm_p_lt (p := p))
    obtain ⟨U, hU, h⟩ := exists_isOpen_pFlat_pow_dvd_galois_sub a n
    filter_upwards [hU.mem_nhds U.one_mem] with g b
    rw [dist_eq_norm, ← e, ← map_sub, norm_algebraMap_tilt]
    exact ((pb_pow_dvd_iff_nF_le _ _).1 (h _ b)).trans_lt hn
  filter_upwards [Metric.tendsto_nhds.1 (t.inv₀ (inv_ne_zero (norm_pos_iff.1 (one_pos.trans_le h)))) 1 one_pos] with g lt w m hg hm
  have : w • y = (algebraMap _ (Cfl p) (σF g a))⁻¹ ^ p ^ m := by
    rw [← inv_inv y, ← e, smul_inv'', weil_smul_algebraMap_tilt, hg, hm, zpow_natCast, ← iterateFrobeniusEquiv_eq_pow, iterateFrobeniusEquiv_def, map_pow, map_pow, inv_pow]
  rw [inv_inv, dist_eq_norm] at lt
  rw [this, ← sub_pow_char_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) lt.le

theorem exists_root {y : Cfl p} (h : 1 ≤ ‖y‖) {w : Weil p} {m : ℕ} (m0 : 0 < m) (near : ‖w • y - y ^ p ^ m‖ ≤ 1) :
    ∃ u : Cfl p, (∀ j ≤ m, ‖u‖ ^ p ^ j ≤ ‖y‖) ∧ ‖w • u - u - y‖ ≤ 1 := by
  have Q := Nat.one_lt_pow m0.ne' hp.out.one_lt
  have key {t : Cfl p} {M : ℝ} (h : 1 ≤ M) (le : ‖t ^ p ^ m - t‖ ≤ M) (j) (hj : j ≤ m) : ‖t‖ ^ p ^ j ≤ M := by
    obtain l | l := le_or_gt ‖t‖ 1
    · exact (pow_le_one₀ (norm_nonneg _) l).trans h
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using (lt_self_pow₀ l Q).ne'), norm_pow] at le
    exact (pow_le_pow_right₀ l.le (Nat.pow_le_pow_right hp.out.pos hj)).trans (le_of_max_le_left le)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (.X ^ p ^ m - .X - .C y : Polynomial (Cfl p)) (Polynomial.natDegree_pos_iff_degree_pos.1 (by
    rw [Polynomial.natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq _ Q]; omega)).ne'
  obtain rfl : u ^ p ^ m - u = y := by simpa [sub_eq_zero] using hu
  refine ⟨u, key h le_rfl, (pow_one _).ge.trans (key le_rfl (le_of_eq_of_le (congrArg _ ?_) near) 0 m0.le)⟩
  simp only [sub_pow_char_pow, smul_sub, smul_pow']; ring

variable (h : ∀ w, r (weilToGalois w) = ρ w)
include h

theorem exists_bound : ∃ C, 0 ≤ C ∧ ∀ w i j, ‖ρ w i j‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (E := n → n → R) (f := r) r.continuous.continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC 1 trivial), fun w i j => h w ▸ (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hC (weilToGalois w) trivial))⟩

theorem solve_mon (C0 : 0 ≤ C) (hC : ∀ w i j, ‖ρ w i j‖ ≤ C) {m : ℕ} (hm : deg Φ.1 = m) (m0 : 0 < m) {θ : ℝ} (hθ : ‖(p : R)‖ < θ) (a : n → R) (y : Cfl p) :
    ∃ x, ∀ J, ‖ν J x‖ ≤ C * (‖a‖ * gw J y) ∧ ‖ν J (pr (mon a y - (tw ρ Φ x - x)))‖ ≤ θ * (‖a‖ * gw J y) := by
  have θ0 := (norm_nonneg _).trans_lt hθ
  obtain lt | ge := lt_or_ge ‖y‖ 1
  · obtain ⟨x, le, e⟩ := solve_small C0 hC hm m0 a lt
    exact ⟨-x, fun J => ⟨by simpa using le J, by have := gaussWeight_nonneg₂ (J := J) y; simp [e]; positivity⟩⟩
  have ev : ∀ᶠ g in 𝓝 1, ∀ i j, ‖(r g - 1) i j‖ ≤ θ := eventually_all.2 fun i => eventually_all.2 fun j =>
    ((((map_continuous r).sub continuous_const).matrix_elem i j).norm.tendsto 1).eventually_le_const (by simpa)
  obtain ⟨N, ⟨nr, ny⟩, N0⟩ := exists_pow Φ (ev.and ((continuous_subtype_val.tendsto (1 : K.fixingSubgroup)).eventually (eventually_frob ge)))
  obtain ⟨u, size, err⟩ := exists_root ge (mul_pos N0 m0) (ny (Φ ^ N).1 _ rfl (by simp [hm]))
  replace size : ∀ i ≤ N, ‖(Φ ^ i).1 • u‖ ≤ ‖y‖ := fun i le => by rw [norm_pow_smul hm]; exact size _ (by gcongr)
  obtain ⟨c, lt⟩ := exists_lead one_ne_zero (err.trans norm_one.ge)
  rw [norm_one] at lt
  have c1 : ‖c.1‖ ≤ 1 := by simpa using le_sub err lt.le
  obtain ⟨e, lt, sum⟩ : ∃ e, ‖e‖ < 1 ∧ u + y + e + c = (Φ ^ N).1 • u := ⟨_, lt, by ring⟩
  obtain ⟨b, -, hb⟩ := Ann.exists_teichmuller_eq_algebraMap R c.2
  obtain ⟨x, le, hx⟩ := solve_small C0 hC hm m0 a lt
  refine ⟨∑ i ∈ .range N, tw ρ (Φ ^ i) (mon a u) + x, fun J => ?_⟩
  have := gaussWeight_nonneg₂ (J := J) y
  constructor
  · rw [map_add, map_sum]
    exact le_add (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => by
      rw [tw_mon]; exact mon_le C0 (hC _) a (size i (Finset.mem_range_le hi))) ((le J).trans (by gcongr; exact gaussWeight_mono (lt.le.trans ge)))
  rw [map_add, add_sub_add_comm, map_sum, ← Finset.sum_sub_distrib, hx]
  simp only [← tw_mul, ← pow_succ']
  rw [Finset.sum_range_sub fun i => tw ρ (Φ ^ i) (mon a u), pow_zero, tw_one, tw_mon, ← add_zero (pr _), ← pr_cst_eq_zero (b • a), ← map_add]
  have carry := Ann.carry_sum (R := R) (J := J) .univ ![u, y, e, c] this fun i _ => gaussWeight_mono (by
    fin_cases i; exacts [by simpa using size 0 N0.le, le_rfl, lt.le.trans ge, c1.trans ge])
  rw [h] at nr
  refine norm_nonconstPart_le.trans (le_of_eq_of_le (congrArg _ ?_) (le_sub ((vec_le a carry).trans (by rw [mul_left_comm]; gcongr)) (mon_le θ0.le nr a (size N le_rfl))))
  generalize Φ ^ N = w at sum
  ext i; simp [mon, Fin.sum_univ_four, sum, hb, Matrix.sub_mulVec, Algebra.smul_def]; ring

theorem exists_solve_le (C0 : 0 ≤ C) (hC : ∀ w i j, ‖ρ w i j‖ ≤ C) (hΦ : 0 < deg Φ.1) (b : n → Per p R) :
    ∃ x, (∀ J, ‖ν J x‖ ≤ C * ‖ν J b‖) ∧ ∃ v, b - (tw ρ Φ x - x) = cst p v := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hΦ.le
  obtain ⟨θ, hθ, θ1⟩ := exists_between hR.norm_p
  have θ0 := (norm_nonneg _).trans hθ.le
  have (b : n → Per p R) : ∃ x, ∀ J, ‖ν J x‖ ≤ C * ‖ν J b‖ ∧ ‖ν J (pr (b - (tw ρ Φ x - x)))‖ ≤ θ * ‖ν J b‖ := by
    choose f f₁ f₂ using fun y : basis p => solve_mon h C0 hC hm (by omega) hθ (co y b) y.1
    obtain ⟨x, s⟩ := summable (fun J y => f₁ y J) fun J => by simpa using (tendsto_co (x := b) J).const_mul C
    exact ⟨x, fun J => ⟨sum_le s fun y => (f₁ y J).trans (by gcongr; exact co_le J y),
      sum_le (hasSum_err hasSum_co s) fun y => (f₂ y J).trans (by gcongr; exact co_le J y)⟩⟩
  choose f f₁ f₂ using this
  obtain ⟨g, rfl, hg⟩ : ∃ g : ℕ → n → Per p R, g 0 = b ∧ ∀ k, pr (g k - (tw ρ Φ (f (g k)) - f (g k))) = g (k + 1) :=
    ⟨Nat.rec b fun _ b => pr (b - (tw ρ Φ (f b) - f b)), rfl, fun _ => rfl⟩
  have t (J) : Tendsto (fun k => ‖ν J (g k)‖) cofinite (𝓝 0) :=
    (summable_of_ratio_norm_eventually_le θ1 (.of_forall fun k => by rw [norm_norm, norm_norm, ← hg]; exact f₂ _ J)).tendsto_cofinite_zero
  obtain ⟨y, sy⟩ := summable (f := g) (fun _ _ => le_rfl) t
  obtain ⟨x, sx⟩ := summable (fun J k => f₁ (g k) J) fun J => by simpa using (t J).const_mul C
  have := hasSum_err (ρ := ρ) (Φ := Φ) sy sx
  simp only [hg] at this
  have := congrArg pr (this.unique ((hasSum_nat_add_iff' 1).2 sy))
  rw [nonconstPart_idem, map_sub pr y, map_sub pr y, sub_right_inj, Finset.sum_range_one, eq_comm, ← sub_eq_zero, ← map_sub, nonconstPart_apply, sub_eq_zero] at this
  exact ⟨x, fun J => sum_le sx fun k => (f₁ _ J).trans (mul_le_mul_of_nonneg_left (antitone_nat_of_succ_le (f := fun k => ‖ν J (g k)‖)
    (fun k => by rw [← hg]; exact (f₂ _ J).trans (mul_le_of_le_one_left (norm_nonneg _) θ1.le)) k.zero_le) C0), _, this⟩

theorem exists_solve (hΦ : 0 < deg Φ.1) (b : n → Per p R) : ∃ x v, b - (tw ρ Φ x - x) = cst p v :=
  (exists_bound h).elim fun _ k => (exists_solve_le h k.1 k.2 hΦ b).imp fun _ => And.right

end ArtinSoluble.L.Blk.GalAux
