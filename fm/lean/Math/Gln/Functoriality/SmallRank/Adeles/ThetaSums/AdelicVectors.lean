import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.PeriodicMeanZeroBound
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem vG_iT_eq_transpose (g : GA K ι) : adelicMatrixHom₂ (iT g) = (adelicMatrixHom₂ g⁻¹)ᵀ := rfl
theorem vG_injective : Function.Injective (adelicMatrixHom₂ : GA K ι → _) := fun a b h =>
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext h)
theorem vG_scA_eq_diagonal (t : IdeleGroup₃ K) : adelicMatrixHom₂ (scA t : GA K ι) = Matrix.diagonal fun _ => ideleToAdele t := by
  refine LocalHarmonicAnalysis.FlathNumberField.mat_ext' (fun w => ?_) (fun w => ?_) fun w => ?_ <;> rw [diagonal_map (map_zero _)]
  · rfl
  · rfl
  · exact diagonal_map (d := fun _ => t.2.val) (map_zero (ev w))
theorem adelicMatrix_rationalGL (γ : GL ι K) : adelicMatrixHom₂ (rationalToAdelicGL₄ K ι γ) = γ.val.map (φK K) := rfl
theorem act_mul (x : AdelicRowVector K ι) (g h : GA K ι) : act x (g * h) = act (act x g) h := by
  simp only [act, map_mul, vecMul_vecMul]
theorem act_one (x : AdelicRowVector K ι) : act x 1 = x := by simp only [act, map_one, vecMul_one]
theorem act_add (x y : AdelicRowVector K ι) (g : GA K ι) : act (x + y) g = act x g + act y g := add_vecMul _ _ _
theorem act_sub (x y : AdelicRowVector K ι) (g : GA K ι) : act (x - y) g = act x g - act y g := sub_vecMul _ _ _
theorem act_neg (x : AdelicRowVector K ι) (g : GA K ι) : act (-x) g = -act x g := neg_vecMul _ _
theorem act_zero (g : GA K ι) : act 0 g = 0 := zero_vecMul _
theorem act_smul (a : AdeleRingProduct K) (x : AdelicRowVector K ι) (g : GA K ι) : act (a • x) g = a • act x g := smul_vecMul _ _ _
theorem act_scalarIdele (x : AdelicRowVector K ι) (t : IdeleGroup₃ K) : act x (scA t) = ideleToAdele t • x := by
  funext i; simp [act, vG_scA_eq_diagonal, vecMul_diagonal, mul_comm]
theorem act_sc_mul (x : AdelicRowVector K ι) (t : IdeleGroup₃ K) (g : GA K ι) : act x (scA t * g) = ideleToAdele t • act x g := by
  rw [act_mul, act_scalarIdele, act_smul]
theorem act_inv (x : AdelicRowVector K ι) (g : GA K ι) : act (act x g) g⁻¹ = x := by rw [← act_mul, mul_inv_cancel, act_one]
theorem act_inv' (x : AdelicRowVector K ι) (g : GA K ι) : act (act x g⁻¹) g = x := by rw [← act_mul, inv_mul_cancel, act_one]
theorem act_rat (ξ : ι → K) (γ : GL ι K) : act (rv ξ) (rationalToAdelicGL₄ K ι γ) = rv (ξ ᵥ* γ.val) := by
  funext i; simp [act, adelicMatrix_rationalGL, rv, vecMul, dotProduct, map_sum]
theorem act_cont {X : Type*} [TopologicalSpace X] {x : X → AdelicRowVector K ι} {g : X → GA K ι} (hx : Continuous x)
    (hg : Continuous g) : Continuous fun p => act (x p) (g p) := hx.matrix_vecMul (LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp hg)
theorem rationalVector_add₃ (a b : ι → K) : rv (a + b) = rv a + rv b := by funext i; simp [rv]
theorem rationalVector_sub₃ (a b : ι → K) : rv (a - b) = rv a - rv b := by funext i; simp [rv]
theorem rv_map_neg (a : ι → K) : rv (-a) = -rv a := by funext i; simp [rv]
theorem rationalVector_zero₂ : rv (0 : ι → K) = 0 := by funext i; simp [rv]
theorem rationalVector_smul (q : K) (a : ι → K) : rv (q • a) = φK K q • rv a := by funext i; simp [rv]
theorem rationalVector_injective₃ : Function.Injective (rv : (ι → K) → _) := fun a b h => funext fun i => (φK K).injective (congrFun h i)
theorem character_dotProduct_rationalVector (a b : ι → K) : χK K (rv a ⬝ᵥ rv b) = 1 := by
  rw [← psK.rat (a ⬝ᵥ b)]; simp [rv, dotProduct, map_sum]
theorem adelicInvTranspose_mul (a b : GA K ι) : iT (a * b) = iT a * iT b := vG_injective (by
  rw [map_mul, vG_iT_eq_transpose, vG_iT_eq_transpose, vG_iT_eq_transpose, _root_.mul_inv_rev, map_mul, transpose_mul])
def inverseTransposeHom₃ : GA K ι →* GA K ι := MonoidHom.mk' iT adelicInvTranspose_mul
theorem adelicInvTranspose_one : iT (1 : GA K ι) = 1 := inverseTransposeHom₃.map_one
theorem adelicInvTranspose_inv (g : GA K ι) : iT g⁻¹ = (iT g)⁻¹ := inverseTransposeHom₃.map_inv g
theorem adelicInvTranspose_adelicInvTranspose (g : GA K ι) : iT (iT g) = g := vG_injective (by rw [vG_iT_eq_transpose, ← adelicInvTranspose_inv, vG_iT_eq_transpose, inv_inv, transpose_transpose])
theorem iT_scA_eq_scA_inv (t : IdeleGroup₃ K) : iT (scA t : GA K ι) = scA t⁻¹ := vG_injective (by
  rw [vG_iT_eq_transpose, ← adelicScalar_inv, vG_scA_eq_diagonal, diagonal_transpose])
def rationalInverseTranspose (γ : GL ι K) : GL ι K := ⟨(γ⁻¹).valᵀ, γ.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one],
  by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
theorem iT_ratG (γ : GL ι K) : iT (rationalToAdelicGL₄ K ι γ) = rationalToAdelicGL₄ K ι (rationalInverseTranspose γ) := vG_injective (by rw [vG_iT_eq_transpose, ← map_inv]; rfl)
theorem continuous_adelicInvTranspose : Continuous (iT : GA K ι → _) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 (Units.continuous_iff.2
  ⟨(LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_inv).matrix_transpose, (LocalHarmonicAnalysis.FlathNumberField.continuous_vG.matrix_transpose).congr fun g => by
    show _ = adelicMatrixHom₂ (iT g)⁻¹
    rw [← adelicInvTranspose_inv, vG_iT_eq_transpose, inv_inv]⟩)
theorem det_adelicInvTranspose (g : GA K ι) : adelicDet (iT g) = (adelicDet g)⁻¹ := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
  rw [← adelicDet_inv, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]; exact det_transpose _)
theorem ad_pos (g : GA K ι) : 0 < ad g := ideleNorm_pos₂ _
theorem ad_mul (a b : GA K ι) : ad (a * b) = ad a * ad b := by rw [ad, adelicDet_mul, ideleNorm_mul₃]; rfl
theorem absDet_adelicInvTranspose (g : GA K ι) : ad (iT g) = (ad g)⁻¹ := by rw [ad, det_adelicInvTranspose, ideleNorm_inv]; rfl
theorem ad_rat (γ : GL ι K) : ad (rationalToAdelicGL₄ K ι γ) = 1 := by rw [ad, adelicDet_rational, ideleNorm_principal_eq_one]
theorem absDet_scalarIdele (t : IdeleGroup₃ K) : ad (scA t : GA K ι) = abI t ^ Fintype.card ι := by rw [ad, adelicDet_adelicScalar, idelicNorm_pow]
theorem ad_a (τ : ℝ) : ad (scA (aI τ) : GA K ι) = Real.exp (nd K ι * τ) := abDet_a τ
theorem ad_eq (g : GA K ι) : ad g = Real.exp (nd K ι * tG g) := (exp_logNormDet g).symm
theorem ad_cont : Continuous (ad : GA K ι → ℝ) := abDet_cont
theorem tG_iT_eq_neg (g : GA K ι) : tG (iT g) = -tG g := by
  rw [tG, tG, det_adelicInvTranspose, ideleNorm_inv, Real.log_inv, neg_div]
theorem pj_iT_fst (g : GA K ι) : (pj (iT g)).1 = iT (pj g).1 := by
  show _ * _ = iT (_ * _)
  rw [adelicInvTranspose_mul, iT_scA_eq_scA_inv, tG_iT_eq_neg, ← aI_neg_eq_inv]
theorem tG_eq_zero_of_ad_eq_one {g : GA K ι} (h : ad g = 1) : tG g = 0 := tG_eq_zero_of_mem_G1 ⟨g, mem_normOneSubgroup.2 h⟩
theorem pj_eq_self_of_ad_eq_one {g : GA K ι} (h : ad g = 1) : (pj g).1 = g := congrArg Subtype.val (normOneProj_coe ⟨g, mem_normOneSubgroup.2 h⟩)
theorem absDet_normOneProjection (g : GA K ι) : ad (pj g).1 = 1 := mem_normOneSubgroup.1 (pj g).2
theorem dot_act (x y : AdelicRowVector K ι) (g : GA K ι) : act x g ⬝ᵥ y = x ⬝ᵥ act y (iT g⁻¹) := by
  rw [act, act, vG_iT_eq_transpose, inv_inv, vecMul_transpose, dotProduct_mulVec]
theorem inf_add (x y : AdelicRowVector K ι) : inf (x + y) = inf x + inf y := rfl
theorem inf_sub (x y : AdelicRowVector K ι) : inf (x - y) = inf x - inf y := rfl
theorem inf_neg (x : AdelicRowVector K ι) : inf (-x) = -inf x := rfl
theorem inf_cont : Continuous (inf : AdelicRowVector K ι → _) := by unfold inf; fun_prop
theorem fin_cont : Continuous (fin : AdelicRowVector K ι → _) := by unfold fin; fun_prop
theorem inf_a (τ : ℝ) (x : AdelicRowVector K ι) : inf (ideleToAdele (aI τ : IdeleGroup₃ K) • x) = Real.exp τ • inf x := by
  funext i
  show (ideleToAdele (aI τ) * x i).1 = _
  rw [LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA, Prod.fst_mul, LocalHarmonicAnalysis.FlathNumberField.eA, ← Algebra.smul_def]; rfl
theorem inf_nat (N : ℕ) (x : AdelicRowVector K ι) : inf (φK K N • x) = (N : ℝ) • inf x := by
  funext i
  show (φK K N * x i).1 = _
  rw [map_natCast, ← nsmul_eq_mul, Prod.smul_fst, ← Nat.cast_smul_eq_nsmul ℝ]; rfl
theorem lev_a (N : ℕ) (τ : ℝ) (x : AdelicRowVector K ι) : Lev N (ideleToAdele (aI τ : IdeleGroup₃ K) • x) ↔ Lev N x := by
  refine forall_congr' fun i => ?_
  show _ * (ideleToAdele (aI τ) * x i).2 ∈ _ ↔ _
  rw [LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA, LocalHarmonicAnalysis.FlathNumberField.e_snd]
theorem lev_nat (N : ℕ) (x : AdelicRowVector K ι) : Lev 1 (φK K N • x) ↔ Lev N x := by
  refine forall_congr' fun i => ?_
  show _ * (φK K N * x i).2 ∈ _ ↔ _
  rw [map_natCast, Nat.cast_one, one_mul, Prod.snd_mul, Prod.snd_natCast]
theorem Lev.mul {N : ℕ} {x : AdelicRowVector K ι} (h : Lev N x) (M : ℕ) : Lev (N * M) x := fun i => by
  rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (h i) (natCast_mem _ _)
theorem Lev.sub {N : ℕ} {x y : AdelicRowVector K ι} (h : Lev N x) (h' : Lev N y) : Lev N (x - y) := fun i => by
  rw [Pi.sub_apply, Prod.snd_sub, mul_sub]; exact sub_mem (h i) (h' i)
theorem Lev.add {N : ℕ} {x y : AdelicRowVector K ι} (h : Lev N x) (h' : Lev N y) : Lev N (x + y) := fun i => by
  rw [Pi.add_apply, Prod.snd_add, mul_add]; exact add_mem (h i) (h' i)
theorem Lev.neg {N : ℕ} {x : AdelicRowVector K ι} (h : Lev N x) : Lev N (-x) := fun i => by
  rw [Pi.neg_apply, Prod.snd_neg, mul_neg]; exact neg_mem (h i)
theorem lev_zero (N : ℕ) : Lev N (0 : AdelicRowVector K ι) := fun i => by simp [zero_mem]
theorem lev_open (N : ℕ) : IsOpen {x : AdelicRowVector K ι | Lev N x} := by
  simp only [Lev, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_integralFiniteAdeles₄.preimage (by fun_prop)
theorem den_one (y : FiniteAdeles₄ K) : ∃ N : ℕ, 0 < N ∧ (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K := by
  obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ex_f y
  obtain ⟨m, m1, a, ha⟩ := CellEstimates.exists_den q
  refine ⟨m, m1, ?_⟩
  have : (m : FiniteAdeles₄ K) * y = algebraMap K _ a - m * (algebraMap K _ q - y) := by rw [ha]; simp; ring
  rw [this]
  exact sub_mem (fun v => SymplecticTransfer.norm_toCompletion_integer_le_one a) (mul_mem (natCast_mem _ _) fun v => by simpa [ev_alg] using hq v)
theorem den_cpt {C : Set (FiniteAdeles₄ K)} (hC : IsCompact C) : ∃ N : ℕ, 0 < N ∧ ∀ y ∈ C, (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K := by
  have k : ∀ (a b : ℕ) (y : FiniteAdeles₄ K), (a : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K → ((a * b : ℕ) : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K := fun a b y h => by
    rw [Nat.cast_mul, mul_right_comm]; exact mul_mem h (natCast_mem _ _)
  obtain ⟨N, hN⟩ := hC.elim_directed_cover (fun N : ℕ+ => {y | ((N : ℕ) : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K})
    (fun N => isOpen_integralFiniteAdeles₄.preimage (by fun_prop))
    (fun y _ => let ⟨N, h, e⟩ := den_one y; mem_iUnion.2 ⟨⟨N, h⟩, e⟩)
    fun a b => ⟨a * b, fun y h => k _ _ y h, fun y h => by have := k _ a y h; rwa [mul_comm (b : ℕ)] at this⟩
  exact ⟨N, N.2, hN⟩
theorem lev_cpt {C : Set (AdelicRowVector K ι)} (hC : IsCompact C) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ C, Lev N x := by
  obtain ⟨N, h0, h⟩ := den_cpt (isCompact_iUnion fun i => hC.image (f := fun x : AdelicRowVector K ι => (x i).2) (by fun_prop))
  exact ⟨N, h0, fun x hx i => h _ (mem_iUnion.2 ⟨i, x, hx, rfl⟩)⟩
theorem act_bd {S : Set (GA K ι)} (hS : IsCompact S) : ∃ (c : ℝ) (M : ℕ), 1 ≤ c ∧ 0 < M ∧ ∀ g ∈ S, ∀ x,
    ‖inf (act x g)‖ ≤ c * ‖inf x‖ ∧ ∀ N, Lev N x → Lev (N * M) (act x g) := by
  have cc : Continuous fun g : GA K ι => (fun p : ι × ι => adelicMatrixHom₂ g p.1 p.2 : AdelicRowVector K (ι × ι)) :=
    continuous_pi fun p => LocalHarmonicAnalysis.FlathNumberField.continuous_vG.matrix_elem _ _
  obtain ⟨M, M0, hM⟩ := lev_cpt (hS.image cc)
  obtain ⟨b, hb⟩ := hS.bddAbove_image (inf_cont.comp cc).norm.continuousOn
  refine ⟨Fintype.card ι * |b| + 1, M, by linarith [show 0 ≤ Fintype.card ι * |b| by positivity], M0, fun g hg x =>
    ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_, fun N h j => ?_⟩⟩
  · have : inf (act x g) j = ∑ i, inf x i * (adelicMatrixHom₂ g i j).1 := Prod.fst_sum
    rw [this]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖inf x‖ * |b|) fun i _ => (norm_mul_le _ _).trans
      (mul_le_mul (norm_le_pi_norm _ i) (((norm_le_pi_norm _ (i, j)).trans (hb ⟨g, hg, rfl⟩)).trans (le_abs_self b))
        (norm_nonneg _) (norm_nonneg _))).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]; nlinarith [norm_nonneg (inf x)]
  · have : (act x g j).2 = ∑ i, (x i).2 * (adelicMatrixHom₂ g i j).2 := Prod.snd_sum
    rw [this, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact mul_mem (h i) (hM _ ⟨g, hg, rfl⟩ (i, j))
def box (N : ℕ) (r : ℝ) : Set (AdelicRowVector K ι) := {x | ‖inf x‖ ≤ r ∧ Lev N x}
theorem isCompact_finiteAdele_level {N : ℕ} (hN : 0 < N) : IsCompact {y : FiniteAdeles₄ K | (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K} := by
  have e : algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ * N = 1 := by
    rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), map_one]
  convert isCompact_integralFiniteAdeles₄.image (continuous_const_mul (algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹))
  ext y
  refine ⟨fun h => ⟨_, h, by simp only [← mul_assoc, e, one_mul]⟩, ?_⟩
  rintro ⟨z, h, rfl⟩
  show (N : FiniteAdeles₄ K) * (_ * z) ∈ IntegralFiniteAdeles₃ K
  rwa [← mul_assoc, mul_comm (N : FiniteAdeles₄ K), e, one_mul]
theorem box_cpt {N : ℕ} (hN : 0 < N) (r : ℝ) : IsCompact (box N r : Set (AdelicRowVector K ι)) := by
  refine (isCompact_univ_pi fun _ : ι => (isCompact_closedBall (0 : ArchimedeanCompletionProduct K) r).prod (isCompact_finiteAdele_level hN)).of_isClosed_subset
    ((isClosed_le inf_cont.norm continuous_const).inter ?_) fun x h i _ =>
      ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm (inf x) i).trans h.1), h.2 i⟩
  show IsClosed {x : AdelicRowVector K ι | Lev N x}
  simp only [Lev, Set.ofPred_forall]
  exact isClosed_iInter fun i => isCompact_integralFiniteAdeles₄.isClosed.preimage (by fun_prop)
theorem box_nhds (x : AdelicRowVector K ι) : ∃ N r, 0 < N ∧ box N r ∈ 𝓝 x := by
  obtain ⟨N, h0, h⟩ := lev_cpt (isCompact_singleton (x := x))
  exact ⟨N, ‖inf x‖ + 1, h0, inter_mem (inf_cont.norm.continuousAt.eventually (eventually_le_nhds (lt_add_one _)))
    ((lev_open N).mem_nhds (h x rfl))⟩
theorem finite_rv_mem_of_isCompact {C : Set (AdelicRowVector K ι)} (hC : IsCompact C) : {ξ : ι → K | rv ξ ∈ C}.Finite :=
  (Set.Finite.pi' fun i => K_discrete (hC.image (continuous_apply i))).subset fun ξ h i => ⟨_, h, rfl⟩
theorem inf_rationalVector_ne_zero {ξ : ι → K} (h : ξ ≠ 0) : inf (rv ξ) ≠ 0 := fun e => h (funext fun i =>
  ((RingHom.fst _ _).comp (φK K)).injective ((congrFun e i).trans (map_zero _).symm))
theorem norm_inf_rationalVector_lower_bound {N : ℕ} (hN : 0 < N) : ∃ δ > (0 : ℝ), ∀ ξ : ι → K, ξ ≠ 0 → Lev N (rv ξ) → δ ≤ ‖inf (rv ξ)‖ := by
  have f := (finite_rv_mem_of_isCompact (box_cpt (K := K) (ι := ι) hN 1)).subset (inter_subset_left (t := {ξ | ξ ≠ 0}))
  obtain ⟨δ, h0, h⟩ : ∃ δ > (0 : ℝ), ∀ ξ ∈ f.toFinset, δ ≤ ‖inf (rv ξ)‖ := by
    rcases f.toFinset.eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, by simp [e]⟩
    · obtain ⟨ξ, h1, h2⟩ := f.toFinset.exists_min_image (fun ξ => ‖inf (rv ξ)‖) e
      exact ⟨_, norm_pos_iff.2 (inf_rationalVector_ne_zero (f.mem_toFinset.1 h1).2), h2⟩
  refine ⟨min δ 1, lt_min h0 one_pos, fun ξ a b => ?_⟩
  by_cases e : ‖inf (rv ξ)‖ ≤ 1
  · exact (min_le_left _ _).trans (h ξ (f.mem_toFinset.2 ⟨⟨e, b⟩, a⟩))
  · exact (min_le_right _ _).trans (not_le.1 e).le
end RankinSelbergTheory
