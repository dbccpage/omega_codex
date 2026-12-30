import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Uniformisation.FourierTaylorExpansion
noncomputable section
open NumberField Filter Topology
open scoped Matrix
open ArtinSoluble.C.Zeta.EisensteinKronecker (chr tower tower_basis)
namespace ArtinSoluble.Z.K.ResidueDiscCover.FT
open ResidueDiscFormalGroup (At)
open CMTypeData.TowerAvatar (fl mat)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {L : Submodule ℤ (n × X.Φ → ℂ)} {G G' : (n × X.Φ → ℂ) → ℂ} {𝔾 : Grp k p} (Y : CoverType 𝔾 X.ι X.Φ X.conn)

theorem char_sum {I V R : Type} [AddCommMonoid V] [CommMonoid R] (ψ : AddChar V R) (s : Finset I) (f : I → V) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by induction s using Finset.cons_induction <;> simp [*, AddChar.map_add_eq_mul]

theorem val_comp (m : G ∈ A X n) (M : Matrix n n' k) (x : n' → 𝔾.G) :
    val Y x (fun z => G (mat X M *ᵥ z)) = val Y (fun i => ∑ j, algebraMap k (Af k) (M i j) • x j) G := by
  obtain ⟨N', g'⟩ := (good_at Y x).exists
  obtain ⟨N, g, le⟩ := ((good_at Y fun i => ∑ j, algebraMap k (Af k) (M i j) • x j).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun σ : k →+* ℂ => big p (‖X.ι (σ (M i j))‖ * p ^ N'))).exists
  refine eig_ind N m (fun y G m e => ?_) fun F _ G _ a b => by rw [map_add, ← a, ← b, ← map_add]; rfl
  have v := g'.val (y := y ᵥ* M) (comp_mem M m) (((tendsto_tower le).eventually e).mono fun l h z => by
    simp only [Matrix.mulVec_add, CMTypeData.TowerAvatar.mat_emb, h, chr, Matrix.dotProduct_mulVec])
  refine Val.uniq ?_ (g.val m e)
  choose f ef fa _ using exists_ringHom_padicEmb_idem_conn X
  have e1 : zco X Y (fun i => ∑ j, algebraMap k (Af k) (M i j) • x j) = (mat X M).map X.ι *ᵥ zco X Y x := by
    ext b
    simp [zco, mat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite X.ι, Y.q_smul, ef, fa,
      Finset.mul_sum, mul_left_comm, -neg_mul]
  have e2 : om X y ᵥ* (mat X M).map X.ι = om X (y ᵥ* M) := by
    ext b
    simp [om, mat, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite X.ι, Finset.mul_sum, mul_assoc]
  have e3 : ch Y y (fun i => ∑ j, algebraMap k (Af k) (M i j) • x j) = ch Y (y ᵥ* M) x := by
    simp only [ch, Matrix.vecMul, dotProduct, map_sum, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, char_sum, smul_smul, map_mul, mul_assoc]
    exact Finset.prod_comm
  rw [Val, tw, e1, e3, ← ser_comp _ _ (an m), dotProduct_comm, Matrix.dotProduct_mulVec, e2, dotProduct_comm]
  exact v

theorem tendsto_algebraMap_approxFilter (a : n → Af k) (i) : Tendsto (fun l => algebraMap k (Af k) (l i)) (fl X a) (𝓝 (X.b.val * a i)) := by
  have e (l : n → k) : X.co l i = X.b⁻¹.val * algebraMap k _ (l i) := rfl
  simpa only [e, Units.mul_inv_cancel_left] using (tendsto_pi_nhds.1 (tendsto_comap (f := X.co) (x := 𝓝 a)) i).const_mul X.b.val

theorem eventually_approxFilter_le_tower {a : n → Af k} (h : ∀ i, ∀ w ∉ X.conn, Ad.ev w (a i) = 0) : ∀ᶠ N in atTop, fl X a ≤ tower X n N := by
  choose f ef fa _ using exists_ringHom_padicEmb_idem_conn X
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun σ => big p ‖f σ (X.b.val * a i)‖] with N hN
  refine tower_basis.ge_iff.2 fun c hc => eventually_all.2 fun i => ?_
  refine (((tendsto_algebraMap_approxFilter a i).mul_const (algebraMap k _ c⁻¹)).eventually_mem (Ad.isOpen_integral_finiteAdeles₂.mem_nhds ?_)).mono fun l m => ?_
  · refine (Ad.mem_box_one (y := fun _ : Unit => _)).1 (Ad.mem_box.2 fun _ w _ => ?_) ()
    rw [Pi.zero_apply, sub_zero, map_one, Ad.val_eq]
    by_cases m : w ∈ X.conn
    swap; · simp [h i w m]
    obtain ⟨σ, hσ, ind⟩ := m
    obtain ⟨j, -, -, le, ej⟩ := padicEmb_spec ind
    have ej (a) : j (Ad.ev w a) = f σ a := (ej a).symm.trans (congrFun (ef σ) a)
    refine ((le _ 1).1 ?_).trans_eq (map_one _)
    rw [ej, map_mul, fa, norm_mul, map_inv₀, map_inv₀, norm_inv, hc σ hσ, map_one, norm_one]
    exact mul_inv_le_one_of_le₀ (hN i σ) (by positivity)
  · rw [← map_mul, ← div_eq_mul_inv] at m
    obtain ⟨z, e⟩ := Ad.of_alg_mem m
    exact e ▸ z.isIntegral_coe

theorem val_shift (m : G ∈ A X n) (a : zeroAt (n := n) X.connᶜ) (x) :
    ∀ᶠ l in fl X a.1, (fun z => G (z + emb X.Φ l)) ∈ A X n ∧ val Y x (fun z => G (z + emb X.Φ l)) = val Y (pts X Y a + x) G := by
  have ha : ∀ i, ∀ w ∉ X.conn, Ad.ev w (a.1 i) = 0 := a.2
  obtain ⟨N, g, g', le⟩ := ((good_at Y x).and ((good_at Y (pts X Y a + x)).and (eventually_approxFilter_le_tower ha))).exists
  refine eig_ind N m (fun y G m e => ?_) fun F _ G _ a b => (Eventually.and a b).mono fun l ⟨a, b⟩ =>
    ⟨(A X n).add_mem a.1 b.1, by rw [map_add, ← a.2, ← b.2, ← map_add]; rfl⟩
  filter_upwards [le e, (tendsto_finset_sum .univ fun i _ => (tendsto_algebraMap_approxFilter (X := X) a.1 i).const_mul (algebraMap k _ (y i))).eventually
    (psi_const.eventually_eq _)] with l h1 h2
  rw [show (fun z => G (z + emb X.Φ l)) = chr y l • G from funext h1, val_smul m]
  refine ⟨(A X n).smul_mem m _, Val.uniq ?_ (g'.val m e)⟩
  have e1 : zco X Y (pts X Y a + x) = zco X Y x := by ext; simp [zco, pts, Y.q_smul, Y.q_v]
  have e2 (i) : idem X.conn * (X.b.val * algebraMap k _ (y i) * a.1 i) = algebraMap k _ (y i) * (X.b.val * a.1 i) := Ad.ev_ext fun w => by
    simp only [map_mul, Ad.ev_idem]
    split_ifs with c
    · ring
    · simp [ha i w c]
  have e3 : X.ι (chr y l) * ch Y y (pts X Y a + x) = ch Y y x := by
    simp only [ch, Pi.add_apply, pts, smul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib, smul_smul, Y.E_v, e2]
    simp only [← map_mul, ← map_sum] at h2
    rw [← map_prod, ← char_sum (psi k), ← h2, psi_algebraMap, ← mul_assoc, ← map_mul, chr, dotProduct, ← Complex.exp_add, add_neg_cancel]
    simp
  rw [Val, e1, mul_right_comm (X.ι _), e3, mul_comm (ch ..)]
  exact g.val m e

structure Tay (G : (n × X.Φ → ℂ) → ℂ) (v : (n → 𝔾.G) → ℂ_[p]) : Prop where
  analyticAtZero₂ : AnalyticAt ℂ G 0
  sm : ∃ B, ∀ᶠ C : ℝ in atTop, ∀ ζ, HasGeometricBound (‖ζ‖ * C) B (ser X.ι ζ G)
  has : ∀ᶠ x in 𝔾.nhd n, Has (ser X.ι (zco X Y x) G) (v x)

variable {Y} {v v' : (n → 𝔾.G) → ℂ_[p]}

theorem Tay.add : Tay Y G v → Tay Y G' v' → Tay Y (G + G') (v + v') := fun ⟨a, ⟨B, s⟩, h⟩ ⟨a', ⟨B', s'⟩, h'⟩ =>
  ⟨a.add a', ⟨B + B', (s.and s').mono fun _ h ζ => by rw [ser_add a a']; exact (h.1 ζ).add (h.2 ζ)⟩,
    (h.and h').mono fun _ h => by rw [ser_add a a']; exact h.1.add h.2⟩

theorem Tay.mul : Tay Y G v → Tay Y G' v' → Tay Y (G * G') (v * v') := fun ⟨a, ⟨B, s⟩, h⟩ ⟨a', ⟨B', s'⟩, h'⟩ =>
  ⟨a.mul a', ⟨B * B', (s.and s').mono fun _ h ζ => by rw [ser_mul a a']; exact (h.1 ζ).mul (h.2 ζ)⟩,
    (h.and h').mono fun _ h => by rw [ser_mul a a']; exact h.1.mul h.2⟩

variable (Y)

theorem tay_val (m : G ∈ A X n) : Tay Y G (val Y · G) := by
  obtain ⟨N, g, s⟩ := ((good n Y (ρ := 2⁻¹) (by norm_num)).and (eventually_coeffBound_twist_of_eigen X n one_pos)).exists
  refine eig_ind N m (fun y G m e => ?_) fun F _ G _ a b => by simp only [map_add]; exact a.add b
  obtain ⟨B, hB⟩ := exists_coeffBound_twist_of_eigen m e
  refine ⟨an m, ⟨B * 1, ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (p * ‖om X y‖)] with C c1 c2 ζ
    have l : ‖ζ ⬝ᵥ om X y‖ ≤ ‖ζ‖ * ‖om X y‖ := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ =>
      norm_mul_le_of_le (norm_le_pi_norm _ b) (norm_le_pi_norm _ b)
    have := ((hB (s ζ)).mono (ρ' := ‖ζ‖ * C) (by positivity) (by gcongr)).mul ((sm_prime_mul_norm_es (p := p) (ζ ⬝ᵥ om X y)).mono (by positivity)
      (by grw [l, mul_left_comm, c2]))
    rwa [tw, mul_assoc, ← expSeries_add₄, neg_add_cancel, expSeries_zero₄, mul_one (ser X.ι ζ G)] at this
  have t (a i) := cont_proj (n := n) (hol_E Y a) i
  simp only [smul_zero, AddChar.map_zero_eq_one] at t
  filter_upwards [(tendsto_comap (f := (𝔾.ProductDisc n).rad)).eventually (ge_mem_nhds (show (0 : ℝ) < 2⁻¹ by norm_num)),
    eventually_all.2 fun i => (t (X.b.val * algebraMap k _ ((-y) i)) i).eventually eventually_has_es_padicLog] with x h1 h2
  simpa [Val, tw] using ((g x h1).val m e).mul (val_one (y := -y) h2) m (one_mem _)

theorem tay_poly (P : MvPolynomial (n × X.Φ) ℂ) : Tay Y (fun z => P.eval z) fun x => P.eval₂ X.ι (zco X Y x) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [val_C] using tay_val Y (G := fun _ => a) ((A X n).algebraMap_mem a)
  | add _ _ a b => simp only [map_add, MvPolynomial.eval₂_add]; exact a.add b
  | mul_X _ b h =>
    simp only [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval_X, MvPolynomial.eval₂_X]
    refine h.mul (G' := (· b)) (v' := (zco X Y · b)) ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) b).analyticAt _,
      ⟨1, (eventually_ge_atTop 1).mono fun C l ζ m => ?_⟩, .of_forall fun x => ?_⟩ <;> simp only [ser_coord, Has, PowerSeries.coeff_monomial]
    · split_ifs with e
      · simpa [e] using (norm_le_pi_norm ζ b).trans (le_mul_of_one_le_right (norm_nonneg _) l)
      · rw [norm_zero]; positivity
    · exact hasSum_ite_eq 1 _

variable {Y} in
theorem Tay.isBigO (h : Tay Y G v) {r : ℕ} (o : G =O[𝓝 0] (‖·‖ ^ r)) : v =O[𝔾.nhd n] fun x => ‖(logs X Y · x)‖ ^ r := by
  obtain ⟨a, ⟨B, s⟩, h⟩ := h
  obtain ⟨C, s, C0⟩ := (s.and (eventually_ge_atTop 0)).exists
  have z : zco X Y =O[𝔾.nhd n] fun x => (logs X Y · x) := Asymptotics.isBigO_pi.2 fun b =>
    (Asymptotics.isBigO_of_le _ fun x => le_of_eq_of_le (by simp [logs]) (norm_le_pi_norm _ ((X.ord n).symm b))).const_mul_left _
  have t := (z.trans_tendsto (tendsto_pi_nhds.2 fun i => by
    simpa [logs] using cont_proj (Y.q_mem (X.ord n i).2) (X.ord n i).1)).norm.mul_const C
  refine (Asymptotics.IsBigO.of_bound (B * C ^ r) ?_).trans (z.norm_norm.pow r)
  filter_upwards [h, t.eventually (ge_mem_nhds (show _ < 1 by simp))] with x h l
  have := (s _).tail (by positivity) l h r
  rw [Finset.sum_eq_zero fun m l => coeff_eq_zero a o (Finset.mem_range.1 l), sub_zero] at this
  exact this.trans_eq (by rw [norm_pow, norm_norm]; ring)

end ArtinSoluble.Z.K.ResidueDiscCover.FT
