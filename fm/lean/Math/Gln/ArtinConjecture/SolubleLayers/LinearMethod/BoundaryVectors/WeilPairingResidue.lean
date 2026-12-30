import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.LatticePeriodicity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FourierPeriodicResidue
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ThinOrders
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorRules
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
noncomputable section
open Filter Topology Function Matrix
namespace ArtinSoluble.L.Vec
open C.Rec Loc
namespace Val
open Res
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  (F : Model 𝔈 K)

theorem coord_mem (e : F.Idx N → Two N F) (s σ r c) : (fun x => F.coord s σ (x ∘ e) r c) ∈ (𝔈.disc (Two N F)).hol := by
  convert ((𝔈.isMor_lin (.of fun i j => if e i = j then 1 else 0)).mono le_top).comp_mem (F.coord_mem s σ r c) using 2 with x
  exact congrArg (F.coord s σ · r c) (by ext; simp [Curve.lin])

variable (N) in
theorem exists_Δ : ∃ d : (𝔈.disc (Two N F)).hol, d.1 = Δ F ∧ ∀ (𝒱 : Weight N) w u t v, num₂ F 𝒱 w u t v ∈ locAt _ d := by
  let A (e s i) : Matrix (Fin N) (Fin N) (𝔈.disc (Two N F)).hol := .of fun r c => ⟨_, coord_mem F e s (F.emb (!s, i)) r c⟩
  have key (e s) (d) (hd : ∀ i, (A e s i).det ∣ d) (f) (w : Emb p K → ℕ) : (fun x => F.num s f (fun σ => w σ) (x ∘ e)) ∈ locAt _ d := by
    have h1 (i) : (fun x => (F.coord s (F.emb (!s, i)) (x ∘ e)).det⁻¹) ∈ locAt _ d := by
      convert inv_mem_locAt (hd i) using 2 with x
      exact congrArg _ ((at' x).map_det (A e s i)).symm
    simp only [Model.num, _root_.zpow_neg, zpow_natCast, ← inv_pow]
    rw [← Finset.prod_fn]
    refine prod_mem fun i _ => mul_mem (a := fun x => (f _).eval _) ?_ (pow_mem (h1 i) _)
    induction f (F.emb (!s, i)) using MvPolynomial.induction_on with
    | C c => simpa using hol_le_locAt d (Disc.ReciprocityFractions.cmem c)
    | add P Q h k => simp only [map_add]; exact add_mem h k
    | mul_X P l h =>
      simp only [map_mul, MvPolynomial.eval_X, inv_def, Ring.inverse_eq_inv] at h ⊢
      refine mul_mem h (mul_mem (b := fun x => adjugate _ l.1 l.2) (h1 i) ?_)
      convert hol_le_locAt d ((A e s i).adjugate l.1 l.2).2 using 2 with x
      exact (congrFun₂ ((at' x).map_adjugate (A e s i)) l.1 l.2).symm
  refine ⟨(∏ i, (A .inr false i).det ^ N) * ∏ i, (A .inl true i).det ^ N, funext fun x => ?_, fun 𝒱 w u t v => ?_⟩
  · rw [show ∀ d : (𝔈.disc (Two N F)).hol, d.1 x = at' x d from fun _ => rfl]
    simp only [map_mul, map_prod, map_pow, RingHom.map_det]; rfl
  have dv (e s i) : (A e s i).det ∣ ∏ i, (A e s i).det ^ N :=
    (dvd_pow_self _ (N_ne 𝒱)).trans (Finset.dvd_prod_of_mem (fun i => (A e s i).det ^ N) (Finset.mem_univ i))
  exact mul_mem (key .inl true _ (fun i => (dv _ _ i).mul_left _) (entry 𝒱 t v) fun σ => w σ + N)
    (key .inr false _ (fun i => (dv _ _ i).mul_right _) (entry 𝒱 u t) fun σ => w σ + N)

variable {F} (𝔉 : Frame N F) (j m : ℕ)

theorem isMor : (𝔈.disc (Two N F)).IsMor (𝔈.disc (Two N F)) ⊤ (𝔈.lin (𝔉.change m)) := (𝔈.isMor_lin _).mono le_top

theorem row_mem (κ : Mat K N) (l) : (fun x => row F x κ l) ∈ (𝔈.disc (Two N F)).hol := by
  rcases l with l | l <;> simp only [row_inl, row_inr, mul_apply] <;> rw [← Finset.sum_fn]
  exacts [sum_mem fun _ _ => mul_mem (coord_mem F _ _ _ _ _) (Disc.ReciprocityFractions.cmem _), sum_mem fun _ _ => mul_mem (Disc.ReciprocityFractions.cmem _) (coord_mem F _ _ _ _ _)]

def holomorphicRowMatrix : Matrix (Two N F) (Two N F) (𝔈.disc (Two N F)).hol :=
  .of fun i l => ⟨_, (isMor 𝔉 m).comp_mem (row_mem (((p : ℚ_[p]) ^ (2 * m))⁻¹ • 𝔉.b₀ i) l)⟩

def holomorphicDenominator (l : Two N F) : (𝔈.disc (Two N F)).hol := ⟨_, (𝔉.isZeros m).mem l⟩

theorem at_holomorphicRowMatrix (x i l) : at' x (holomorphicRowMatrix 𝔉 m i l) = row F (𝔈.lin (𝔉.change m) x) (((p : ℚ_[p]) ^ (2 * m))⁻¹ • 𝔉.b₀ i) l := rfl

theorem padicLog_eq_row_dotProduct_denominator (κ : Mat K N) (x) :
    P.padicLogarithm (𝔉.E κ x) = row F (𝔈.lin (𝔉.change m) x) (((p : ℚ_[p]) ^ (2 * m))⁻¹ • κ) ⬝ᵥ at' x ∘ holomorphicDenominator 𝔉 m := by
  rw [𝔉.padicLog_eq_sum_trace_div m, ← row_den, map_smul, smul_dotProduct, Algebra.smul_def, map_inv₀, map_pow, map_natCast, inv_mul_eq_div]; rfl

theorem vecMul_holomorphicRowMatrix (c : Two N F → ℚ_[p]) (x) : (fun i => algebraMap ℚ_[p] ℂ_[p] (c i)) ᵥ* (holomorphicRowMatrix 𝔉 m).map (at' x) =
    row F (𝔈.lin (𝔉.change m) x) (((p : ℚ_[p]) ^ (2 * m))⁻¹ • ∑ i, c i • 𝔉.b₀ i) := by
  ext l
  rw [Finset.smul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm, map_smul, Pi.smul_apply, Algebra.smul_def (c i)]; rfl

theorem exists_k₀ : ∃ k : Two N F → ℚ_[p], ∑ i, k i • 𝔉.b₀ i = ((p : ℚ_[p]) ^ (2 * j))⁻¹ • 1 := by
  rw [← Submodule.mem_span_range_iff_exists_fun, 𝔉.linearIndependent.span_eq_top_of_card_eq_finrank']
  · trivial
  rw [Module.finrank_matrix, F.finrank_eq]; simp; ring

def ord : Set (Mat K N × Mat K N) := {k | (∀ l, ‖𝔉.co k.1 l‖ ≤ 1) ∧ ∀ l, ‖𝔉.co k.2 l‖ ≤ 1}

theorem pre_box : 𝔉.pt m ⁻¹' box (𝔈.disc (Two N F)) (radii p _ (cyc p m ^ (2 / 3 : ℝ))) = ord 𝔉 :=
  Set.ext (𝔉.pt_mem_box_iff m (by norm_num) (by norm_num))

theorem ord_compact : IsCompact (ord 𝔉) ∧ IsOpen (ord 𝔉) := by
  have : ProperSpace (Q2 p) := FiniteDimensional.proper ℚ_[p] _
  let e := 𝔉.co.toContinuousLinearEquiv.toHomeomorph
  let S : Set (F.Idx N → Q2 p) := Set.univ.pi fun _ => Metric.closedBall 0 1
  have h1 : IsCompact (e ⁻¹' S) := e.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have h2 : IsOpen (e ⁻¹' S) := e.isOpen_preimage.2 (isOpen_set_pi Set.finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall _ one_ne_zero)
  rw [show ord 𝔉 = (e ⁻¹' S) ×ˢ (e ⁻¹' S) by ext; simp only [S, Set.mem_prod, Set.mem_preimage, Set.mem_univ_pi, mem_closedBall_zero_iff]; rfl]
  exact ⟨h1.prod h1, h2.prod h2⟩

theorem radii_lt {ι : Type} {a b : ℝ} (h : a < b) (i) : radii p ι (cyc p m ^ b) i < radii p ι (cyc p m ^ a) i := by
  have := NeZero.pos p
  rcases i with i | i <;>
    exact Real.rpow_lt_rpow (Real.rpow_nonneg (cyc_pos m).le _) (Real.rpow_lt_rpow_of_exponent_gt (cyc_pos m) (cyc_lt m) h) (by positivity)

def holomorphicWeilPairing (Γ : Matrix (F.Idx N) (F.Idx N) (Q2 p)) : (𝔈.disc (Two N F)).hol := ⟨weil 𝔈 Γ, Disc.holIn_mono le_top (weil_mem 𝔈 Γ)⟩

variable {m} (hm : 1 ≤ m) {T : ℂ_[p]} (hT : ‖T‖ = cyc p m)

def setting : Res.Setting (𝔈.disc (Two N F)) (radii p _ (cyc p m ^ (3 / 4 : ℝ))) (Mat K N × Mat K N) where
  ρ' := radii p _ (cyc p m ^ (2 / 3 : ℝ))
  rad := isRad_radii (Real.rpow_pos_of_pos (cyc_pos m) _) (Real.rpow_lt_one (cyc_pos m).le (cyc_lt m) (by norm_num))
  rad' := isRad_radii (Real.rpow_pos_of_pos (cyc_pos m) _) (Real.rpow_lt_one (cyc_pos m).le (cyc_lt m) (by norm_num))
  lt := radii_lt m (by norm_num)
  f := holomorphicDenominator 𝔉 m
  v := 𝔉.pt m
  ok := by
    rw [pre_box]
    obtain ⟨h1, h2⟩ := ord_compact 𝔉
    exact ⟨𝔉.isZeros m, (LocallyConstant.charFn ℂ_[p] ⟨h1.isClosed, h2⟩).isLocallyConstant,
      .intro h1 fun _ h => Set.indicator_of_notMem h _, one_mem _, one_mem _, by simp⟩
  gap a h i := ((𝔉.pt_mem_box_iff m (e := 1) (by norm_num) le_rfl a).2 ((pre_box 𝔉 m).le h) i).trans_lt (radii_lt m (by norm_num) i)
  W i := holomorphicWeilPairing (Sum.elim 𝔉.γ (fun l => 𝔉.ω • 𝔉.γ l) i)
  W₀ := ⟨𝔉.E (-((p : ℚ_[p]) ^ (2 * j))⁻¹ • 1), (holomorphicWeilPairing _).2⟩
  A := holomorphicRowMatrix 𝔉 m
  k₀ i := algebraMap ℚ_[p] ℂ_[p] ((exists_k₀ 𝔉 j).choose i)
  near _ := norm_weil_sub_one 𝔈 _
  near₀ := norm_weil_sub_one 𝔈 _
  log i x := by
    change P.padicLogarithm (WeilPairingCoordinate 𝔈 𝔉.ω 𝔉.γ i x) = _
    rw [𝔉.weilPairingCoordinate_eq_basis, padicLog_eq_row_dotProduct_denominator 𝔉 m, RingHom.map_mulVec]; rfl
  log₀ x := by
    refine (padicLog_eq_row_dotProduct_denominator 𝔉 m _ x).trans ?_
    rw [neg_smul, smul_neg, map_neg, neg_dotProduct, map_neg, RingHom.map_dotProduct]
    conv_lhs => rw [← (exists_k₀ 𝔉 j).choose_spec, ← vecMul_holomorphicRowMatrix, ← dotProduct_mulVec]
    exact congrArg (fun v => -(_ ⬝ᵥ v)) (funext fun i => (RingHom.map_mulVec ..).symm)
  z := centre 𝔉.o T
  s := cyc p m ^ (p ^ 3 + 1)
  pos := pow_pos (cyc_pos m) _
  det := by
    refine ⟨_, norm_pos_iff.2 (det_jacobian_ne_zero (idx N F) (b := fun i => ((p : ℚ_[p]) ^ (2 * m))⁻¹ • 𝔉.b₀ i)
      (𝔉.linearIndependent.units_smul fun _ => .mk0 _ (by simp [NeZero.ne p]))), fun x hx hW => ?_⟩
    have := 𝔉.norm_det_coord hm hT hx fun i => (hW i).trans_lt ((pow_lt_self_of_lt_one₀ (cyc_pos m) (cyc_lt m) (by simp [NeZero.pos p])).trans_eq hT.symm)
    rw [show at' x (holomorphicRowMatrix 𝔉 m).det = _ from ((at' x).map_det _).trans (det_row F (𝔈.lin (𝔉.change m) x) fun i => ((p : ℚ_[p]) ^ (2 * m))⁻¹ • 𝔉.b₀ i)]
    simp [Δ, cx, cy, this]

theorem scale (κ : Mat K N) : ((p : ℚ_[p]) ^ (2 * m))⁻¹ • κ = ((p : ℚ_[p]) ^ (2 * (m + j)))⁻¹ • (p : ℚ_[p]) ^ (2 * j) • κ := by
  have : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  rw [smul_smul]; congr 1; field_simp; ring

theorem setting_det (x) : at' x (setting 𝔉 j hm hT).A.det =
    ((p : ℂ_[p]) ^ (2 * (m + j)))⁻¹ ^ Fintype.card (Two N F) * (jacobian (idx N F) (𝔉.b j)).det * Δ F (𝔈.lin (𝔉.change m) x) := by
  rw [RingHom.map_det, mul_assoc, ← det_row, ← det_smul]
  congr 1; ext i l
  refine (at_holomorphicRowMatrix 𝔉 m x i l).trans ?_
  rw [scale j, map_smul, Pi.smul_apply, Algebra.smul_def, map_inv₀, map_pow, map_natCast]; rfl

theorem setting_vec (k : Two N F → ℕ) (x) : ((setting 𝔉 j hm hT).k₀ + fun i => (k i : ℂ_[p])) ᵥ* (setting 𝔉 j hm hT).A.map (at' x) =
    row F (𝔈.lin (𝔉.change m) x) (((p : ℚ_[p]) ^ (2 * (m + j)))⁻¹ • latPt (𝔉.b j) k) := by
  have := vecMul_holomorphicRowMatrix 𝔉 m (fun i => (exists_k₀ 𝔉 j).choose i + k i) x
  simp only [map_add, map_natCast, add_smul, Finset.sum_add_distrib, (exists_k₀ 𝔉 j).choose_spec, Nat.cast_smul_eq_nsmul] at this
  refine this.trans (congrArg _ ((scale j _).trans (congrArg _ ?_)))
  rw [smul_add, smul_inv_smul₀ (pow_ne_zero _ (NeZero.ne _)), Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => smul_comm ..)

theorem setting_W (i k) : at' ((setting 𝔉 j hm hT).v k) ((setting 𝔉 j hm hT).W i) =
    ex 𝔈 (Algebra.trace ℚ_[p] K (𝔉.b₀ i * (k.1 * k.2)).trace / (p : ℚ_[p]) ^ (2 * m)) :=
  (congrFun (𝔉.weilPairingCoordinate_eq_basis i) _).trans (𝔉.E_pt m _ k)

variable (𝔈) in
def exC : AddChar ℚ_[p] ℂ_[p] where
  toFun := ex 𝔈
  map_zero_eq_one' := FarTwistSite.ex_eq_one.2 (by simp)
  map_add_eq_mul' a b := by simp only [ex, ofAdd_add, map_mul, Units.val_mul]; exact map_mul (algebraMap (PadicAlgCl p) ℂ_[p]) _ _

theorem ex_eq (a : ℚ_[p]) : ex 𝔈 a = exC 𝔈 a := rfl

theorem setting_pow : ∀ᶠ M : ℕ in atTop, ∀ i, ∀ k ∈ ord 𝔉, at' ((setting 𝔉 j hm hT).v k) ((setting 𝔉 j hm hT).W i) ^ p ^ M = 1 := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨B, hB⟩ := (ord_compact 𝔉).1.exists_bound_of_continuousOn
    (f := fun k => Algebra.trace ℚ_[p] K (𝔉.b₀ i * (k.1 * k.2)).trace / (p : ℚ_[p]) ^ (2 * m))
    (((Algebra.trace ℚ_[p] K).continuous_of_finiteDimensional.comp (Continuous.matrix_trace (by fun_prop))).div_const _).continuousOn
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.mul_const B).eventually_le_const
    (u := 1) (by simp)] with M hM k hk
  rw [setting_W, ex_eq, ← AddChar.map_nsmul_eq_pow, ← ex_eq, FarTwistSite.ex_eq_one, nsmul_eq_mul, Nat.cast_pow]
  exact (norm_mul_le_of_le le_rfl (hB k hk)).trans hM

theorem setting_Ψ (M : ℕ) (h : (Two N F → ℕ) → ℂ_[p]) (a) : (setting 𝔉 j hm hT).Ψ (fun ζ => avg M fun k => h k * ∏ i, (ζ i)⁻¹ ^ k i) a =
    avg M (fun k => h k * ex 𝔈 (-(Algebra.trace ℚ_[p] K (latPt (𝔉.b j) k * (a.1 * a.2)).trace / (p : ℚ_[p]) ^ (2 * (m + j))))) *
      (ord 𝔉).indicator 1 a := by
  rw [← pre_box 𝔉 m]
  refine congrArg₂ (fun a b : ℂ_[p] => a * b) ?_ rfl
  simp only [avg, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg₂ (fun a b : ℂ_[p] => a / b) (Finset.sum_congr rfl fun k _ => ?_) rfl
  rw [mul_left_comm, show at' ((setting 𝔉 j hm hT).v a) (setting 𝔉 j hm hT).W₀ = _ from 𝔉.E_pt m _ a]
  have hs (f : Two N F → ℚ_[p]) : ∏ i, exC 𝔈 (f i) = exC 𝔈 (∑ i, f i) := (map_prod (exC 𝔈).toMonoidHom (fun i => .ofAdd (f i)) _).symm
  simp only [setting_W, ex_eq, ← AddChar.map_neg_eq_inv, ← AddChar.map_nsmul_eq_pow, hs, ← AddChar.map_add_eq_mul]
  congr 2
  have : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  simp only [latPt, Frame.b, add_mul, Finset.sum_mul, smul_mul_assoc, trace_add, trace_sum, trace_smul, map_add, map_sum, map_nsmul, map_smul]
  simp only [add_div, neg_add, Finset.sum_div, ← Finset.sum_neg_distrib, smul_eq_mul, nsmul_eq_mul]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_) <;> field_simp <;> ring

end Val

end ArtinSoluble.L.Vec
