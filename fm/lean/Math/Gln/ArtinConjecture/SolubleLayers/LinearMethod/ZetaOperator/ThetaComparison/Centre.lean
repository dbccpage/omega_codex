import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Operator
noncomputable section
open Matrix
namespace ArtinSoluble.L.Op.ThetaComparison
set_option linter.unusedSectionVars false
open Loc
open C.Rec (Pole M)
open Z.K (cob push)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK)
open ArtinSoluble.L.Op.Ker (Data)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) (s : Bool)
  {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ}
open Filter Topology

variable (X F N 𝔭) in
theorem mulMat_scalar : X.mulMat F 1 (GeneralLinearGroup.scalar (Fin N) (up K (𝔭.b s))) = diagonal fun _ => 𝔭.u s := by
  have e (v) : X.π v (up K (𝔭.b s)).val = IntermediateField.inclusion (F v).le (𝔭.u s) := Subtype.ext <|
    tendsto_nhds_unique (((X.cont v).subtype_val.tendsto _).comp (tendsto_up (𝔭.b s)))
      (((continuous_subtype_val.tendsto _).comp (𝔭.tendsto_u s)).congr fun x => (Q.coe_e x).trans (X.base v x).symm)
  refine (congrArg blockDiagonal' (funext fun v => ?_)).trans (blockDiagonal'_diagonal fun _ _ => 𝔭.u s)
  show (F v).mulMat ((1 : AdelicMatrix K N).map _) ((diagonal fun _ => (up K (𝔭.b s)).val).map _) = _
  rw [Matrix.map_one _ (map_zero _) (map_one _), diagonal_map (map_zero _), e]
  refine ext_of_mulVec_single fun j => ?_
  obtain ⟨l, h⟩ := (F v).vec_bijective.2 (Pi.single j 1)
  rw [← h, Model.mulMat_vec]
  funext i
  rw [mulVec_diagonal, Model.vec, mul_diagonal, mul_comm, Model.repr_inclusion_mul, one_mul]; rfl

variable {𝔠 : Cut p} {S : Set (RamanujanSelberg.Pl K)} {φ : AdelicMatrix K N → ℂ}

variable (Q) in
theorem isReg_map (h : IsReg 𝔠 S φ) : IsReg 𝔠 S (Q.ι ∘ φ) where
  finite := h.finite
  sub := h.sub
  smooth := h.smooth.comp _
  off_p x := congrArg Q.ι (h.off_p x)
  compact := h.compact.imp fun _ c => ⟨c.1, fun x n => c.2 x (ne_zero_of_map n)⟩
  unit x n := h.unit x (ne_zero_of_map n)
  supp := h.supp
  freq := h.freq.imp fun _ c => ⟨c.1, fun r n => by
    obtain ⟨r, n, u, a, b⟩ := c.2 r n
    exact ⟨r, n, u, fun i => ⟨(a i).1, (a i).2.comp _⟩, fun x => by simp only [Function.comp_apply, ← map_sum, b, map_zero]⟩⟩

theorem isRay_one : IsRay S (1 : (FiniteAdeles₈ K)ˣ → ℂ_[p]) := .of_forall fun _ _ => rfl

variable {n : ℕ} {ψ : Fin n → (Idx F N → k) → ℤ} {c : Fin n → ℂ} (h : IsReg 𝔠 S φ)
  (g : ∀ i, Good 𝔠 (insert ⊥ (.range fun γ => (Z.vx γ).U)) (ψ i))
  (e : ∀ l, φ ((Z.basis.equivFun.symm l).map (algebraMap K (FiniteAdeles₈ K))) = ∑ i, ψ i l • c i)

include h g e in
theorem coef_centre (τ α) : Z.coef 𝔠 S 1 (Q.ι ∘ φ) τ 1 (GeneralLinearGroup.scalar _ (up K (𝔭.b s))) α =
    ∑ i, M.pair (Z.κ 𝔠 (τ.map Z.vx) (dil (𝔭.b s).val (ψ i))) (𝔈.pull (diagonal fun _ => 𝔭.u s) (𝔈.pull Z.chart (.single α))) * Q.ι (c i) := by
  have U := LocalModelAction.isUnit_diagonal fun _ : Idx F N => norm_ne_zero_iff.1 ((𝔭.norm_u s).trans_ne one_ne_zero)
  have hκ := Z.isKernel 𝔠
  have sub : subs FramedVertex.U (τ.map Z.vx) ⊆ insert ⊥ (.range fun γ => (Z.vx γ).U) :=
    Set.image_subset_iff.2 (List.forall_mem_map.2 fun γ _ => .inr ⟨γ, rfl⟩)
  rw [← ContinuousLinearMap.mul_apply, ← 𝔈.pull_mul Z.isUnit_chart U, Zeta.coef, inv_one, mulMat_scalar,
    show diagonal (fun _ => 𝔭.u s) * Z.chart = Z.chart * diagonal fun _ => 𝔭.u s from (scalar_commute (𝔭.u s) (.all _) _).eq]
  replace U := Z.isUnit_chart.mul U
  generalize Z.chart * diagonal (fun _ => 𝔭.u s) = A at U
  rw [← extend_eq (f := fun ψ => M.pair (Z.κ 𝔠 (τ.map Z.vx) ψ) (𝔈.pull A (.single α)))
    (fun φ ψ a b => by rw [hκ.add _ φ ψ a b]; exact map_add (Ker.Dual.ev _) (Ker.lift hκ.1 _ φ) (Ker.lift hκ.1 _ ψ))
    fun i => ((g i).mono le_rfl sub).dil (𝔭.b s)]
  refine congrArg₂ _ (funext fun ψ => ?_) (funext fun l => ?_)
  · exact Function.invFun_eq (f := (Subtype.val : Witt p → _)) ⟨⟨_, tsum_mem (s := Witt p) isClosed_closure fun c => mul_mem (hκ.witt _ _ c)
      (Ker.W2_le_witt ((𝔈.isAdic_lin U).isOver (𝔈.isMor_lin _) α c))⟩, rfl⟩
  have one (x : AdelicMatrix K N) : ext0 (fun _ : FiniteAdelicGeneralLinear₂ K N => (1 : ℂ_[p])) (pr S x) * Q.ι (φ x) = Q.ι (φ x) := by
    by_cases n : φ x = 0
    · simp [n]
    · rw [← (h.unit x n).unit_spec, LocalModelProperties.extendByZeroFromUnits_val, one_mul]
  refine (one _).trans ?_
  rw [Units.val_one, one_mul]
  have cont (x : AdelicMatrix K N) : Continuous fun y : FiniteAdeles₈ K => x * diagonal fun _ : Fin N => y := by fun_prop
  obtain ⟨y, h1, h2⟩ := (((tendsto_up (𝔭.b s)).eventually
    ((h.smooth.comp_continuous (cont ((Z.basis.equivFun.symm l).map (algebraMap K (FiniteAdeles₈ K))))).eventually_eq _)).and
    (eventually_all.2 fun i => (g i).tame.eventually_dil (𝔭.b s).val l)).exists
  refine (congrArg Q.ι ((h1.symm.trans (congrArg φ (Matrix.ext fun i j => ?_))).trans (e (y • l)))).trans (by simp [h2])
  beta_reduce
  rw [mul_diagonal, map_smul, Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, Algebra.smul_def, map_mul, mul_comm]

include h g e in
theorem ker_centre {δ : Type} [Fintype δ] [DecidableEq δ] {t : Pole p (Idx F N) → Matrix δ δ ℂ_[p]} (ht : Null t) {W : M p (Idx F N)} {a b}
    (hW : ∀ α, W α = t α a b) (τ) : Z.ker 𝔠 S 1 (Q.ι ∘ φ) t τ 1 (GeneralLinearGroup.scalar _ (up K (𝔭.b s))) a b = ∑ i, Q.ι (c i) *
      M.pair (fun α => M.pair (Z.κ 𝔠 (τ.map Z.vx) (dil (𝔭.b s).val (ψ i))) (𝔈.pull (diagonal fun _ => 𝔭.u s) (.single α))) (𝔈.pull Z.chart W) := by
  refine (Pi.hasSum.1 (Pi.hasSum.1 (Z.hasSum_ker (isReg_map Q h) isRay_one ht τ 1 _) a) b).unique ?_
  simp only [Matrix.smul_apply, coef_centre Z s h g e, ← hW, smul_eq_mul, Finset.sum_mul]
  refine hasSum_sum fun i _ => ?_
  obtain ⟨L, hL⟩ := Ker.exists_pair ((Z.isKernel 𝔠).witt (τ.map Z.vx) (dil (𝔭.b s).val (ψ i)))
  rw [hL]
  generalize 𝔈.pull (diagonal fun _ : Idx F N => 𝔭.u s) = A
  have H (L : M p (Idx F N) →L[ℂ_[p]] ℂ_[p]) (W : M p (Idx F N)) : HasSum (fun α => L (.single α) * W α) (L W) := by
    simpa [mul_comm] using L.hasSum W.hasSum_single
  rw [show M.pair (fun α => L (A (.single α))) _ = _ from (H (L ∘L A) _).tsum_eq]
  exact ((H (L ∘L A ∘L 𝔈.pull Z.chart) W).mul_left (Q.ι (c i))).congr_fun fun α => by simp only [ContinuousLinearMap.comp_apply]; ring

def placeTensorMatrix (A : ∀ v, 𝒱.End (𝒦 v) ℂ_[p]) : Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p] := .of fun x y => ∏ v, A v (x ⟨v, ·⟩) (y ⟨v, ·⟩)

theorem placeTensorMatrix_mul (A B : ∀ v, 𝒱.End (𝒦 v) ℂ_[p]) : placeTensorMatrix A * placeTensorMatrix B = placeTensorMatrix fun v => A v * B v := by
  ext x y
  simp only [placeTensorMatrix, mul_apply, of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => 𝒱.d) _ _ fun _ => rfl

variable (X 𝒱 w) in
def tw (a : FiniteAdelicGeneralLinear₂ K N) := placeTensorMatrix fun v => 𝒱.loc (algHom (w ⟨v, ·⟩)) (a.map (X.π v))

theorem tw_eq (a : FiniteAdelicGeneralLinear₂ K N) : (∏ σ : AllEmbeddings 𝒦, embIn ℂ_[p] σ.2 (X.π σ.1 a.val.det) ^ w σ) • X.rep 𝒱 a = tw X 𝒱 w a := by
  ext x y
  refine .trans (congrArg₂ (· * ·) ?_ ((one_mul _).trans (Fintype.prod_sigma fun σ : AllEmbeddings 𝒦 =>
    𝒱.rep (a.map ((embIn ℂ_[p] σ.2).comp (X.π σ.1))) (x σ) (y σ)))) Finset.prod_mul_distrib.symm
  rw [Fintype.prod_sigma]
  refine Fintype.prod_congr _ _ fun v => .trans ?_ (algHom_apply _ _).symm
  simp only [(X.π v).map_det]; rfl

variable {s} in
include h in
theorem ker_move (hw : ∀ σ i, 1 ≤ 𝒱.wt i + w σ ↔ side σ.2 = s) {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ} (hΦ : ∀ v, IsCc (Φ v)) (τ) (a a' : FiniteAdelicGeneralLinear₂ K N) (b) :
    tw X 𝒱 w a' * Z.ker 𝔠 S 1 (Q.ι ∘ φ) (Op.tprod fun v => (F v).t s 𝒱 (algHom (w ⟨v, ·⟩)) (Q.ι ∘ Φ v)) τ a (a' * GeneralLinearGroup.scalar _ b) *
      tw X 𝒱 w a⁻¹ = Z.ker 𝔠 S 1 (Q.ι ∘ fun x => φ (a⁻¹.val * x * a'.val)) (Op.tprod fun v => (F v).t s 𝒱 (algHom (w ⟨v, ·⟩))
        (Q.ι ∘ fun x => Φ v (a⁻¹.map (X.π v) * x * a'.map (X.π v)))) τ 1 (GeneralLinearGroup.scalar _ b) := by
  have nul (Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ) (v) : Null ((F v).t s 𝒱 (algHom (w ⟨v, ·⟩)) (Q.ι ∘ Φ v)) := Model.null_t
  have h' := isReg_map Q (h.translate a⁻¹ a')
  have := Z.ker_translate (isReg_map Q h) isRay_one (null_tprod (nul Φ)) τ 1 (GeneralLinearGroup.scalar _ b) a a'
  rw [one_mul, show GeneralLinearGroup.scalar _ b * a' = a' * GeneralLinearGroup.scalar _ b from Units.ext (scalar_commute b.val (.all _) _).eq] at this
  rw [this]
  refine (((Z.hasSum_ker h' isRay_one (t := X.act a⁻¹ a' _) (𝔈.null_op (X.isUnit_mulMat _ _) (null_tprod (nul Φ))) τ 1 _).mul_left _).mul_right
    _).tsum_eq.symm.trans (tsum_congr fun α => ?_)
  rw [mul_smul_comm, smul_mul_assoc, X.act_tprod (nul Φ)]
  have T (t : ∀ v, Pole p ((F v).Idx N) → 𝒱.End (𝒦 v) ℂ_[p]) : Op.tprod t α = placeTensorMatrix fun v => t v (subPole (fun i => (⟨v, i⟩ : Idx F N)) α) := rfl
  rw [T, T, tw, tw, placeTensorMatrix_mul, placeTensorMatrix_mul]
  refine congrArg (_ • placeTensorMatrix ·) (funext fun v => ?_)
  obtain ⟨i, hi⟩ := 𝒱.isLeast.1
  have pos : (F v).PosOn s 𝒱 (algHom (w ⟨v, ·⟩)) := ⟨(isAlg_algHom _).1, fun j => by rw [(isAlg_algHom _).2, ← hi, hw, Model.side_emb]⟩
  exact pos.act_t ⟨(hΦ v).smooth.comp _, (hΦ v).compact.comp_left (map_zero Q.ι)⟩ (a⁻¹.map (X.π v)) (a'.map (X.π v)) _

end ArtinSoluble.L.Op.ThetaComparison
