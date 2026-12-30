import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ActionPullback
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Loc.Curve
open C.Rec
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

theorem lin_mul (A : Matrix ι κ (Q2 p)) (B : Matrix κ ν (Q2 p)) (x) : 𝔈.lin (A * B) x = 𝔈.lin A (𝔈.lin B x) := LocalModelAction.lin_mul 𝔈 A B x
theorem lin_pt (A : Matrix ι κ (Q2 p)) (s k) : 𝔈.lin A (𝔈.pt s k) = 𝔈.pt s (A.mulVec k) := LocalModelAction.lin_pt 𝔈 A s k
theorem isMor_lin (A : Matrix ι κ (Q2 p)) : (𝔈.disc κ).IsMor (𝔈.disc ι) (W2 p) (𝔈.lin A) := LocalModelAction.isMor_lin 𝔈 A

variable [DecidableEq ι] [DecidableEq κ] {A B : Matrix ι ι (Q2 p)}

theorem isAdic_lin (hA : IsUnit A) : (𝔈.disc ι).IsAdic (𝔈.disc ι) (𝔈.lin A) := LocalModelAction.isAdic_lin 𝔈 hA
theorem pull_one : 𝔈.pull (1 : Matrix ι ι (Q2 p)) = 1 := LocalModelAction.pull_one 𝔈
theorem pull_mul (hA : IsUnit A) (hB : IsUnit B) : 𝔈.pull (A * B) = 𝔈.pull B * 𝔈.pull A := LocalModelAction.pull_mul 𝔈 hA hB
theorem norm_pull (hA : IsUnit A) (α : M p ι) : ‖𝔈.pull A α‖ = ‖α‖ := LocalModelAction.norm_pull 𝔈 hA α
theorem continuous_pull (α : M p ι) : Continuous fun A : GL ι (Q2 p) => 𝔈.pull A.1 α := by
  have h1 (a : Pole p ι) : ContinuousAt (fun A : GL ι (Q2 p) => 𝔈.pull A.1 (.single a)) 1 := Metric.tendsto_nhds.2 fun ε hε =>
    (LocalModelAction.eventually_pull 𝔈 a (half_pos hε)).mono fun A h => by
      rw [dist_eq_norm]; simpa [pull_one] using h.trans_lt (half_lt_self hε)
  have h2 (β : M p ι) : ContinuousAt (fun A : GL ι (Q2 p) => 𝔈.pull A.1 β) 1 := by
    refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
    obtain ⟨ε, hε, H⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 β.hasSum_single ε hε).exists
    refine ⟨_, univ_mem, fun A => 𝔈.pull A.1 (∑ a ∈ s, β a • .single a), ?_, fun A _ => H ?_⟩
    · simp only [map_sum, map_smul]
      exact tendsto_finset_sum _ fun a _ => (h1 a).const_smul (β a)
    · rwa [dist_eq_norm', ← map_sub, 𝔈.norm_pull A.isUnit, ← dist_eq_norm]
  refine continuous_iff_continuousAt.2 fun B => ((h2 (𝔈.pull B.1 α)).comp_of_eq (f := (B⁻¹ * ·)) (by fun_prop)
    (inv_mul_cancel B)).congr (.of_forall fun A => ?_)
  show (𝔈.pull (B⁻¹ * A).1 * 𝔈.pull B.1) α = _
  rw [← 𝔈.pull_mul B.isUnit (Units.isUnit _), ← Units.val_mul, mul_inv_cancel_left]
theorem coe_mat (hA : IsUnit A) (a b : Pole p ι) : ((𝔈.mat A a b : PadicAlgCl p) : ℂ_[p]) = 𝔈.pull A (.single a) b := LocalModelAction.toC_mat 𝔈 hA a b
theorem null_mat (hA : IsUnit A) (a : Pole p ι) : Null (𝔈.mat A a) := LocalModelAction.null_mat 𝔈 hA a
theorem op_eq_pull (hA : IsUnit A) (α : M p ι) : 𝔈.op A α = 𝔈.pull A α := LocalModelAction.op_eq_pull 𝔈 hA α

theorem mat_submatrix (hA : IsUnit A) (e : κ ≃ ι) (a b : Pole p ι) :
    𝔈.mat (A.submatrix e e) (subPole e a) (subPole e b) = 𝔈.mat A a b := LocalModelAction.mat_submatrix 𝔈 hA e a b
theorem pull_perm (e : Equiv.Perm ι) (α : M p ι) (a : Pole p ι) :
    𝔈.pull (e.permMatrix (Q2 p)) α a = Equiv.Perm.sign e • α (subPole e a) := LocalModelAction.pull_perm 𝔈 e α a
theorem mat_blockDiagonal {I : κ → Type} [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)] {A : ∀ w, Matrix (I w) (I w) (Q2 p)}
    (hA : ∀ w, IsUnit (A w)) (a b : Pole p (Σ w, I w)) :
    𝔈.mat (Matrix.blockDiagonal' A) a b = ∏ w, 𝔈.mat (A w) (subPole (Sigma.mk w) a) (subPole (Sigma.mk w) b) := LocalModelAction.mat_blockDiagonal 𝔈 κ hA a b
theorem mat_diagonal {d : ι → Q2 p} (hd : ∀ i, d i ≠ 0) (a b : Pole p ι) : 𝔈.mat (.diagonal d) a b =
    ∏ i, 𝔈.mat (.diagonal fun _ : Unit => d i) (subPole (fun _ => i) a) (subPole (fun _ => i) b) := LocalModelAction.mat_diagonal 𝔈 hd a b
theorem pull_fromBlocks {B : Matrix κ κ (Q2 p)} (hA : IsUnit A) (hB : IsUnit B) (α : M p ι) (β : M p κ) :
    𝔈.pull (.fromBlocks A 0 0 B) (α.tmul β) = (𝔈.pull A α).tmul (𝔈.pull B β) := LocalModelAction.pull_fromBlocks 𝔈 hA hB α β

end Curve

variable {p : ℕ} [Fact p.Prime]

variable (p) in
class IsCoeff (V : Type) [AddCommGroup V] [Module (Z2 p) V] [TopologicalSpace V] : Prop where
  group : IsTopologicalAddGroup V
  t2 : T2Space V
  linear : IsLinearTopology (Z2 p) V
  nil : ∀ v : V, Tendsto (fun n : ℕ => p ^ n • v) atTop (𝓝 0)
  summable : ∀ {S : Type} (f : S → V), Tendsto f cofinite (𝓝 0) → Summable f

instance {V : Type} [NormedAddCommGroup V] [NormedSpace (PadicAlgCl p) V] [IsUltrametricDist V] [CompleteSpace V] :
    IsCoeff p V := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun v => ?_, fun _ => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero⟩
  have : ‖(p : PadicAlgCl p)‖ < 1 := (LocalModelAction.norm_toC (p : Z2 p)).ge.trans_lt (by rw [map_natCast]; exact C.Rec.Symb.norm_p)
  simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).smul_const v

variable {V V' : Type} [AddCommGroup V] [Module (Z2 p) V] [TopologicalSpace V]
  [AddCommGroup V'] [Module (Z2 p) V'] [TopologicalSpace V']

theorem IsCoeff.of_discrete [DiscreteTopology V] (h : ∀ v : V, ∃ n : ℕ, p ^ n • v = 0) : IsCoeff p V := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun v => ?_, fun f hf => ?_⟩
  · obtain ⟨n, hn⟩ := h v
    exact tendsto_atTop_of_eventually_const fun m (k : n ≤ m) => by rw [← pow_sub_mul_pow p k, mul_smul, hn, smul_zero]
  · rw [nhds_discrete, tendsto_pure] at hf
    exact summable_of_hasFiniteSupport hf
instance {S : Type} [IsCoeff p V] : IsCoeff p (S → V) := by
  obtain ⟨_, _, _, h, k⟩ := ‹IsCoeff p V›
  have := hasBasis_pi fun _ : S => IsLinearTopology.hasBasis_submodule (Z2 p) (M := V)
  rw [← nhds_pi] at this
  exact ⟨inferInstance, inferInstance, .mk_of_hasBasis _ (s := fun x : Set S × (S → Submodule (Z2 p) V) => Submodule.pi x.1 x.2) this,
    fun v => tendsto_pi_nhds.2 fun s => h (v s), fun f hf => Pi.summable.2 fun s => k _ (tendsto_pi_nhds.1 hf s)⟩
instance {S T : Type} [IsCoeff p V] : IsCoeff p (Matrix S T V) := inferInstanceAs (IsCoeff p (S → T → V))

theorem IsCoeff.exists_submodule (h : IsCoeff p V) {U : Set V} (hU : U ∈ 𝓝 0) :
    ∃ N : Submodule (Z2 p) V, (N : Set V) ∈ 𝓝 0 ∧ IsClosed (N : Set V) ∧ (N : Set V) ⊆ U := by
  have := h.group; have := h.linear
  obtain ⟨N, hN, k⟩ := (IsLinearTopology.hasBasis_submodule (Z2 p)).mem_iff.1 hU
  exact ⟨N, hN, N.toAddSubgroup.isClosed_of_isOpen (N.toAddSubgroup.isOpen_of_mem_nhds hN), k⟩

theorem IsCoeff.tendsto_smul (h : IsCoeff p V) (v : V) : Tendsto (fun c : Z2 p => c • v) (𝓝 0) (𝓝 0) := fun U hU => by
  obtain ⟨N, hN, -, k⟩ := h.exists_submodule hU
  obtain ⟨n, hn⟩ := ((h.nil v).eventually_mem hN).exists
  have p0 : ((p ^ n : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  refine Metric.mem_nhds_iff.2 ⟨_, norm_pos_iff.2 p0, fun c hc => k ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : Z2 p, d * (p ^ n : ℕ) = c := ⟨⟨c.1 / (p ^ n : ℕ), div_mem c.2.1 (natCast_mem _ _), by
    rw [norm_div]; exact div_le_one_of_le₀ (mem_ball_zero_iff.1 hc).le (norm_nonneg _)⟩, Subtype.ext (div_mul_cancel₀ _ p0)⟩
  simp only [mul_smul, Nat.cast_smul_eq_nsmul]
  exact N.smul_mem d hn

theorem IsCoeff.continuousSMul (h : IsCoeff p V) : ContinuousSMul (Z2 p) V := by
  have := h.group; have := h.linear
  exact .of_nhds_zero (IsLinearTopology.tendsto_smul_zero (Z2 p) Prod.fst Prod.snd tendsto_snd) h.tendsto_smul
    fun c => IsLinearTopology.tendsto_smul_zero (Z2 p) (fun _ => c) id tendsto_id

theorem IsCoeff.eventually_smul (h : IsCoeff p V) {S I : Type} {l : Filter S} {c : I → S → Z2 p} {α : I → V}
    (hc : ∀ a, Tendsto (c a) l (𝓝 0)) (hα : Tendsto α cofinite (𝓝 0)) {U : Set V} (hU : U ∈ 𝓝 0) : ∀ᶠ s in l, ∀ a, c a s • α a ∈ U := by
  obtain ⟨N, hN, -, k⟩ := h.exists_submodule hU
  filter_upwards [(eventually_cofinite.1 (hα.eventually_mem hN)).eventually_all.2
    fun a _ => ((h.tendsto_smul (α a)).comp (hc a)).eventually_mem hU] with s hs a
  exact by_cases (fun ha => k (N.smul_mem _ ha)) (hs a)

namespace Curve
open C.Rec
variable (𝔈 : Curve p) {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι (Q2 p)} {α β : Pole p ι → V}

theorem op_zpow (n : ℤ) (α : Pole p ι → V) : 𝔈.op (.diagonal fun _ => (p : Q2 p) ^ n) α = dilate n α := by
  have e {m n : ℤ} (h : m + n = 0) (a : Pole p ι) : scalePole m (scalePole n a) = a := Pole.ext (funext fun i => by
    simp only [scalePole, ← mul_assoc, ← LocalModelAction.ppow_add, h, LocalModelAction.ppow_zero, one_mul])
  have k {a b : Pole p ι} (c : Z2 p) (h : M.single (scalePole (2 * n) a) b = LocalModelAction.toC p c) : 𝔈.mat (.diagonal fun _ => (p : Q2 p) ^ n) a b = c :=
    LocalModelAction.isEmbedding_toC.injective (by rw [LocalModelAction.toC_mat 𝔈 (LocalModelAction.isUnit_zpow n), LocalModelAction.pull_zpow, h])
  refine funext fun b => (tsum_eq_single (scalePole (-(2 * n)) b) fun a ha => ?_).trans ?_
  · rw [k 0, zero_smul]
    rw [M.single_apply, map_zero, if_neg fun h => ha (by rw [h, e (neg_add_cancel _)])]
  · rw [k 1, one_smul, dilate]
    rw [e (add_neg_cancel _), M.single_apply, map_one, if_pos rfl]
theorem op_one (α : Pole p ι → V) : 𝔈.op 1 α = α := funext fun a => by
  simpa [dilate, scalePole, LocalModelAction.ppow_zero] using congrFun (𝔈.op_zpow 0 α) a

variable [IsCoeff p V]

theorem hasSum_op (hα : Null α) (A : Matrix ι ι (Q2 p)) (b : Pole p ι) : HasSum (fun a => 𝔈.mat A a b • α a) (𝔈.op A α b) := 
  have := ‹IsCoeff p V›.linear
  (‹IsCoeff p V›.summable _ (IsLinearTopology.tendsto_smul_zero (Z2 p) (𝔈.mat A · b) α hα)).hasSum
theorem null_op (hA : IsUnit A) (hα : Null α) : Null (𝔈.op A α) := fun U hU => by
  obtain ⟨N, hN, c, k⟩ := ‹IsCoeff p V›.exists_submodule hU
  exact (‹IsCoeff p V›.eventually_smul (𝔈.null_mat hA) hα hN).mono fun b h => k (tsum_mem c h)
theorem op_mul (hA : IsUnit A) (hB : IsUnit B) (hα : Null α) : 𝔈.op (A * B) α = 𝔈.op B (𝔈.op A α) := by
  have h := ‹IsCoeff p V›
  have := h.group; have := h.t2; have := h.continuousSMul
  ext c
  obtain ⟨s, hs⟩ := h.summable (fun x : Pole p ι × Pole p ι => 𝔈.mat B x.2 c • 𝔈.mat A x.1 x.2 • α x.1) fun U hU => by
    obtain ⟨N, hN, -, k⟩ := h.exists_submodule hU
    exact ((eventually_cofinite.1 (hα.eventually_mem hN)).prod (eventually_cofinite.1 (h.eventually_smul (𝔈.null_mat hA) hα hN))).subset
      fun x hx => ⟨fun e => hx (k (N.smul_mem _ (N.smul_mem _ e))), fun e => hx (k (N.smul_mem _ (e _)))⟩
  exact (hs.prod_fiberwise (g := fun a => 𝔈.mat (A * B) a c • α a) fun a => by
    simpa only [mul_smul] using (LocalModelAction.hasSum_mat 𝔈 hA hB a c).smul_const (α a)).tsum_eq.trans
    (((Equiv.prodComm _ _).hasSum_iff.2 hs).prod_fiberwise fun b => (𝔈.hasSum_op hα A b).const_smul (𝔈.mat B b c)).tsum_eq.symm
theorem op_add (hα : Null α) (hβ : Null β) (A : Matrix ι ι (Q2 p)) : 𝔈.op A (α + β) = 𝔈.op A α + 𝔈.op A β := by
  have := ‹IsCoeff p V›.group; have := ‹IsCoeff p V›.t2
  exact funext fun b => (tsum_congr fun a => smul_add _ _ _).trans ((𝔈.hasSum_op hα A b).add (𝔈.hasSum_op hβ A b)).tsum_eq
theorem map_op [T2Space V'] (f : V →ₗ[Z2 p] V') (hf : Continuous f) (hα : Null α) (A : Matrix ι ι (Q2 p)) (b : Pole p ι) :
    f (𝔈.op A α b) = 𝔈.op A (fun a => f (α a)) b := ((𝔈.hasSum_op hα A b).map f hf).tsum_eq.symm.trans (tsum_congr fun _ => f.map_smul _ _)
theorem op_mem {L : Submodule (Z2 p) V} (hL : IsClosed (L : Set V)) (h : ∀ a, α a ∈ L) (A : Matrix ι ι (Q2 p)) (b : Pole p ι) :
    𝔈.op A α b ∈ L := tsum_mem hL fun a => L.smul_mem _ (h a)
theorem eventually_op (hα : Null α) {U : Set V} (hU : U ∈ 𝓝 0) : ∀ᶠ A : GL ι (Q2 p) in 𝓝 1, ∀ b, 𝔈.op A.1 α b - α b ∈ U := by
  have h := ‹IsCoeff p V›
  have := h.group; have := h.t2
  obtain ⟨N, hN, c, k⟩ := h.exists_submodule hU
  have hc (a : Pole p ι) : Tendsto (fun x : GL ι (Q2 p) × Pole p ι => 𝔈.mat x.1.1 a x.2 - 𝔈.mat 1 a x.2) (𝓝 1 ×ˢ 𝓟 .univ) (𝓝 0) :=
    NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => eventually_prod_principal_iff.2 <|
      (LocalModelAction.eventually_pull 𝔈 a (half_pos hε)).mono fun A hA b _ => by
        rw [← LocalModelAction.norm_toC, map_sub, LocalModelAction.toC_mat 𝔈 A.isUnit, LocalModelAction.toC_mat 𝔈 isUnit_one, pull_one]
        exact (M.norm_le_iff.1 hA b).trans_lt (half_lt_self hε)
  filter_upwards [eventually_prod_principal_iff.1 (h.eventually_smul hc hα hN)] with A hA b
  rw [← congrFun (𝔈.op_one α) b, ← ((𝔈.hasSum_op hα A.1 b).sub (𝔈.hasSum_op hα 1 b)).tsum_eq]
  exact k (tsum_mem c fun a => by rw [← sub_smul]; exact hA b trivial a)

end ArtinSoluble.L.Loc.Curve
