import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.BlockFormTensorProduct
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelSeparation.SeparatingFamilies
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelSeparation.WittUnits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.PoleSeparation
open ArtinAllFieldsProofs.GammaKernelAssembly ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Ch
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Good Witt Idx)
open ArtinSoluble.C.Rec (Pole)
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] {k : Type} [Field k]
  [NumberField k] {Q : Quad p k 𝔈} {L : IntermediateField ℚ ArtinSoluble.Qb} [NumberField L] [Algebra k L] {F : Model 𝔈 K}

def poleEquiv (J : Type) : Pole p J ≃ (J → Pole p Unit) where
  toFun γ j := ArtinSoluble.L.Loc.subPole (fun _ : Unit => j) γ
  invFun g := ⟨fun j => (g j).e (), fun j => (g j).pos ()⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem poleEquiv_apply (J : Type) (γ : Pole p J) (j : J) :
    poleEquiv J γ j = ArtinSoluble.L.Loc.subPole (fun _ : Unit => j) γ := rfl

abbrev GoodFn (𝔰 : OneStage Q L F) : Type := {φ : k → ℤ // Good 𝔰.cut (∅ : Set (Submodule k k)) φ}

def wittValuedFunctional (𝔰 : OneStage Q L F) (φ : GoodFn 𝔰) (a : Pole p Unit) : Witt p := ⟨𝔰.μ φ.1 a, 𝔰.eis.witt φ.1 a⟩

@[simp] theorem coe_wittValuedFunctional (𝔰 : OneStage Q L F) (φ : GoodFn 𝔰) (a : Pole p Unit) :
    ((wittValuedFunctional 𝔰 φ a : Witt p) : ℂ_[p]) = 𝔰.μ φ.1 a := rfl

theorem wittValuedFunctional_separates (𝔰 : OneStage Q L F) (h : OneVariableSeparation 𝔰) : SeparatesUnitValuedFinsupp (wittValuedFunctional 𝔰) := by
  intro t ⟨α, hα⟩
  obtain ⟨φ, gφ, hφ⟩ := h t α hα
  refine ⟨⟨φ, gφ⟩, isUnit_of_norm _ ?_⟩
  rw [← hφ]
  simp [Finsupp.sum]

theorem blockForms_separate (𝔰 : OneStage Q L F) (h : OneVariableSeparation 𝔰) (N : ℕ) [NeZero N] :
    SeparatesUnitValuedFinsupp (fun (x : Fin (dimX L N) → GoodFn 𝔰) (α : Pole p (Idx (fun _ : Unit => F) N)) =>
      form 𝔰 N (fun i => (x i).1) α) := by
  intro s ⟨α₀, hα₀⟩
  obtain ⟨u, hu⟩ := nodeProd 𝔰 N
  have hB : IsUnit (Tm.mx (Tm.cv (fun _ : Unit => F) 𝔰.X) (𝔰.basis N)) := Tm.isUnit_matrixInBasis_coordVector _ 𝔰.X _
  generalize Tm.mx (Tm.cv (fun _ : Unit => F) 𝔰.X) (𝔰.basis N) = B at hB hu
  have p1 : ‖(p : ℂ_[p])‖ < 1 := ArtinSoluble.Z.WittSubring.norm_p
  set m : Pole p (Idx (fun _ : Unit => F) N) → Pole p (Idx (fun _ : Unit => F) N) → ℂ_[p] :=
    fun α γ => ArtinSoluble.L.Loc.LocalModelAction.toC p (𝔈.mat B α γ) with hm
  have mW : ∀ α γ, m α γ ∈ Witt p := fun α γ => ArtinSoluble.L.Op.mem_witt _
  have m_pull : ∀ α, m α = ⇑(𝔈.pull B (ArtinSoluble.C.Rec.M.single α)) := fun α => funext fun γ =>
    ArtinSoluble.L.Loc.Curve.coe_mat 𝔈 hB α γ
  have m_null : ∀ α, Tendsto (m α) cofinite (𝓝 0) := fun α => by rw [m_pull]; exact ArtinSoluble.C.Rec.M.tendsto _
  set V : Pole p (Idx (fun _ : Unit => F) N) → ℂ_[p] := fun γ => s.sum fun α c => (c : ℂ_[p]) * m α γ with hV
  have VW : ∀ γ, V γ ∈ Witt p := fun γ => (Witt p).sum_mem fun α _ => mul_mem (s α).2 (mW α γ)
  have s_null : Tendsto (fun α => ((s α : Witt p) : ℂ_[p])) cofinite (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    rw [Filter.eventually_cofinite]
    refine s.finite_support.subset fun α hα => ?_
    rw [Function.mem_support]
    intro e
    exact hα (by simp [e])
  set v : ArtinSoluble.C.Rec.M p (Idx (fun _ : Unit => F) N) := ArtinSoluble.C.Rec.M.ofFun (fun α => ((s α : Witt p) : ℂ_[p])) with hv
  have v_apply : ⇑v = fun α => ((s α : Witt p) : ℂ_[p]) := ArtinSoluble.C.Rec.M.ofFun_apply s_null
  have V_pull : ∀ γ, V γ = 𝔈.pull B v γ := fun γ => by
    have h1 := ArtinSoluble.L.Loc.LocalModelAction.hasSum_pull 𝔈 hB v γ
    simp only [v_apply] at h1
    have h3 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := s.support)
      (f := fun α => ArtinSoluble.L.Loc.LocalModelAction.toC p (𝔈.mat B α γ) * ((s α : Witt p) : ℂ_[p]))
      (fun α hα => by simp [Finsupp.notMem_support_iff.1 hα])
    have e : V γ = ∑ α ∈ s.support, ArtinSoluble.L.Loc.LocalModelAction.toC p (𝔈.mat B α γ) * ((s α : Witt p) : ℂ_[p]) := by
      simp only [V, Finsupp.sum]
      exact Finset.sum_congr rfl fun α _ => mul_comm _ _
    rw [e]
    exact h3.unique h1
  have norm_apply : ∀ (w : ArtinSoluble.C.Rec.M p (Idx (fun _ : Unit => F) N)) γ, ‖w γ‖ ≤ ‖w‖ := fun w γ => by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (ZeroAtInftyContinuousMap.toBCF w) γ
  have norm_le : ∀ (w : ArtinSoluble.C.Rec.M p (Idx (fun _ : Unit => F) N)) (C : ℝ), 0 ≤ C → (∀ γ, ‖w γ‖ ≤ C) → ‖w‖ ≤ C :=
    fun w C hC hw => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le hC).2 hw
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ, ‖V γ‖ = 1 := by
    by_contra hne
    push Not at hne
    have small : ∀ γ, ‖V γ‖ ≤ ‖(p : ℂ_[p])‖ := fun γ =>
      norm_le_p (VW γ) (lt_of_le_of_ne (norm_le_one (VW γ)) (hne γ))
    have h1 : ‖v‖ ≤ ‖(p : ℂ_[p])‖ := by
      rw [← ArtinSoluble.L.Loc.Curve.norm_pull 𝔈 hB v]
      exact norm_le _ _ (norm_nonneg _) fun γ => by rw [← V_pull]; exact small γ
    have h2 : ‖v α₀‖ = 1 := by rw [v_apply]; exact norm_of_isUnit hα₀
    have h3 := (norm_apply v α₀).trans h1
    rw [h2] at h3
    exact lt_irrefl _ (h3.trans_lt p1)
  have V_null : Tendsto V cofinite (𝓝 0) := by
    rw [show V = ⇑(𝔈.pull B v) from funext V_pull]
    exact ArtinSoluble.C.Rec.M.tendsto _
  have fin : {γ | ‖V γ‖ = 1}.Finite := by
    have := V_null.eventually (Metric.ball_mem_nhds (0 : ℂ_[p]) one_pos)
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun γ (hγ : ‖V γ‖ = 1) => ?_
    simp [Metric.mem_ball, dist_zero_right, hγ]
  let t' : Pole p (Idx (fun _ : Unit => F) N) →₀ Witt p :=
    Finsupp.ofSupportFinite (fun γ => if hγ : ‖V γ‖ = 1 then (⟨V γ, VW γ⟩ : Witt p) else 0)
      (fin.subset fun γ hγ => by
        by_contra hn
        exact (Function.mem_support.1 hγ) (dif_neg hn))
  have t'_apply : ∀ γ, t' γ = if hγ : ‖V γ‖ = 1 then (⟨V γ, VW γ⟩ : Witt p) else 0 := fun γ => rfl
  have hS := separating_comp_equiv (separating_prod_fintype (wittValuedFunctional_separates 𝔰 h) (Idx (fun _ : Unit => F) N)) (poleEquiv (Idx (fun _ : Unit => F) N))
  obtain ⟨x, hx⟩ := hS t' ⟨γ₀, by rw [t'_apply, dif_pos hγ₀]; exact isUnit_of_norm _ hγ₀⟩
  simp only at hx
  refine ⟨fun i => x ((numIdx 𝔰 N).symm i), isUnit_of_norm _ ?_⟩
  set ψ : Fin (dimX L N) → k → ℤ := fun i => (x ((numIdx 𝔰 N).symm i)).1 with hψdef
  have gψ : ∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (ψ i) := fun i => (x _).2
  have hψ : ∀ j, ψ (numIdx 𝔰 N j) = (x j).1 := fun j => by simp [ψ]
  set Φ : Pole p (Idx (fun _ : Unit => F) N) → ℂ_[p] :=
    fun γ => ∏ j, 𝔰.μ (ψ (numIdx 𝔰 N j)) (ArtinSoluble.L.Loc.subPole (fun _ : Unit => j) γ) with hΦ
  have ΦW : ∀ γ, Φ γ ∈ Witt p := fun γ => (Witt p).prod_mem fun j _ => 𝔰.eis.witt _ _
  have Φ1 : ∀ γ, ‖Φ γ‖ ≤ 1 := fun γ => norm_le_one (ΦW γ)
  have wt_sum : ∀ α, HasSum (fun γ => Φ γ * m α γ) ((ArtinSoluble.L.Op.ZetaOperatorConstruction.wt 𝔈 B Φ α : Witt p) : ℂ_[p]) := by
    intro α
    have hs : Summable (fun γ => Φ γ * m α γ) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (squeeze_zero_norm (fun γ => (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (Φ1 γ)))
        (by simpa using (m_null α).norm))
    have mem : (∑' γ, Φ γ * m α γ) ∈ Witt p := witt_closed.mem_of_tendsto hs.hasSum
      (Eventually.of_forall fun S => (Witt p).sum_mem fun γ _ => mul_mem (ΦW γ) (mW α γ))
    have e : ArtinSoluble.C.Rec.M.pair Φ (𝔈.pull B (ArtinSoluble.C.Rec.M.single α)) = ∑' γ, Φ γ * m α γ := by
      rw [m_pull]; rfl
    have : ((ArtinSoluble.L.Op.ZetaOperatorConstruction.wt 𝔈 B Φ α : Witt p) : ℂ_[p]) = ∑' γ, Φ γ * m α γ := by
      rw [ArtinSoluble.L.Op.ZetaOperatorConstruction.wt, e]
      exact Function.invFun_eq (f := (Subtype.val : Witt p → ℂ_[p])) ⟨⟨_, mem⟩, rfl⟩
    rw [this]
    exact hs.hasSum
  have form_eq : ∀ α, ((form 𝔰 N ψ α : Witt p) : ℂ_[p]) =
      ((u : ℤ) : ℂ_[p]) * ((ArtinSoluble.L.Op.ZetaOperatorConstruction.wt 𝔈 B Φ α : Witt p) : ℂ_[p]) := by
    intro α
    rw [congrFun (hu ψ gψ) α, Pi.smul_apply, Units.smul_def, zsmul_eq_mul]
    push_cast
    rfl
  set T : ℂ_[p] := ∑ α ∈ s.support, ((s α : Witt p) : ℂ_[p]) * ((ArtinSoluble.L.Op.ZetaOperatorConstruction.wt 𝔈 B Φ α : Witt p) : ℂ_[p]) with hT'
  have hT : HasSum (fun γ => Φ γ * V γ) T := by
    have := hasSum_sum (s := s.support) fun α _ => (wt_sum α).mul_left ((s α : Witt p) : ℂ_[p])
    have e : (fun γ => Φ γ * V γ) = fun γ => ∑ α ∈ s.support, ((s α : Witt p) : ℂ_[p]) * (Φ γ * m α γ) := by
      funext γ
      simp only [V, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [e]
    exact this
  have S_eq : (((s.sum fun α c => c * form 𝔰 N ψ α : Witt p)) : ℂ_[p]) = ((u : ℤ) : ℂ_[p]) * T := by
    simp only [Finsupp.sum, T, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [form_eq]; ring
  set A : ℂ_[p] := ∑ γ ∈ t'.support, Φ γ * ((t' γ : Witt p) : ℂ_[p]) with hA'
  have hA : HasSum (fun γ => Φ γ * ((t' γ : Witt p) : ℂ_[p])) A :=
    hasSum_sum_of_ne_finset_zero fun γ hγ => by simp [Finsupp.notMem_support_iff.1 hγ]
  have A1 : ‖A‖ = 1 := by
    rw [← norm_of_isUnit hx]
    congr 1
    simp only [A, Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [coe_wittValuedFunctional, poleEquiv_apply, Φ, hψ]
    ring
  have R_small : ‖T - A‖ ≤ ‖(p : ℂ_[p])‖ := by
    rw [← (hT.sub hA).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun γ => ?_
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Φ1 γ)).trans ?_
    rw [t'_apply]
    split_ifs with hγ
    · simp
    · simpa using norm_le_p (VW γ) (lt_of_le_of_ne (norm_le_one (VW γ)) hγ)
  have T1 : ‖T‖ = 1 := by
    have e : T = A + (T - A) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [A1]; exact (R_small.trans_lt p1).ne'), A1]
    exact max_eq_left (R_small.trans p1.le)
  have u1 : ‖((u : ℤ) : ℂ_[p])‖ = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  show ‖(((s.sum fun α c => c * form 𝔰 N ψ α : Witt p)) : ℂ_[p])‖ = 1
  rw [S_eq, norm_mul, u1, T1, one_mul]

end ArtinAllFieldsProofs.PoleSeparation
