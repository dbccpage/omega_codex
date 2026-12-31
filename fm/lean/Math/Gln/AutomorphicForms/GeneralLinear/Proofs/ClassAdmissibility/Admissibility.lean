import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ConvolutionEigenspaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.AdjointIdempotent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.ClassAdmissibilityAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdjointIdempotent

section alg
variable {H : Type} [Group H]
theorem act_add_left₂ (μ ν : H →₀ ℂ) (F : H → ℂ) : act (μ + ν) F = act μ F + act ν F := by
  funext g
  exact Finsupp.sum_add_index' (by intro; simp) (by intros; ring)
theorem act_smul_left (c : ℂ) (μ : H →₀ ℂ) (F : H → ℂ) : act (c • μ) F = c • act μ F := by
  funext g
  show (c • μ).sum _ = c * μ.sum _
  rw [Finsupp.sum_smul_index' (by intro; simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun y _ => by simp [mul_assoc]
theorem act_add_right₂ (μ : H →₀ ℂ) (F F' : H → ℂ) : act μ (F + F') = act μ F + act μ F' := by
  funext g
  show act μ (F + F') g = act μ F g + act μ F' g
  unfold act
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun y _ => by simp [mul_add]
theorem act_smul_right₂ (c : ℂ) (μ : H →₀ ℂ) (F : H → ℂ) : act μ (c • F) = c • act μ F := by
  funext g
  show μ.sum _ = c * μ.sum _
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun y _ => by simp [mul_left_comm]
noncomputable def opL : (H →₀ ℂ) →ₗ[ℂ] (H → ℂ) →ₗ[ℂ] (H → ℂ) :=
  LinearMap.mk₂ ℂ (fun μ F => act μ F) act_add_left₂ act_smul_left act_add_right₂ (fun c μ F => act_smul_right₂ c μ F)
noncomputable def groupAlgebraMul (ε ν : H →₀ ℂ) : H →₀ ℂ := ε.sum fun a c => ν.sum fun b d => Finsupp.single (a * b) (c * d)
theorem act_cmp (ε ν : H →₀ ℂ) (F : H → ℂ) : act (groupAlgebraMul ε ν) F = act ε (act ν F) := by
  funext g
  unfold act groupAlgebraMul
  rw [Finsupp.sum_sum_index (by intro; simp) (by intros; ring)]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_sum_index (by intro; simp) (by intros; ring), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  simp [mul_assoc]
theorem cmp_supp (ε ν : H →₀ ℂ) {y : H} (hy : y ∈ (groupAlgebraMul ε ν).support) : ∃ a ∈ ε.support, ∃ b ∈ ν.support, y = a * b := by
  unfold groupAlgebraMul at hy
  obtain ⟨a, ha, h1⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hy)
  obtain ⟨b, hb, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h1)
  exact ⟨a, ha, b, hb, Finset.mem_singleton.1 (Finsupp.support_single_subset h2)⟩
theorem fin_range {L A B : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ A]
    (a : L →ₗ[ℂ] A) (b : L →ₗ[ℂ] B) (h : LinearMap.ker a ≤ LinearMap.ker b) : FiniteDimensional ℂ (LinearMap.range b) := by
  have : FiniteDimensional ℂ (L ⧸ LinearMap.ker a) := a.quotKerEquivRange.symm.finiteDimensional
  rw [← Submodule.range_liftQ (LinearMap.ker a) b h]
  infer_instance
end alg

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem exists_eq_act_of_mem_spn {S : Finset (Pl k)} {φ ψ : G k n → ℂ} (h : ψ ∈ spn S φ) : ∃ ν : G k n →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces S y) ∧ ψ = act ν φ := by
  unfold spn at h
  induction h using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨y, hy, rfl⟩ := h
    refine ⟨Finsupp.single y 1, fun z hz => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]; exact hy
    · funext g; unfold act; rw [Finsupp.sum_single_index (by simp)]; simp
  | zero => exact ⟨0, by simp, by funext g; simp [act]⟩
  | add a b _ _ ha hb =>
    obtain ⟨ν, h1, rfl⟩ := ha
    obtain ⟨ν', h2, rfl⟩ := hb
    exact ⟨ν + ν', fun y hy => (Finset.mem_union.1 (Finsupp.support_add hy)).elim (h1 y) (h2 y), (act_add_left₂ _ _ _).symm⟩
  | smul c a _ ha =>
    obtain ⟨ν, h1, rfl⟩ := ha
    exact ⟨c • ν, fun y hy => h1 y (Finsupp.support_smul hy), (act_smul_left _ _ _).symm⟩

theorem lvl_act (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (M' : (Ad k)ˣ) (ν : G k n →₀ ℂ) : ∃ M'', ∀ F : G k n → ℂ, Lev S M' F → Lev S M'' (act ν F) := by
  have hN := C.opn 1 M' one_pos
  have hU : (⋂ y ∈ ν.support, {κ : G k n | y⁻¹ * κ * y ∈ {z : G k n | Near Set.univ 1 M' z}}) ∈ 𝓝 (1 : G k n) := by
    refine (Filter.biInter_finset_mem ν.support).2 fun y _ => ?_
    have c : Continuous fun κ : G k n => y⁻¹ * κ * y := (continuous_const.mul continuous_id).mul continuous_const
    exact c.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε₁, M'', hε, -, h⟩ := C.nhd _ hU S
  refine ⟨M'', fun F hF κ g hκ => ?_⟩
  unfold act
  refine Finsupp.sum_congr fun y hy => ?_
  have m : Near Set.univ 1 M' (y⁻¹ * κ * y) := Set.mem_iInter₂.1 (h κ ⟨hκ.1.trans hε.le, hκ.2⟩) y hy
  have z : Near S 0 M' (y⁻¹ * κ * y) := by
    refine ⟨?_, fun v hv => ?_, m.2.2⟩
    · rw [map_mul, map_mul, infinitePart_eq_one_of_near_zero hκ, mul_one, map_inv, inv_mul_cancel]; simp
    · rw [map_mul, map_mul, hκ.2.1 v hv, mul_one, map_inv, inv_mul_cancel]
  have := hF _ (g * y) z
  rw [← this]
  congr 2
  group

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ClassRightTranslate → ClassFiniteTranslateCombination → St_eM → LevelPreservingAnnihilation → ClassVectorFiniteLevelSpan → WhittakerRays.LevelVectorsFiniteDimensional := by
  intro _ hcmp _ _ eM adm2 eigV k _ _ _ _ f φ S M hφ
  obtain ⟨e₀, M', he₀, deep, φM', fin⟩ := eigV k f φ S M hφ
  have C := hcmp k f.n
  set X := Submodule.span ℂ {ψ | ψ ∈ spn S e₀ ∧ Lev S M' ψ} with hX
  let L : Submodule ℂ (G k f.n →₀ ℂ) :=
    { carrier := {μ | (∀ y ∈ μ.support, IsTrivialOffPlaces S y) ∧ ∀ F, Lev S M' F → Lev S M' (act μ F)}
      zero_mem' := ⟨by simp, fun F _ y g _ => by simp [act]⟩
      add_mem' := fun {a b} ha hb => ⟨fun y hy => (Finset.mem_union.1 (Finsupp.support_add hy)).elim (ha.1 y) (hb.1 y), fun F hF y g hy => by
        rw [act_add_left₂]; show act a F (g * y) + act b F (g * y) = act a F g + act b F g
        rw [ha.2 F hF y g hy, hb.2 F hF y g hy]⟩
      smul_mem' := fun c a ha => ⟨fun y hy => ha.1 y (Finsupp.support_smul hy), fun F hF y g hy => by
        rw [act_smul_left]; show c * act a F (g * y) = c * act a F g
        rw [ha.2 F hF y g hy]⟩ }
  have keepX : ∀ μ : L, ∀ F ∈ X, opL μ.1 F ∈ X := fun μ => by
    have : X ≤ X.comap (opL μ.1) := Submodule.span_le.2 fun ψ hψ =>
      Submodule.subset_span ⟨act_mem_spn μ.2.1 hψ.1, μ.2.2 ψ hψ.2⟩
    exact this
  let a : L →ₗ[ℂ] (X →ₗ[ℂ] X) :=
    { toFun := fun μ => (opL μ.1).restrict (keepX μ)
      map_add' := fun μ ν => LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_apply])
      map_smul' := fun c μ => LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_apply]) }
  let b : L →ₗ[ℂ] (G k f.n → ℂ) := (opL.flip φ).comp L.subtype
  have hk : LinearMap.ker a ≤ LinearMap.ker b := fun μ hμ => by
    rw [LinearMap.mem_ker] at hμ ⊢
    show act μ.1 φ = 0
    refine adm2 k S f e₀ φ M' μ.1 he₀ hφ μ.2.1 μ.2.2 (fun φ' h1 h2 => ?_) φM'
    have := congrArg Subtype.val (LinearMap.congr_fun hμ ⟨φ', Submodule.subset_span ⟨h1, h2⟩⟩)
    exact this
  have := fin_range a b hk
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 fun ψ hψ => ?_ : _ ≤ LinearMap.range b)
  obtain ⟨ν, νon, rfl⟩ := exists_eq_act_of_mem_spn hψ.1
  obtain ⟨M'', hM''⟩ := lvl_act C S M' ν
  obtain ⟨ε, εs, ε2, ε3⟩ := eM k f.n S M' M''
  refine ⟨⟨groupAlgebraMul ε ν, fun y hy => ?_, fun F hF => ?_⟩, ?_⟩
  · obtain ⟨a', ha, b', hb, rfl⟩ := cmp_supp ε ν hy
    exact on_mul (near_on (εs a' ha)) (νon b' hb)
  · rw [act_cmp]; exact (ε2 _ (hM'' F hF)).1
  · show act (groupAlgebraMul ε ν) φ = act ν φ
    rw [act_cmp]; exact ε3 _ (deep _ hψ.2)

end GeneralLinearForms.Proofs₂.ClassAdmissibilityAction
