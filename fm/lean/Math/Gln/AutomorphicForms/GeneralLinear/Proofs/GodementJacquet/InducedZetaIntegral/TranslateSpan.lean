import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem lim_fd {Y Z : Type} (E : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ E] (θ : (Y → ℂ) →ₗ[ℂ] (Z → ℂ))
    {u : ℕ → Y → ℂ} {w : Y → ℂ} (hu : ∀ R, u R ∈ E) (hw : w ∈ E)
    (hlim : ∀ y, Tendsto (fun R => u R y) atTop (𝓝 (w y))) (z : Z) :
    Tendsto (fun R => θ (u R) z) atTop (𝓝 (θ w z)) := by
  let θE : E →ₗ[ℂ] (Z → ℂ) := θ.comp E.subtype
  have hc : Continuous θE := LinearMap.continuous_of_finiteDimensional θE
  have h1 : Tendsto (fun R => (⟨u R, hu R⟩ : E)) atTop (𝓝 ⟨w, hw⟩) :=
    tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr hlim)
  exact tendsto_pi_nhds.mp ((hc.tendsto _).comp h1) z

section
variable {K : Type} [NormedField K] [MeasurableSpace K] {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
  {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

theorem bounded_by_size (g : GL (Fin n) K) : HasEntriesBoundedBy (sz g) g := by
  intro a b
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
      (fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun b _ => by positivity) (Finset.mem_univ b)
  have h2 := norm_nonneg (g.val a b)
  have h3 := norm_nonneg (g.inv a b)
  unfold sz
  constructor <;> linarith

theorem one_le_sz (g : GL (Fin n) K) : 1 ≤ sz g := by
  unfold sz
  have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  linarith

variable (Kp) in
def W (Ψ : Mx n K → ℂ) : Submodule ℂ (Kp n → ℂ) := Submodule.span ℂ {u | ∃ x, u = fun κ : Kp n => lt κ.1⁻¹ Ψ x}

theorem dec_W (hL : Lc μ Kp Ts) (h1 : St_fin1) (Ψ : Mx n K → ℂ) (hΨ : Ψ ∈ Ts n) :
    ∃ (N : ℕ) (κr : Fin N → Kp n) (c : Fin N → Kp n → ℂ), (∀ r, c r ∈ W Kp Ψ) ∧
      ∀ (κ : Kp n) x, lt κ.1⁻¹ Ψ x = ∑ r, c r κ * lt (κr r).1⁻¹ Ψ x := by
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (κ : Kp n) (x : Mx n K) => lt κ.1⁻¹ Ψ x)) := by
    have hle : Submodule.span ℂ (Set.range fun (κ : Kp n) (x : Mx n K) => lt κ.1⁻¹ Ψ x) ≤
        Submodule.span ℂ {Ψ' | ∃ κ ∈ Kp n, Ψ' = lt κ Ψ} := by
      refine Submodule.span_mono ?_
      rintro _ ⟨κ, rfl⟩
      exact ⟨κ.1⁻¹, (Kp n).inv_mem κ.2, rfl⟩
    haveI := ((hL.dec n Ψ hΨ).2.2.2.2)
    exact Submodule.finiteDimensional_of_le hle
  obtain ⟨N, κr, c, hc, hdec⟩ := h1 (Kp n) (Mx n K) (fun κ x => lt κ.1⁻¹ Ψ x) hfd
  refine ⟨N, κr, c, fun r => ?_, hdec⟩
  have := hc r
  refine Submodule.span_mono ?_ this
  rintro _ ⟨x, rfl⟩
  exact ⟨x, rfl⟩

theorem fd_W (hL : Lc μ Kp Ts) (h1 : St_fin1) (Ψ : Mx n K → ℂ) (hΨ : Ψ ∈ Ts n) : FiniteDimensional ℂ (W Kp Ψ) := by
  obtain ⟨N, κr, c, -, hdec⟩ := dec_W hL h1 Ψ hΨ
  have hle : W Kp Ψ ≤ Submodule.span ℂ (Set.range c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have e : (fun κ : Kp n => lt κ.1⁻¹ Ψ x) = ∑ r, lt (κr r).1⁻¹ Ψ x • c r := by
      funext κ; rw [hdec κ x, Finset.sum_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [SetLike.mem_coe, e]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range c)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  exact Submodule.finiteDimensional_of_le hle

variable (Kp) in
def InducedTranslateSubspace (χ : ℕ → Kˣ → ℂ) (Ψ : Mx n K → ℂ) : Submodule ℂ (GL (Fin n) K → ℂ) where
  carrier := {F | Ind χ F ∧ (fun κ : Kp n => F κ) ∈ W Kp Ψ}
  add_mem' := by
    rintro F G ⟨hF1, hF2⟩ ⟨hG1, hG2⟩
    refine ⟨fun y t g hy => by simp only [Pi.add_apply]; rw [hF1 y t g hy, hG1 y t g hy, mul_add], ?_⟩
    exact (W Kp Ψ).add_mem hF2 hG2
  zero_mem' := ⟨fun y t g hy => by simp, (W Kp Ψ).zero_mem⟩
  smul_mem' := by
    rintro a F ⟨hF1, hF2⟩
    refine ⟨fun y t g hy => by simp only [Pi.smul_apply, smul_eq_mul]; rw [hF1 y t g hy]; ring, ?_⟩
    exact (W Kp Ψ).smul_mem a hF2

theorem eq_of_eqOn_Kp_of_mem_inducedTranslateSubspace (hL : Lc μ Kp Ts) (χ : ℕ → Kˣ → ℂ) (Ψ : Mx n K → ℂ) {F G : GL (Fin n) K → ℂ}
    (hF : F ∈ InducedTranslateSubspace Kp χ Ψ) (hG : G ∈ InducedTranslateSubspace Kp χ Ψ) (h : ∀ κ ∈ Kp n, F κ = G κ) : F = G := by
  funext g
  obtain ⟨y, t, κ, hy, hκ, rfl, -⟩ := hL.iw n g (sz g) (bounded_by_size g)
  rw [hF.1 y t κ hy, hG.1 y t κ hy, h κ hκ]

theorem finiteDimensional_inducedTranslateSubspace (hL : Lc μ Kp Ts) (h1 : St_fin1) (χ : ℕ → Kˣ → ℂ) (Ψ : Mx n K → ℂ) (hΨ : Ψ ∈ Ts n) :
    FiniteDimensional ℂ (InducedTranslateSubspace Kp χ Ψ) := by
  haveI := fd_W hL h1 Ψ hΨ
  let res : InducedTranslateSubspace Kp χ Ψ →ₗ[ℂ] W Kp Ψ :=
    { toFun := fun F => ⟨fun κ : Kp n => F.1 κ, F.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective res fun F G h => Subtype.ext (eq_of_eqOn_Kp_of_mem_inducedTranslateSubspace hL χ Ψ F.2 G.2 fun κ hκ => ?_)
  have := congrArg (fun u : W Kp Ψ => (u : Kp n → ℂ) ⟨κ, hκ⟩) h
  exact this

theorem inducedTranslateSubspace_le (χ : ℕ → Kˣ → ℂ) (𝒬 : Submodule ℂ (GL (Fin n) K → ℂ)) (hS : Src Kp Ts χ 𝒬) (Ψ : Mx n K → ℂ) (hΨ : Ψ ∈ Ts n) :
    InducedTranslateSubspace Kp χ Ψ ≤ 𝒬 := fun F hF => hS.mem Ψ hΨ F hF.1 hF.2

end

end GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
