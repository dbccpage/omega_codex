import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

def convergentVectors (p : ℕ) [Fact p.Prime] (h R : ℕ) (r : ℝ) : Submodule ℂ_[p] (Fin R → padicComplexPowerSeries p h) where
  carrier := {v | ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r}
  add_mem' := fun ha hb i => add_mem (ha i) (hb i)
  zero_mem' := fun _ => zero_mem _
  smul_mem' := fun a v hv i => by
    rw [Pi.smul_apply, smul_eq_C_mul]
    exact mul_mem (C_mem_tateAlgebraEqualRadius₄ a) (hv i)

theorem smul_vector_eq_C_mul (a : ℂ_[p]) (v : Fin R → padicComplexPowerSeries p h) : a • v = fun i => C a * v i :=
  funext fun i => smul_eq_C_mul (v i) a

theorem lin_vec {κ : Type} [Fintype κ] (c : κ → ℂ_[p]) (v : Fin R → padicComplexPowerSeries p h) (u : κ → Fin R → padicComplexPowerSeries p h) :
    v - ∑ t, c t • u t = fun i => v i - ∑ t, C (c t) * u t i := by
  funext i
  simp only [Pi.sub_apply, Finset.sum_apply, smul_vector_eq_C_mul]

variable {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem act_vector_sub_sum {κ : Type} [Fintype κ] (σ : padicInertiaSubgroup p) (c : κ → ℂ_[p]) (v : Fin R → padicComplexPowerSeries p h)
    (u : κ → Fin R → padicComplexPowerSeries p h) : semilinearVectorAction₂ p act U σ (v - ∑ t, c t • u t) =
      semilinearVectorAction₂ p act U σ v - ∑ t, (σ • c t) • semilinearVectorAction₂ p act U σ (u t) := by
  have e : (fun i => semilinearSeriesAction₂ p act σ ((v - ∑ t, c t • u t) i)) =
      (fun i => semilinearSeriesAction₂ p act σ (v i)) - ∑ t, (σ • c t) • fun i => semilinearSeriesAction₂ p act σ (u t i) := by
    rw [lin_vec, lin_vec]
    funext i
    simp only [action_eq_powerSeriesActionRingHom, map_sub, map_sum, map_mul, powerSeriesActionRingHom_C]
  unfold semilinearVectorAction₂
  rw [e, Matrix.mulVec_sub, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

theorem actV_mem (k : ℕ) (σ : padicInertiaSubgroup p) {v : Fin R → padicComplexPowerSeries p h} (hv : v ∈ convergentVectors p h R (torsionPointRadius p k)) :
    semilinearVectorAction₂ p act U σ v ∈ convergentVectors p h R (torsionPointRadius p k) := by
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ_[p], ‖cc‖ = torsionPointRadius p k := (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) k).2.2
  have hY : isSubstAction (semilinearSeriesAction₂ p act) (fun σ => Matrix.of (openActionMatrixEntry p act σ)) := fun _ _ => rfl
  have h01 := radius_pos_and_lt_one (p := p) k
  rw [← hcc] at hv h01 ⊢
  exact fun i => cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY h01.1 h01.2 U σ v hv i

theorem senOperator_gaussNorm_bound (hS : Sen p act N U T) (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ convergentVectors p h R (torsionPointRadius p k),
    SenOperatorOnVectors p N T v ∈ convergentVectors p h R (torsionPointRadius p k) ∧
      vectorGaussNorm (torsionPointRadius p k) (SenOperatorOnVectors p N T v) ≤ D * vectorGaussNorm (torsionPointRadius p k) v := by
  obtain ⟨hr0, hr1⟩ := radius_pos_and_lt_one (p := p) k
  obtain ⟨B, hB0, hB⟩ := SenEquivariance.eq_bd hr0 (-T) fun i j => neg_mem (hS.2.2.1 _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ k) i j)
  obtain ⟨D, hD⟩ := exists_gaussNorm_eulerDerivation_le N hr0 hr1
  refine ⟨|D| + B, by positivity, fun v hv => ?_⟩
  have hv' : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := hv
  have e : ∀ i, SenOperatorOnVectors p N T v i = LogarithmicVectorField p N (v i) - (-T).mulVec v i := fun i => by
    rw [Matrix.neg_mulVec, Pi.neg_apply, sub_neg_eq_add, SenOperatorOnVectors]
  have h0 := vectorGaussNorm_nonneg₂ (r := torsionPointRadius p k) v
  have hE := fun i => eulerDerivation_mem_tateAlgebra N hr0 hr1 (hv' i)
  refine ⟨fun i => ?_, vectorGaussNorm_le_of_forall_le₂ (by positivity) fun i => ?_⟩
  · rw [e]
    exact sub_mem (hE i) ((hB v hv').1 i)
  · rw [e]
    have h1 := hD _ (hv' i)
    have h2 := (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans (hB v hv').2
    have h3 := polyradiusGaussNorm_le_vectorGaussNorm₂ (r := torsionPointRadius p k) v i
    have h4 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin h => torsionPointRadius p k) (v i)
    refine (der_gauss_sub hr0 (hE i) ((hB v hv').1 i)).trans (max_le ?_ ?_) <;>
      nlinarith [le_abs_self D, abs_nonneg D]

def senOperatorConvergent (hS : Sen p act N U T) (k : ℕ) : convergentVectors p h R (torsionPointRadius p k) →ₗ[ℂ_[p]] convergentVectors p h R (torsionPointRadius p k) where
  toFun v := ⟨SenOperatorOnVectors p N T v, ((senOperator_gaussNorm_bound hS k).choose_spec.2 v v.2).1⟩
  map_add' v w := Subtype.ext (funext fun i => by
    simp only [SenOperatorOnVectors, Submodule.coe_add, Pi.add_apply, eulerDerivation_add, Matrix.mulVec_add]
    ring)
  map_smul' a v := Subtype.ext (funext fun i => by
    simp only [SenOperatorOnVectors, Submodule.coe_smul, Matrix.mulVec_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_C_mul,
      eulerDerivation_C_mul, mul_add])

def actionConvergent (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (k : ℕ) (σ : padicInertiaSubgroup p)
    (v : convergentVectors p h R (torsionPointRadius p k)) : convergentVectors p h R (torsionPointRadius p k) := ⟨semilinearVectorAction₂ p act U σ v, actV_mem k σ v.2⟩

variable {ι : Type} [Fintype ι] {r : ℝ} (π : convergentVectors p h R r →ₗ[ℂ_[p]] ι → ℂ_[p]) {B : ℝ}

theorem mem_span_differentiable_vectors (hP : Pin p act N r U T) (hbd : ∀ v, ‖π v‖ ≤ B * vectorGaussNorm r v.1) (v : convergentVectors p h R r) :
    π v ∈ Submodule.span ℂ_[p] (Set.range fun u : {u : convergentVectors p h R r // ∃ w, hasSenDerivativeAtRadius p act r act.G U u w} =>
      π u) := by
  rw [← SetLike.mem_coe, ← (Submodule.closed_of_finiteDimensional _).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hB : 0 < |B| + 1 := by positivity
  obtain ⟨n, a, u, hu, hlt⟩ := hP.2 v v.2 (ε / (|B| + 1)) (div_pos hε hB)
  have hm : ∀ l, u l ∈ convergentVectors p h R r := fun l => (hu l).elim fun w hw => hw.1
  refine ⟨∑ l, a l • π ⟨u l, hm l⟩, Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨⟨u l, hm l⟩, hu l⟩, rfl⟩), ?_⟩
  have h1 := hbd (v - ∑ l, a l • ⟨u l, hm l⟩)
  simp only [map_sub, map_sum, map_smul, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul] at h1
  rw [lin_vec] at h1
  rw [dist_eq_norm]
  rw [lt_div_iff₀ hB] at hlt
  have h0 := vectorGaussNorm_nonneg₂ (r := r) (fun i => v.1 i - ∑ t, C (a t) * u t i)
  nlinarith [le_abs_self B]

theorem jet_lim (hbd : ∀ v, ‖π v‖ ≤ B * vectorGaussNorm r v.1) {l : Filter (padicInertiaSubgroup p)} (q : padicInertiaSubgroup p → ℂ_[p])
    (a : padicInertiaSubgroup p → convergentVectors p h R r) (u w : convergentVectors p h R r)
    (hl : Tendsto (fun σ => vectorGaussNorm r fun i => C (q σ) * ((a σ).1 i - u.1 i) - w.1 i) l (𝓝 0)) :
    Tendsto (fun σ => q σ • (π (a σ) - π u)) l (𝓝 (π w)) := by
  have h0 := hl.const_mul B
  rw [mul_zero] at h0
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun σ => ?_) h0)
  have h1 := hbd (q σ • (a σ - u) - w)
  simp only [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul] at h1
  rw [smul_vector_eq_C_mul] at h1
  exact h1

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sen
