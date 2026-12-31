import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.HorizontalCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.InvariantFrame.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNormOperations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ActionInvolution

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R) {n : ℕ}

theorem A_top_mul₂_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hg : D.A n ⊤ g) : D.A n ⊤ (f * g) := by
  obtain ⟨S, hS⟩ := D.toPBAtEveryPrime.A_ring n (F' := ⊤) le_top
  exact (hS _).mp (S.mul_mem ((hS _).mpr hf) ((hS _).mpr hg))

theorem A_top_sum₂_atEveryPrime {ι : Type} (s : Finset ι) {f : ι → IteratedPowerSeries D.K} (hf : ∀ i, D.A n ⊤ (f i)) : D.A n ⊤ (∑ i ∈ s, f i) := by
  obtain ⟨S, hS⟩ := D.toPBAtEveryPrime.A_ring n (F' := ⊤) le_top
  exact (hS _).mp (S.sum_mem fun i _ => (hS _).mpr (hf i))

theorem T2_C₂_atEveryPrime (f : TT D.K (D.ρ n)) : T2 (D.r n) (D.ρ n) (C (f : PowerSeries D.K) : IteratedPowerSeries D.K) :=
  (T2_C (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n) _).1.mpr ((mem_tateAlgebra_iff_converges (D.toPBAtEveryPrime.ρ_pos n) _).mp f.2)

theorem A_top_C₂_atEveryPrime (f : TT D.K (D.ρ n)) : D.A n ⊤ (C (f : PowerSeries D.K) : IteratedPowerSeries D.K) :=
  D.toPBAtEveryPrime.A_T2 n (T2_C₂_atEveryPrime D f) (fun _ _ => Subfield.mem_top _)

theorem gn_C_mul₃_atEveryPrime (f : TT D.K (D.ρ n)) {w : IteratedPowerSeries D.K} (hw : D.A n ⊤ w) :
    D.gn n ((C (f : PowerSeries D.K) : IteratedPowerSeries D.K) * w) = g1 (D.ρ n) (f : PowerSeries D.K) * D.gn n w := by
  rw [(D.toPBAtEveryPrime.componentNorm_eq_and_mul (T2_C₂_atEveryPrime D f) hw).2, PBAtEveryPrime.ga, (T2_C (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n) _).2]

theorem gn_sum_le₃_atEveryPrime {ι : Type} (s : Finset ι) {f : ι → IteratedPowerSeries D.K} (hf : ∀ i, D.A n ⊤ (f i)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i, D.gn n (f i) ≤ c) : D.gn n (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : D.A n ⊤ 0 := by simpa using A_top_sum₂_atEveryPrime D (∅ : Finset ι) hf
    rw [Finset.sum_empty, (D.toPBAtEveryPrime.componentNorm_eq_zero_iff h0).mpr rfl]; exact hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (D.toPBAtEveryPrime.componentNorm_add_le_max (hf a) (A_top_sum₂_atEveryPrime D s hf)).trans (max_le (hb a) ih)

theorem gn_mulVec_le₂_atEveryPrime {R : ℕ} {U : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)} (hU : ∀ i j, D.A n ⊤ (U i j) ∧ D.gn n (U i j) ≤ 1)
    {v : Fin R → IteratedPowerSeries D.K} (hv : ∀ r, D.A n ⊤ (v r)) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ r, D.gn n (v r) ≤ c) (i : Fin R) :
    D.A n ⊤ ((U *ᵥ v) i) ∧ D.gn n ((U *ᵥ v) i) ≤ c := by
  have hA : ∀ j, D.A n ⊤ (U i j) := fun j => (hU i j).1
  rw [show (U *ᵥ v) i = ∑ j, U i j * v j from rfl]
  refine ⟨A_top_sum₂_atEveryPrime D _ fun j => A_top_mul₂_atEveryPrime D (hA j) (hv j),
    gn_sum_le₃_atEveryPrime D _ (fun j => A_top_mul₂_atEveryPrime D (hA j) (hv j)) hc fun j => ?_⟩
  refine (D.toPBAtEveryPrime.componentNorm_mul_le (hA j) (hv j)).trans ?_
  simpa using mul_le_mul (hU i j).2 (hb j) (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 zero_le_one

theorem A_top_kC_atEveryPrime (a : D.K) : D.A n ⊤ (kC a) :=
  D.toPBAtEveryPrime.A_T2 n (twoVarTate_planeConst_and_gaussNorm (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n) a).1 fun _ _ => Subfield.mem_top _

theorem A_top_cuspVector_atEveryPrime (r : Fin R) : D.A n ⊤ (D.cu r) := by
  rw [D.classVectorEqSum]
  exact A_top_sum₂_atEveryPrime D _ fun a => A_top_mul₂_atEveryPrime D (A_top_kC_atEveryPrime D _) (D.toPBAtEveryPrime.bracket_mem_levelRing n ⊤ a)

theorem A_top_wedge_atEveryPrime {v : Fin R → IteratedPowerSeries D.K} (hv : ∀ r, D.A n ⊤ (v r)) (q : Fin (R * R)) : D.A n ⊤ (wg D.cu v q) := by
  obtain ⟨S, hS⟩ := D.toPBAtEveryPrime.A_ring n (F' := ⊤) le_top
  exact (hS _).mp (S.sub_mem ((hS _).mpr (A_top_mul₂_atEveryPrime D (hv _) (A_top_cuspVector_atEveryPrime D _)))
    ((hS _).mpr (A_top_mul₂_atEveryPrime D (hv _) (A_top_cuspVector_atEveryPrime D _))))

theorem A_top_star_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : ∀ r, D.A n ⊤ (v r)) (i : Fin R) :
    D.A n ⊤ (D.star σ v i) :=
  A_top_mul₂_atEveryPrime D (A_top_mul₂_atEveryPrime D (A_top_kC_atEveryPrime D _) (D.toPBAtEveryPrime.bracket_mem_levelRing n ⊤ _)) (A_top_sum₂_atEveryPrime D Finset.univ fun j =>
    A_top_mul₂_atEveryPrime D (D.toPBAtEveryPrime.levelRing_mono_subfield n le_top (D.U_A σ n i j).1) ((D.toPBAtEveryPrime.A_a2 σ).1 (hv j)).1)

theorem gn_wedge_star_le_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : ∀ q, D.A n ⊤ (wg D.cu v q)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ q, D.gn n (wg D.cu v q) ≤ c) (i : Fin (R * R)) : D.gn n (wg D.cu (D.star σ v) i) ≤ c := by
  have hU : ∀ i j, D.A n ⊤ (D.U σ i j) := fun i j => D.toPBAtEveryPrime.levelRing_mono_subfield n le_top (D.U_A σ n i j).1
  obtain ⟨h1, h2⟩ := gn_mulVec_le₂_atEveryPrime D (U := matrixTensorProduct (D.U σ) (D.U σ)) (fun q q' => ⟨A_top_mul₂_atEveryPrime D (hU _ _) (hU _ _),
    (D.toPBAtEveryPrime.componentNorm_mul_le (hU _ _) (hU _ _)).trans
      (mul_le_one₀ (D.U_A σ n _ _).2 (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 (D.U_A σ n _ _).2)⟩)
    (v := fun r => D.a2 σ (wg D.cu v r))
    (fun r => ((D.toPBAtEveryPrime.A_a2 σ).1 (hv r)).1) hc (fun r => ((D.toPBAtEveryPrime.A_a2 σ).1 (hv r)).2.1 ▸ hb r) i
  have hk := twoVarTate_planeConst_and_gaussNorm (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n) ((D.ck σ)⁻¹ * (D.ck σ)⁻¹)
  have h3 := A_top_mul₂_atEveryPrime D (D.toPBAtEveryPrime.bracket_mem_levelRing n ⊤ (-D.κ σ)) h1
  rw [wedge_twistedAction_atEveryPrime, Pi.smul_apply, smul_eq_mul, mul_assoc, (D.toPBAtEveryPrime.componentNorm_eq_and_mul hk.1 h3).2, PBAtEveryPrime.ga, hk.2, norm_mul, norm_inv,
    D.toPBAtEveryPrime.norm_ck_eq_one, inv_one, one_mul, one_mul, D.toPBAtEveryPrime.componentNorm_bracket_mul _ h1]
  exact h2

theorem gn_le_pi_norm₂_atEveryPrime {R : ℕ} (v : Fin R → IteratedPowerSeries D.K) (r : Fin R) : D.gn n (v r) ≤ ‖fun r => D.gn n (v r)‖ :=
  (le_abs_self _).trans (norm_le_pi_norm (fun r => D.gn n (v r)) r)

theorem pi_norm_gn_le₂_atEveryPrime {R : ℕ} (v : Fin R → IteratedPowerSeries D.K) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ r, D.gn n (v r) ≤ c) :
    ‖fun r => D.gn n (v r)‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun r => by
    rw [Real.norm_of_nonneg (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1]; exact hb r

theorem hor_star_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : D.IsHorizontalCycle₂ n ⊤ v) : D.IsHorizontalCycle₂ n ⊤ (D.star σ v) :=
  ⟨A_top_star_atEveryPrime D σ hv.1, eigQ_twistedAction_atEveryPrime D σ hv.2.1, d_twistedAction_eq_zero₂_atEveryPrime D σ hv.2.2.1, A_top_wedge_atEveryPrime D (A_top_star_atEveryPrime D σ hv.1)⟩

theorem d_sum_smul_eq_zero_atEveryPrime {e : Fin m → Fin R → IteratedPowerSeries D.K} (he : ∀ l, D.d (e l) = 0) (f : Fin m → IteratedPowerSeries D.K) :
    D.d (∑ l, f l • e l) = 0 := by
  unfold ConstantClassModuloVectorDataAtEveryPrime.d at he ⊢
  simp [planeDifferential_sum, planeDifferential_smul, he]

theorem hor_sum_C_smul_atEveryPrime {e : Fin m → Fin R → IteratedPowerSeries D.K} (he : ∀ l, D.IsHorizontalCycle₂ n ⊤ (e l)) (f : Fin m → TT D.K (D.ρ n)) :
    D.IsHorizontalCycle₂ n ⊤ (∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l) := by
  have h1 : ∀ r, D.A n ⊤ ((∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l) r) := fun r => by
    rw [Finset.sum_apply]
    exact A_top_sum₂_atEveryPrime D _ fun l => A_top_mul₂_atEveryPrime D (A_top_C₂_atEveryPrime D _) ((he l).1 r)
  exact ⟨h1, eigQ_sum_atEveryPrime D fun l => eigQ_C_smul_atEveryPrime D (he l).2.1 _, d_sum_smul_eq_zero_atEveryPrime D (fun l => (he l).2.2.1) _,
    A_top_wedge_atEveryPrime D h1⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
