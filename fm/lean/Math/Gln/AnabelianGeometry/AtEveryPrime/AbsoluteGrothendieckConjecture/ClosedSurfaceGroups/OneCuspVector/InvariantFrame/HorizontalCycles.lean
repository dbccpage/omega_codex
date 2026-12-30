import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.InvariantFrame.HorizontalCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.InvariantFrame.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNormOperations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ActionInvolution

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles Matrix PowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} (D : PDcAtEveryPrime p h R) {n : ℕ}

theorem A_top_mul_atEveryPrime {f g : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hg : D.A n ⊤ g) : D.A n ⊤ (f * g) := by
  obtain ⟨S, hS⟩ := D.toPBAtEveryPrime.A_ring n (F' := ⊤) le_top
  exact (hS _).mp (S.mul_mem ((hS _).mpr hf) ((hS _).mpr hg))

theorem A_top_sum_atEveryPrime {ι : Type} (s : Finset ι) {f : ι → IteratedPowerSeries D.K} (hf : ∀ i, D.A n ⊤ (f i)) : D.A n ⊤ (∑ i ∈ s, f i) := by
  obtain ⟨S, hS⟩ := D.toPBAtEveryPrime.A_ring n (F' := ⊤) le_top
  exact (hS _).mp (S.sum_mem fun i _ => (hS _).mpr (hf i))

theorem T2_C_of_TT_atEveryPrime (f : TT D.K (D.ρ n)) : T2 (D.r n) (D.ρ n) (C (f : PowerSeries D.K) : IteratedPowerSeries D.K) :=
  (T2_C (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n) _).1.mpr ((mem_tateAlgebra_iff_converges (D.toPBAtEveryPrime.ρ_pos n) _).mp f.2)

theorem A_top_C_atEveryPrime (f : TT D.K (D.ρ n)) : D.A n ⊤ (C (f : PowerSeries D.K) : IteratedPowerSeries D.K) :=
  D.toPBAtEveryPrime.A_T2 n (T2_C_of_TT_atEveryPrime D f) (fun _ _ => Subfield.mem_top _)

theorem gn_C_mul₂_atEveryPrime (f : TT D.K (D.ρ n)) {w : IteratedPowerSeries D.K} (hw : D.A n ⊤ w) :
    D.gn n ((C (f : PowerSeries D.K) : IteratedPowerSeries D.K) * w) = g1 (D.ρ n) (f : PowerSeries D.K) * D.gn n w := by
  rw [(D.toPBAtEveryPrime.componentNorm_eq_and_mul (T2_C_of_TT_atEveryPrime D f) hw).2, PBAtEveryPrime.ga, (T2_C (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n) _).2]

theorem gn_sum_le₂_atEveryPrime {ι : Type} (s : Finset ι) {f : ι → IteratedPowerSeries D.K} (hf : ∀ i, D.A n ⊤ (f i)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i, D.gn n (f i) ≤ c) : D.gn n (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : D.A n ⊤ 0 := by simpa using A_top_sum_atEveryPrime D (∅ : Finset ι) hf
    rw [Finset.sum_empty, (D.toPBAtEveryPrime.componentNorm_eq_zero_iff h0).mpr rfl]; exact hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (D.toPBAtEveryPrime.componentNorm_add_le_max (hf a) (A_top_sum_atEveryPrime D s hf)).trans (max_le (hb a) ih)

theorem gn_mulVec_le_atEveryPrime {U : Matrix (Fin R) (Fin R) (IteratedPowerSeries D.K)} (hU : ∀ i j, D.A n D.F (U i j) ∧ D.gn n (U i j) ≤ 1)
    {v : Fin R → IteratedPowerSeries D.K} (hv : ∀ r, D.A n ⊤ (v r)) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ r, D.gn n (v r) ≤ c) (i : Fin R) :
    D.A n ⊤ ((U *ᵥ v) i) ∧ D.gn n ((U *ᵥ v) i) ≤ c := by
  have hA : ∀ j, D.A n ⊤ (U i j) := fun j => D.toPBAtEveryPrime.levelRing_mono_subfield n le_top (hU i j).1
  rw [show (U *ᵥ v) i = ∑ j, U i j * v j from rfl]
  refine ⟨A_top_sum_atEveryPrime D _ fun j => A_top_mul_atEveryPrime D (hA j) (hv j),
    gn_sum_le₂_atEveryPrime D _ (fun j => A_top_mul_atEveryPrime D (hA j) (hv j)) hc fun j => ?_⟩
  refine (D.toPBAtEveryPrime.componentNorm_mul_le (hA j) (hv j)).trans ?_
  simpa using mul_le_mul (hU i j).2 (hb j) (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 zero_le_one

theorem twistedAction_gn_le_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : ∀ r, D.A n ⊤ (v r)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ r, D.gn n (v r) ≤ c) (i : Fin R) : D.A n ⊤ (D.star σ v i) ∧ D.gn n (D.star σ v i) ≤ c := by
  obtain ⟨h1, h2⟩ := gn_mulVec_le_atEveryPrime D (D.U_A σ n) (v := fun r => D.a2 σ (v r))
    (fun r => ((D.toPBAtEveryPrime.A_a2 σ).1 (hv r)).1) hc (fun r => ((D.toPBAtEveryPrime.A_a2 σ).1 (hv r)).2.1 ▸ hb r) i
  have hk := twoVarTate_planeConst_and_gaussNorm (D.toPBAtEveryPrime.r_pos n) (D.toPBAtEveryPrime.ρ_pos n) (D.ck σ)⁻¹
  have h3 := A_top_mul_atEveryPrime D (D.toPBAtEveryPrime.bracket_mem_levelRing n ⊤ (-D.κ σ)) h1
  rw [PDcAtEveryPrime.star, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨A_top_mul_atEveryPrime D (D.toPBAtEveryPrime.A_T2 n hk.1 fun _ _ => Subfield.mem_top _) h3, ?_⟩
  rw [(D.toPBAtEveryPrime.componentNorm_eq_and_mul hk.1 h3).2, PBAtEveryPrime.ga, hk.2, norm_inv, D.toPBAtEveryPrime.norm_ck_eq_one, inv_one, one_mul, D.toPBAtEveryPrime.componentNorm_bracket_mul _ h1]
  exact h2

theorem gn_le_pi_norm_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) (r : Fin R) : D.gn n (v r) ≤ ‖fun r => D.gn n (v r)‖ :=
  (le_abs_self _).trans (norm_le_pi_norm (fun r => D.gn n (v r)) r)

theorem pi_norm_gn_le_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ r, D.gn n (v r) ≤ c) :
    ‖fun r => D.gn n (v r)‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun r => by
    rw [Real.norm_of_nonneg (D.toPBAtEveryPrime.componentNorm_nonneg_and_spectralNorm_nonneg n _).1]; exact hb r

theorem twistedAction_horizontal_atEveryPrime (σ : D.Γ) {v : Fin R → IteratedPowerSeries D.K} (hv : D.IsHorizontalCycle n ⊤ v) : D.IsHorizontalCycle n ⊤ (D.star σ v) :=
  ⟨fun i => (twistedAction_gn_le_atEveryPrime D σ hv.1 (norm_nonneg _) (gn_le_pi_norm_atEveryPrime D v) i).1, eigP_twistedAction_atEveryPrime D σ hv.2.1, d_twistedAction_eq_zero_atEveryPrime D σ hv.2.2⟩

theorem horizontal_sum_C_smul_atEveryPrime {e : Fin m → Fin R → IteratedPowerSeries D.K} (he : ∀ l, D.IsHorizontalCycle n ⊤ (e l)) (f : Fin m → TT D.K (D.ρ n)) :
    D.IsHorizontalCycle n ⊤ (∑ l, (C (f l : PowerSeries D.K) : IteratedPowerSeries D.K) • e l) := by
  refine ⟨fun r => ?_, isThetaEigenvector_sum fun l => eig_C (he l).2.1 _, ?_⟩
  · rw [Finset.sum_apply]
    exact A_top_sum_atEveryPrime D _ fun l => A_top_mul_atEveryPrime D (A_top_C_atEveryPrime D _) ((he l).1 r)
  · have := fun l => (he l).2.2
    unfold PDcAtEveryPrime.d at this ⊢
    simp [planeDifferential_sum, planeDifferential_smul, this]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
