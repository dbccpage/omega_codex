import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.BasisStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.GramBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Descent

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type}

def equalColumnsMatrix₂ (v : I → ℂ_[p]) : I → I → ℂ_[p] := fun i _ => v i

theorem c0_bdd {v : I → ℂ_[p]} (hv : tendstoZeroCofinite p v) : ∃ C, 0 ≤ C ∧ ∀ i, ‖v i‖ ≤ C := by
  have hv' : Tendsto v cofinite (𝓝 0) := hv
  have hS : {i | ¬ ‖v i‖ < 1}.Finite := by
    simpa only [dist_zero_right] using eventually_cofinite.1 (Metric.tendsto_nhds.1 hv' 1 one_pos)
  have h0 : 0 ≤ ∑ i ∈ hS.toFinset, ‖v i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨1 + ∑ i ∈ hS.toFinset, ‖v i‖, by positivity, fun i => ?_⟩
  by_cases hi : ‖v i‖ < 1
  · linarith
  · have hmem : i ∈ hS.toFinset := by simpa using hi
    have := Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) hmem
    linarith

theorem isMat_col {v : I → ℂ_[p]} (hv : tendstoZeroCofinite p v) : isNullColMatrix (equalColumnsMatrix₂ v) := by
  obtain ⟨C, -, hC⟩ := c0_bdd hv
  exact ⟨⟨C, fun i _ => hC i⟩, fun _ => hv⟩

theorem vnorm_le [Nonempty I] {v : I → ℂ_[p]} {M : ℝ} (h : ∀ i, ‖v i‖ ≤ M) :
    vectorSupNorm p v ≤ M := ciSup_le h

theorem norm_apply_le_vectorSupNorm {v : I → ℂ_[p]} {C : ℝ} (hC : ∀ i, ‖v i‖ ≤ C) (i : I) :
    ‖v i‖ ≤ vectorSupNorm p v :=
  le_ciSup (f := fun i => ‖v i‖) ⟨C, by rintro _ ⟨j, rfl⟩; exact hC j⟩ i

theorem matrixSupNorm_equalColumnsMatrix [Nonempty I] (v : I → ℂ_[p]) :
    matrixSupNorm (equalColumnsMatrix₂ v) = vectorSupNorm p v := by
  simp only [matrixSupNorm, equalColumnsMatrix₂, vectorSupNorm, ciSup_const]

theorem scal_mul_val (c : ℂ_[p]) (X : nullColMatrix ℂ_[p] I) (i j : I) :
    (nullColScalarMatrix c * X).1 i j = c * X.1 i j := by
  classical
  rw [nullColMatrix_val_mul]
  unfold tsumMatrixMul
  rw [tsum_eq_single i (fun k hk => by simp [nullColScalarMatrix, infiniteIdentityMatrix, Ne.symm hk])]
  simp [nullColScalarMatrix, infiniteIdentityMatrix]

def czeroMatrixGaloisHom (σ : baseGaloisGroup p) : nullColMatrix ℂ_[p] I →+* nullColMatrix ℂ_[p] I :=
  nullColMatrixMap (MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] σ) (fun x => norm_baseGaloisGroup_smul p σ x)

theorem czeroMatrixGaloisHom_val (σ : baseGaloisGroup p) (X : nullColMatrix ℂ_[p] I) (i j : I) :
    (czeroMatrixGaloisHom σ X).1 i j = σ • X.1 i j := rfl

theorem czeroMatrixGaloisHom_norm (σ : baseGaloisGroup p) (X : nullColMatrix ℂ_[p] I) : ‖czeroMatrixGaloisHom σ X‖ = ‖X‖ :=
  nullColMatrixMap_norm _ _ X

theorem orbit_c0 [Nonempty I] {a : I → ℂ_[p]} (ha : tendstoZeroCofinite p a) :
    Tendsto (fun σ : baseGaloisGroup p => vectorSupNorm p (fun k => σ • a k - a k)) (𝓝 1) (𝓝 0) := by
  have ha' : Tendsto a cofinite (𝓝 0) := ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hS : {k | ¬ ‖a k‖ < ε / 2}.Finite := by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 ha' _ (half_pos hε))
  have hcont : ∀ k, ∀ᶠ σ in 𝓝 (1 : baseGaloisGroup p), ‖σ • a k - a k‖ < ε / 2 := by
    intro k
    have hc : Continuous fun σ : baseGaloisGroup p => σ • a k :=
      sub_orbit_cont (padicInertiaSubgroup p) (a k)
    have := (hc.tendsto 1)
    have e1 : (1 : baseGaloisGroup p) • a k = a k := one_smul _ _
    rw [e1] at this
    have h2 := Metric.tendsto_nhds.1 this _ (half_pos hε)
    filter_upwards [h2] with σ hσ
    rwa [dist_eq_norm] at hσ
  have hall : ∀ᶠ σ in 𝓝 (1 : baseGaloisGroup p), ∀ k ∈ hS.toFinset, ‖σ • a k - a k‖ < ε / 2 :=
    (Finset.eventually_all _).2 (fun k _ => hcont k)
  filter_upwards [hall] with σ hσ
  have hnn : 0 ≤ vectorSupNorm p (fun k => σ • a k - a k) :=
    Real.iSup_nonneg (fun _ => norm_nonneg _)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
  refine lt_of_le_of_lt (vnorm_le (M := ε / 2) (fun k => ?_)) (half_lt_self hε)
  by_cases hk : ‖a k‖ < ε / 2
  · have h1 := IsUltrametricDist.norm_add_le_max (σ • a k) (-(a k))
    rw [← sub_eq_add_neg, norm_neg, norm_baseGaloisGroup_smul] at h1
    exact h1.trans (max_le hk.le hk.le)
  · exact (hσ k (by simpa using hk)).le

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
