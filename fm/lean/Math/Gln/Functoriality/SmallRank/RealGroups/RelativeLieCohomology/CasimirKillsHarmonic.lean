import Gln.Functoriality.SmallRank.HarmonicAnalysis.BumpFunctions.InvariantCutoff
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ContinuousRepresentatives
import Gln.Functoriality.SmallRank.Adeles.StrongApproximation.TotallyComplexField
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Convolution
import Gln.Functoriality.SmallRank.HarmonicAnalysis.BumpFunctions.UnitaryConjugationInvariant
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Statements
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace CasimirKillsHarmonicCochain

section A
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}

open CodifferentialOrthogonal WedgeContractionCliffordRelations BasicFormProjection FirstOrderOperators LocallySymmetricDeRham.ContinuousRepresentative
abbrev piL (g : Glob G Gf) : UnitaryContinuousRep G := (lTwoClosureRep (hSig0 g) g.hD).comp g.j1 (g.e.symm.continuous.comp (continuous_id.prodMk continuous_const))
theorem rho_L (z : G) (v : QuotientL2Space g) : (piL g).ρ z v = rightTranslateL2 g (g.j1 z) v := rfl
theorem smooth_matrixCoefficient_of_smoothVector {v : QuotientL2Space g} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g)) (w : QuotientL2Space g) : IsLocallySmoothRestriction S.toLG fun z => ⟪w, (piL g).ρ z v⟫_ℂ := fun x => by
  obtain ⟨F, h1, h2⟩ := hv x
  exact ⟨fun a => ⟪w, F a⟫_ℂ, ((innerSL ℂ w).restrictScalars ℝ).contDiff.comp h1, by filter_upwards [h2] with y hy; rw [hy]⟩
theorem deriv_matrixCoefficient_one {v : QuotientL2Space g} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g)) (w : QuotientL2Space g) (Z : S.g) :
    dL S.toLG Z (fun z => ⟪w, (piL g).ρ z v⟫_ℂ) 1 = ⟪w, S.DL (piL g) Z v⟫_ℂ := by
  have h := SmoothVectorEstimates.hD0 (S := S) (π := piL g) (v := v) hv Z
  have h2 := SmoothVectorEstimates.cL (innerSL ℂ w) h
  simp only [dL, mul_one]
  exact h2.deriv
theorem inner_smoothingOp_eq_integral {α : G → ℂ} (hα : Continuous α) (cα : HasCompactSupport α) (w v : QuotientL2Space g) :
    ⟪w, smoothingOp g α v⟫_ℂ = ∫ z, α z * ⟪w, (piL g).ρ z v⟫_ℂ ∂g.μG := by
  rw [smoothingOp, ← integral_inner (integrable_smul_rightTranslateL2 hα cα _)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [inner_smul_right]
  rfl
theorem weak_equation_smoothVectors (hB : Bump S g.μG) {M : ι → Matrix (Finset ι) (Finset ι) ℂ} {ψ : L2CochainSpace ι g}
    (hz : ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) → ∀ X : L2CochainSpace ι g,
      ⟪smoothedDifferentialOrCodifferential S M (fun x => (a x : ℂ)) X, ψ⟫_ℂ = 0)
    {u : Finset ι → QuotientL2Space g} (hu : ∀ P, u P ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g)) :
    ∑ P, ⟪ψ P, ∑ j, ∑ Q, M j P Q • S.DL (piL g) (S.Y j) (u Q)⟫_ℂ = 0 := by
  have := g.hG
  set Gc : Finset ι → Finset ι → G → ℂ := fun P Q z => ⟪ψ P, (piL g).ρ z (u Q)⟫_ℂ with hG
  have gs : ∀ P Q, IsLocallySmoothRestriction S.toLG (Gc P Q) := fun P Q => smooth_matrixCoefficient_of_smoothVector (hu Q) _
  set Hc : G → ℂ := fun z => ∑ P, ∑ j, ∑ Q, M j P Q * dL S.toLG (S.Y j) (Gc P Q) z with hH
  have hc : Continuous Hc := continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun Q _ =>
    continuous_const.mul ((gs P Q).dL _).cont
  have e0 : ∑ P, ⟪ψ P, ∑ j, ∑ Q, M j P Q • S.DL (piL g) (S.Y j) (u Q)⟫_ℂ = Hc 1 := by
    simp only [hH, inner_sum, inner_smul_right, hG, deriv_matrixCoefficient_one (hu _)]
  have key : ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) →
      ∫ z, (a z : ℂ) * Hc z ∂g.μG = 0 := fun a a1 a2 a3 => by
    have ac : IsLocallySmoothRestriction S.toLG fun x => (a x : ℂ) := a1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
    have cc := hasCompactSupport_ofReal_comp a2
    set X : L2CochainSpace ι g := WithLp.toLp 2 fun Q => u Q with hX
    have hXQ : ∀ Q, X Q = u Q := fun _ => rfl
    have h := hz a a1 a2 a3 X
    rw [inner_eq_zero_symm, inner_hc] at h
    have e1 : ∀ P j Q, ⟪ψ P, smoothingOp g (negLeftDeriv S (fun x => (a x : ℂ)) j) (u Q)⟫_ℂ =
        ∫ z, (a z : ℂ) * dL S.toLG (S.Y j) (Gc P Q) z ∂g.μG := fun P j Q => by
      rw [inner_smoothingOp_eq_integral (continuous_negLeftDeriv ac j) (hasCompactSupport_negLeftDeriv cc j)]
      simp only [negLeftDeriv, neg_mul, integral_neg]
      rw [integration_by_parts_left_derivative ac cc (smooth_matrixCoefficient_of_smoothVector (hu Q) _), neg_neg]
    simp only [Bop_apply, hXQ, inner_sum, inner_smul_right, e1] at h
    have ii : ∀ P j Q, Integrable (fun z => (a z : ℂ) * (M j P Q * dL S.toLG (S.Y j) (Gc P Q) z)) g.μG := fun P j Q =>
      ((continuous_ofReal_comp a1.cont).mul (continuous_const.mul ((gs P Q).dL _).cont)).integrable_of_hasCompactSupport cc.mul_right
    simp only [hH, Finset.mul_sum]
    rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun Q _ => ii P j Q]
    refine Eq.trans (Finset.sum_congr rfl fun P _ => ?_) h
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun Q _ => ii P j Q]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun Q _ => ii P j Q]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [mul_left_comm (a _ : ℂ) (M j P Q)]
    exact integral_const_mul _ _
  rw [e0]
  by_contra hne
  have pos : 0 < ‖Hc 1‖ := norm_pos_iff.2 hne
  have tt : Tendsto (fun z => ‖Hc z - Hc 1‖) (𝓝 1) (𝓝 0) := by simpa using ((hc.tendsto 1).sub_const (Hc 1)).norm
  have near1 : ∀ᶠ z in 𝓝 (1 : G), ‖Hc z - Hc 1‖ ≤ ‖Hc 1‖ / 2 := tt.eventually (eventually_le_nhds (half_pos pos))
  obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := hB _ near1
  have n := near (a1.cont.integrable_of_hasCompactSupport a2) a3 a4
    ((continuous_ofReal_comp a1.cont).smul hc |>.integrable_of_hasCompactSupport (hasCompactSupport_ofReal_comp a2).smul_right) fun x hx => a5 x hx
  simp only [smul_eq_mul, key a a1 a2 a6, zero_sub, norm_neg] at n
  linarith
theorem weakly_closed_coclosed_smoothVectors (hB : Bump S g.μG) {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf)) (Jc : IsCompact (J : Set Gf)) {ψ : L2CochainSpace ι g}
    (h : IsHarmonicCochain S g J ψ) {u : Finset ι → QuotientL2Space g} (hu : ∀ P, u P ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g)) :
    ∑ P, ⟪ψ P, ∑ j, ∑ Q, eps ℂ j P Q • S.DL (piL g) (S.Y j) (u Q)⟫_ℂ = 0 ∧
    ∑ P, ⟪ψ P, ∑ j, ∑ Q, (eps ℂ j)ᵀ P Q • S.DL (piL g) (S.Y j) (u Q)⟫_ℂ = 0 := by
  have hz : ∀ M, IsCompactEquivariantSymbol S M → (∀ X b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X (DfOp S M b) → ⟪X, ψ⟫_ℂ = 0) →
      ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) → ∀ X : L2CochainSpace ι g,
      ⟪smoothedDifferentialOrCodifferential S M (fun x => (a x : ℂ)) X, ψ⟫_ℂ = 0 := fun M cochainHeckeHom ho a a1 a2 a3 X => by
    have ac : IsLocallySmoothRestriction S.toLG fun x => (a x : ℂ) := a1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
    rw [Bop_adj M ac (hasCompactSupport_ofReal_comp a2), Bad_zero cochainHeckeHom ac (hasCompactSupport_ofReal_comp a2) (fun k hk x => by simp only [a3 k hk x]) Jo Jc h.lev h.eqK ho, inner_zero_right]
  have e1 := weak_equation_smoothVectors hB (hz (exteriorDerivSymbol ι) (isCompactEquivariantSymbol_exteriorDeriv S) h.od) hu
  have e2 := weak_equation_smoothVectors hB (hz (codifferentialSymbol ι) (isCompactEquivariantSymbol_codifferential S) fun X b hb hX => h.harmonicOrthogonalCodifferential X b hb (by rwa [Df_C] at hX)) hu
  refine ⟨e1, ?_⟩
  have : ∀ P, ∑ j, ∑ Q, (eps ℂ j)ᵀ P Q • S.DL (piL g) (S.Y j) (u Q) = -∑ j, ∑ Q, codifferentialSymbol ι j P Q • S.DL (piL g) (S.Y j) (u Q) := fun P => by
    simp [CodifferentialOrthogonal.codifferentialSymbol]
  simp only [this, inner_neg_right, Finset.sum_neg_distrib, e2, neg_zero]
theorem zcL {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {w : S.CoefficientSystem δ} (hW : ∀ x, w.W x = 1)
    (hB : Bump S g.μG) {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf)) (Jc : IsCompact (J : Set Gf)) {ψ : L2CochainSpace ι g}
    (h : IsHarmonicCochain S g J ψ) (P : Finset ι) : ψ P ∈ SmoothVectorEstimates.WeakCasimirEigenspace S (piL g) 0 := by
  have := g.hG
  have c0 : w.cas = 0 := casimir_eq_zero hW
  let c : Finset ι × δ → (piL g).E := fun p => ψ p.1
  have hCo : c ∈ w.RelativeLieCochains (piL g) := (SmoothVectorEstimates.mem_Co w).2 fun k hk => funext fun p => by
    obtain ⟨P, d⟩ := p
    obtain rfl : d = default := Subsingleton.elim _ _
    refine (tensor_kronecker_trivial_apply hW k _ (fun P => ψ P) P).trans ?_
    have := congrArg (fun X : L2CochainSpace ι g => X P) (h.eqK k hk)
    simp only [mOp_apply] at this
    rw [SmoothVectorEstimates.matrixTensorOperator_apply]
    exact this
  have oo : ∀ x' ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL g) w, SmoothVectorEstimates.ip c (SmoothVectorEstimates.val (S := S) (π := piL g) (SmoothVectorEstimates.dd (piL g) w x')) = 0 ∧
      SmoothVectorEstimates.ip c (SmoothVectorEstimates.val (S := S) (π := piL g) (SmoothVectorEstimates.ds (piL g) w x')) = 0 := fun x' hx' => by
    obtain ⟨o1, o2⟩ := weakly_closed_coclosed_smoothVectors hB Jo Jc h (u := fun Q => (x' (Q, default)).1) (fun P => (x' _).2)
    constructor
    · simp only [SmoothVectorEstimates.ip_eq_sum_inner, Fintype.sum_prod_type, Fintype.sum_unique, SmoothVectorEstimates.val_ap, dd_apply_eq_sum hW]
      exact o1
    · simp only [SmoothVectorEstimates.ip_eq_sum_inner, Fintype.sum_prod_type, Fintype.sum_unique, SmoothVectorEstimates.val_ap, ds_apply_eq_neg_sum hW, inner_neg_right, Finset.sum_neg_distrib]
      rw [show _ = _ from o2, neg_zero]
  have cz : ∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL g) w, SmoothVectorEstimates.ip c (SmoothVectorEstimates.val (S := S) (π := piL g) (SmoothVectorEstimates.PP _ _ (SmoothVectorEstimates.CasimirOnSmoothVectors S (piL g)) x)) = 0 := fun x hx => by
    have e := congrArg (fun y => SmoothVectorEstimates.ip c (SmoothVectorEstimates.val (S := S) (π := piL g) y)) (kuga_identity_casimir_operator w hx)
    simp only [map_add, map_sub, c0, Complex.ofReal_zero, zero_smul, zero_sub, map_neg, (oo _ (SmoothVectorEstimates.ds_mem_smoothInvariantCochains w hx)).1, (oo _ (SmoothVectorEstimates.dd_mem_smoothInvariantCochains w hx)).2,
      add_zero, map_zero] at e
    exact neg_eq_zero.1 e.symm
  intro u
  obtain ⟨x, hx, e⟩ := avg_ex w g.μG u (P, default) hCo
  have : ⟪ψ P, (SmoothVectorEstimates.CasimirOnSmoothVectors S (piL g) u).1⟫_ℂ = 0 := e.symm.trans (cz x hx)
  rw [← inner_conj_symm, this]
  simp
end A
end CasimirKillsHarmonicCochain
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace CasimirKillsHarmonicCochain

section B
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}

open CodifferentialOrthogonal WedgeContractionCliffordRelations BasicFormProjection FirstOrderOperators LocallySymmetricDeRham.ContinuousRepresentative
theorem smoothingOp_mem_smoothVectors {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (v : QuotientL2Space g) : smoothingOp g a v ∈ SmoothVectorEstimates.SmoothVectors₄ S (piL g) := by
  have := g.hG
  obtain ⟨b, hb, e⟩ := SmoothVectorEstimates.IsLocallySmooth.test (L := S.toLG) (f := fun z => a z⁻¹) ha.inv (ca.comp_homeomorph (Homeomorph.inv G))
  have h : smoothingOp g a v = SmoothVectorEstimates.gardingVector S (piL g) g.μG b v := by
    rw [smoothingOp, SmoothVectorEstimates.gardingVector, ← integral_inv_eq_self _ g.μG]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have := congrFun e z
    show a z⁻¹ • _ = b (S.r z) • _
    rw [this]
    rfl
  rw [h]
  exact SmoothVectorEstimates.garding_mem_smooth (π := piL g) g.μG hb v
theorem deriv_smoothingOp {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (Z : S.g) (v : QuotientL2Space g) :
    S.DL (piL g) Z (smoothingOp g a v) = smoothingOp g (fun z => -dL S.toLG Z a z) v := by
  have := g.hG
  refine ext_inner_left ℂ fun w => ?_
  have hv := smoothingOp_mem_smoothVectors ha ca v
  have h1 := SmoothVectorEstimates.cL (innerSL ℂ w) (SmoothVectorEstimates.hD0 hv Z)
  set f : G → ℂ := fun z => ⟪w, (piL g).ρ z v⟫_ℂ with hf
  have fc : Continuous f := continuous_const.inner ((piL g).cont v)
  have e : ∀ x, ⟪w, (piL g).ρ x (smoothingOp g a v)⟫_ℂ = ∫ z, a z * f (x * z) ∂g.μG := fun x => by
    have t : ∀ u, ⟪(piL g).ρ x⁻¹ w, u⟫_ℂ = ⟪w, (piL g).ρ x u⟫_ℂ := fun u => by rw [(piL g).adj, inv_inv]
    rw [← t, inner_smoothingOp_eq_integral ha.cont ca]
    simp only [t, hf, (piL g).mul]
  have h2 := rightDeriv_integral_mul_translate (μ := g.μG) ha ca fc Z 1
  have h3 : ⟪w, S.DL (piL g) Z (smoothingOp g a v)⟫_ℂ = rightLieDerivative₂ S.toLG Z (fun x => ∫ z, a z * f (x * z) ∂g.μG) 1 := by
    have h4 := h1.deriv
    simp only [innerSL_apply_apply] at h4
    rw [← h4]
    simp only [rightLieDerivative₂, one_mul, e]
  rw [h3, h2, inner_smoothingOp_eq_integral (α := fun z => -dL S.toLG Z a z) (ha.dL Z).cont.neg (hasCompactSupport_leftDeriv₂ ca Z).neg]
  simp only [one_mul, neg_mul, integral_neg, hf]
theorem smoothingOp_mem_zero_eigenspace {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) {v : QuotientL2Space g} (hv : v ∈ SmoothVectorEstimates.WeakCasimirEigenspace S (piL g) 0) :
    smoothingOp g a v ∈ SmoothVectorEstimates.WeakCasimirEigenspace S (piL g) 0 := by
  have := g.hG
  have h := SmoothVectorEstimates.CasimirAdjointGraph.int (f := id) g.μG hv (a := a) fun v => integrable_smul_rightTranslateL2 ha ca v
  have e : ∫ z, a z • (piL g).ρ (id z) (((0 : ℝ) : ℂ) • v) ∂g.μG = ((0 : ℝ) : ℂ) • smoothingOp g a v := by simp
  rw [e] at h
  exact h
def sH (g : Glob G Gf) (a : G → ℂ) (X : L2CochainSpace ι g) : L2CochainSpace ι g := WithLp.toLp 2 fun P => smoothingOp g a (X P)
@[simp] theorem sH_apply (a : G → ℂ) (X : L2CochainSpace ι g) (P) : sH g a X P = smoothingOp g a (X P) := rfl
theorem closure_sH (hB : Bump S g.μG) {Z : Set (L2CochainSpace ι g)} (hZ : IsClosed Z) {W : L2CochainSpace ι g}
    (h : ∀ a : G → ℝ, IsLocallySmoothRestriction S.toLG a → HasCompactSupport a → (∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) → sH g (fun x => (a x : ℂ)) W ∈ Z) :
    W ∈ Z := by
  refine hZ.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  set c : ℝ := (Fintype.card (Finset ι) : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  set N : ℝ := c + 1 with hN
  have Np : 0 < N := by positivity
  set η : ℝ := δ / (2 * N) with hη
  have ηp : 0 < η := by positivity
  have tt : Tendsto g.j1 (𝓝 1) (𝓝 1) := by simpa using (j1_cont g).tendsto 1
  have hn : ∀ P, ∀ᶠ z in 𝓝 (1 : G), ‖rightTranslateL2 g (g.j1 z) (W P) - W P‖ ≤ η := fun P =>
    tt.eventually (π0_near (hSig0 g) g.hD (W P) η ηp)
  obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := hB _ (eventually_all.2 hn)
  refine ⟨_, h a a1 a2 a6, ?_⟩
  have := g.hG
  have n : ∀ P, ‖smoothingOp g (fun x => (a x : ℂ)) (W P) - W P‖ ≤ η := fun P =>
    near (a1.cont.integrable_of_hasCompactSupport a2) a3 a4 (integrable_smul_rightTranslateL2 (continuous_ofReal_comp a1.cont) (hasCompactSupport_ofReal_comp a2) (W P)) fun x hx => a5 x hx P
  rw [dist_comm, dist_eq_norm]
  have h2 : ‖sH g (fun x => (a x : ℂ)) W - W‖ ^ 2 ≤ (N * η) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc _ ≤ ∑ _P : Finset ι, η ^ 2 := Finset.sum_le_sum fun P _ => pow_le_pow_left₀ (norm_nonneg _) (n P) 2
      _ = c * η ^ 2 := by simp [hc]
      _ ≤ N ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  have h3 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have h4 : N * η = δ / 2 := by
    rw [hη]; field_simp
  linarith
end B
end CasimirKillsHarmonicCochain
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace CasimirKillsHarmonicCochain

section alg
open CommutingSl2Cochains
variable {ι V I : Type} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype I] [DecidableEq I]
def Tw (D : ι → Module.End ℂ V) (s : Finset ι) : Module.End ℂ (Finset ι → V) := ∑ i ∈ s, ee V i * CommutingSl2Cochains.mL (D i)
def PartialCodifferential (D : ι → Module.End ℂ V) (s : Finset ι) : Module.End ℂ (Finset ι → V) := ∑ i ∈ s, ff V i * CommutingSl2Cochains.mL (D i)
theorem cross (D : ι → Module.End ℂ V) {s s' : Finset ι} (h : ∀ i ∈ s, ∀ j ∈ s', i ≠ j ∧ D i * D j = D j * D i) :
    Tw D s * PartialCodifferential D s' + PartialCodifferential D s' * Tw D s = 0 := by
  rw [Tw, PartialCodifferential, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := s'), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨ne, cm⟩ := h i hi j hj
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply]
  have a1 : CommutingSl2Cochains.mL (D i) (ff V j (CommutingSl2Cochains.mL (D j) c)) = ff V j (CommutingSl2Cochains.mL (D i * D j) c) := (mE_mL_comm _ _ _).symm
  have a2 : CommutingSl2Cochains.mL (D j) (ee V i (CommutingSl2Cochains.mL (D i) c)) = ee V i (CommutingSl2Cochains.mL (D j * D i) c) := (mE_mL_comm _ _ _).symm
  rw [a1, a2, ← cm, ff_ee_anticommutation, if_neg ne]
  simp
variable (pl : ι → I)
abbrev pS (w : I) : Finset ι := Finset.univ.filter fun i => pl i = w
theorem partialDifferential_univ_eq_sum_places (D : ι → Module.End ℂ V) : Tw D Finset.univ = ∑ w, Tw D (pS pl w) := (Finset.sum_fiberwise _ pl _).symm
theorem Sw_univ_eq_sum (D : ι → Module.End ℂ V) : PartialCodifferential D Finset.univ = ∑ w, PartialCodifferential D (pS pl w) := (Finset.sum_fiberwise _ pl _).symm
theorem tot (D : ι → Module.End ℂ V) (hc : ∀ i j, pl i ≠ pl j → D i * D j = D j * D i) :
    Tw D Finset.univ * PartialCodifferential D Finset.univ + PartialCodifferential D Finset.univ * Tw D Finset.univ =
      ∑ w, (Tw D (pS pl w) * PartialCodifferential D (pS pl w) + PartialCodifferential D (pS pl w) * Tw D (pS pl w)) := by
  rw [partialDifferential_univ_eq_sum_places pl, Sw_univ_eq_sum pl, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun a b => PartialCodifferential D (pS pl a) * Tw D (pS pl b)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_single w (fun w' _ ne => cross D fun i hi j hj => ?_) (by simp)
  have h1 : pl i = w := (Finset.mem_filter.1 hi).2
  have h2 : pl j = w' := (Finset.mem_filter.1 hj).2
  have h3 : pl i ≠ pl j := by rw [h1, h2]; exact ne.symm
  exact ⟨fun e => h3 (by rw [e]), hc i j h3⟩
end alg
section inner
open CommutingSl2Cochains
variable {G A ι κ I δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype I] [DecidableEq I] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
def NN (x y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : ℂ := ∑ P, ⟪(x P).1, (y P).1⟫_ℂ
theorem cochainInner_sum_left {J : Type} (s : Finset J) (f : J → Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) (y) : NN (∑ j ∈ s, f j) y = ∑ j ∈ s, NN (f j) y := by
  simp only [NN, Finset.sum_apply, Submodule.coe_sum, sum_inner]
  exact Finset.sum_comm
theorem cochainInner_sum_right {J : Type} (s : Finset J) (f : J → Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) (y) : NN y (∑ j ∈ s, f j) = ∑ j ∈ s, NN y (f j) := by
  simp only [NN, Finset.sum_apply, Submodule.coe_sum, inner_sum]
  exact Finset.sum_comm
theorem cochainInner_real_matrix_transpose (B : Matrix (Finset ι) (Finset ι) ℂ) (hB : ∀ P Q, conj (B P Q) = B P Q) (x y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) :
    NN (mE B x) y = NN x (mE Bᵀ y) := by
  simp only [NN, mE_apply, Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hB,
    Matrix.transpose_apply]
  exact Finset.sum_comm
theorem cochainInner_deriv_skew (Z : S.g) (x y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : NN (CommutingSl2Cochains.mL (SmoothVectorEstimates.D S π Z) x) y = -NN x (CommutingSl2Cochains.mL (SmoothVectorEstimates.D S π Z) y) := by
  simp only [NN, mL_apply_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun P _ => SmoothVectorEstimates.skew Z _ _
variable (S π) in
abbrev FrameDerivative (i : ι) : Module.End ℂ (SmoothVectorEstimates.SmoothVectors₄ S π) := SmoothVectorEstimates.D S π (S.Y i)
theorem cochainInner_partialDifferential_left (s : Finset ι) (x y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : NN (Tw (FrameDerivative S π) s x) y = -NN x (PartialCodifferential (FrameDerivative S π) s y) := by
  simp only [Tw, PartialCodifferential, LinearMap.sum_apply, Module.End.mul_apply, cochainInner_sum_left, cochainInner_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cochainInner_real_matrix_transpose _ (SmoothingOperatorForms.eps_conj i), cochainInner_deriv_skew, ← mE_mL_comm]
theorem cochainInner_partialCodifferential_left (s : Finset ι) (x y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : NN (PartialCodifferential (FrameDerivative S π) s x) y = -NN x (Tw (FrameDerivative S π) s y) := by
  simp only [Tw, PartialCodifferential, LinearMap.sum_apply, Module.End.mul_apply, cochainInner_sum_left, cochainInner_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cochainInner_real_matrix_transpose (eps ℂ i)ᵀ (fun P Q => SmoothingOperatorForms.eps_conj i Q P), cochainInner_deriv_skew, Matrix.transpose_transpose, ← mE_mL_comm]
def nn (y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : ℝ := ∑ P, ‖(y P).1‖ ^ 2
theorem cochainInner_self (y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : NN y y = (nn y : ℂ) := by
  simp only [NN, nn, Complex.ofReal_sum, Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
  rfl
theorem nn_nonneg (y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : 0 ≤ nn y := Finset.sum_nonneg fun _ _ => by positivity
theorem nn_zero {y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π} (h : nn y = 0) : y = 0 := funext fun P => by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h P (Finset.mem_univ _)
  exact Subtype.ext (by simpa using this)
theorem per_place (pl : ι → I) {x : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π}
    (h : (∑ w, (Tw (FrameDerivative S π) (pS pl w) * PartialCodifferential (FrameDerivative S π) (pS pl w) + PartialCodifferential (FrameDerivative S π) (pS pl w) * Tw (FrameDerivative S π) (pS pl w))) x = 0) (w : I) :
    Tw (FrameDerivative S π) (pS pl w) x = 0 ∧ PartialCodifferential (FrameDerivative S π) (pS pl w) x = 0 := by
  have e : ∀ s, NN x ((Tw (FrameDerivative S π) s * PartialCodifferential (FrameDerivative S π) s + PartialCodifferential (FrameDerivative S π) s * Tw (FrameDerivative S π) s) x) =
      -((nn (PartialCodifferential (FrameDerivative S π) s x) + nn (Tw (FrameDerivative S π) s x) : ℝ) : ℂ) := fun s => by
    have h1 := cochainInner_partialCodifferential_left s x (PartialCodifferential (FrameDerivative S π) s x)
    have h2 := cochainInner_partialDifferential_left s x (Tw (FrameDerivative S π) s x)
    rw [cochainInner_self] at h1 h2
    have : NN x ((Tw (FrameDerivative S π) s * PartialCodifferential (FrameDerivative S π) s + PartialCodifferential (FrameDerivative S π) s * Tw (FrameDerivative S π) s) x) =
        NN x (Tw (FrameDerivative S π) s (PartialCodifferential (FrameDerivative S π) s x)) + NN x (PartialCodifferential (FrameDerivative S π) s (Tw (FrameDerivative S π) s x)) := by
      simp only [NN, LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, Submodule.coe_add, inner_add_right, Finset.sum_add_distrib]
    rw [this]
    push_cast
    rw [h1, h2]
    ring
  have z : NN x ((∑ w, (Tw (FrameDerivative S π) (pS pl w) * PartialCodifferential (FrameDerivative S π) (pS pl w) + PartialCodifferential (FrameDerivative S π) (pS pl w) * Tw (FrameDerivative S π) (pS pl w))) x) = 0 := by
    rw [h]; simp [NN]
  rw [LinearMap.sum_apply, cochainInner_sum_right] at z
  simp only [e, Finset.sum_neg_distrib, neg_eq_zero] at z
  have z2 : ∑ w, (nn (PartialCodifferential (FrameDerivative S π) (pS pl w) x) + nn (Tw (FrameDerivative S π) (pS pl w) x)) = 0 := by
    exact_mod_cast z
  have z3 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => add_nonneg (nn_nonneg _) (nn_nonneg _)).1 z2 w (Finset.mem_univ _)
  have a := nn_nonneg (PartialCodifferential (FrameDerivative S π) (pS pl w) x)
  have b := nn_nonneg (Tw (FrameDerivative S π) (pS pl w) x)
  exact ⟨nn_zero (by linarith), nn_zero (by linarith)⟩
variable [Fintype δ] [DecidableEq δ] [Unique δ] (w : S.CoefficientSystem δ) (w1 : ∀ x, w.W x = 1)
include w1
theorem differential_eq_partialDifferential_univ (y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : SmoothVectorEstimates.dd π w (trivialCoefficientCochain y) = trivialCoefficientCochain (Tw (FrameDerivative S π) Finset.univ y) := by
  have : ∀ i, (SmoothVectorEstimates.LeftKroneckerOperator δ (SmoothVectorEstimates.SmoothVectors₄ S π) (eps ℂ i) * SmoothVectorEstimates.aa π w (S.Y i) : Module.End ℂ (Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π)) (trivialCoefficientCochain y) =
      trivialCoefficientCochain (ee _ i (CommutingSl2Cochains.mL (SmoothVectorEstimates.D S π (S.Y i)) y)) := fun i => by
    simp only [Module.End.mul_apply, SmoothVectorEstimates.aa, CochainCompactFixed.dW0 w1, map_zero, add_zero, PP_til_eq_til_mL, EE_til_eq_til_mE]
  simp only [SmoothVectorEstimates.dd, LinearMap.sum_apply, this, Tw, Module.End.mul_apply, trivialCoefficientCochain_sum]
theorem codifferential_eq_neg_partialCodifferential_univ (y : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π) : SmoothVectorEstimates.ds π w (trivialCoefficientCochain y) = -trivialCoefficientCochain (PartialCodifferential (FrameDerivative S π) Finset.univ y) := by
  have : ∀ i, (SmoothVectorEstimates.LeftKroneckerOperator δ (SmoothVectorEstimates.SmoothVectors₄ S π) (eps ℂ i)ᵀ * SmoothVectorEstimates.bb π w (S.Y i) : Module.End ℂ (Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S π)) (trivialCoefficientCochain y) =
      -trivialCoefficientCochain (ff _ i (CommutingSl2Cochains.mL (SmoothVectorEstimates.D S π (S.Y i)) y)) := fun i => by
    simp only [Module.End.mul_apply, SmoothVectorEstimates.bb, CochainCompactFixed.dW0 w1, map_zero, zero_sub, LinearMap.neg_apply, PP_til_eq_til_mL, map_neg, EE_til_eq_til_mE]
  simp only [SmoothVectorEstimates.ds, LinearMap.sum_apply, this, PartialCodifferential, Module.End.mul_apply, trivialCoefficientCochain_sum, Finset.sum_neg_distrib]
theorem kuga_formula_places (pl : ι → I) (hc : ∀ i j, pl i ≠ pl j → SmoothVectorEstimates.D S π (S.Y i) * SmoothVectorEstimates.D S π (S.Y j) = SmoothVectorEstimates.D S π (S.Y j) * SmoothVectorEstimates.D S π (S.Y i))
    {x : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S π} (cs : trivialCoefficientCochain x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w) (hC : ∀ P, SmoothVectorEstimates.CasimirOnSmoothVectors S π (x P) = 0) (v : I) :
    Tw (FrameDerivative S π) (pS pl v) x = 0 ∧ PartialCodifferential (FrameDerivative S π) (pS pl v) x = 0 := by
  refine per_place pl ?_ v
  rw [← tot pl _ hc]
  have k := kuga_formula_casimir w cs
  have c0 : w.cas = 0 := ContinuousRepresentative.casimir_eq_zero w1
  rw [codifferential_eq_neg_partialCodifferential_univ w w1, map_neg, differential_eq_partialDifferential_univ w w1, differential_eq_partialDifferential_univ w w1, codifferential_eq_neg_partialCodifferential_univ w w1, PP_til_eq_til_mL, c0] at k
  funext P
  have k2 := congrFun k (P, default)
  simp only [trivialCoefficientCochain, Pi.add_apply, Pi.neg_apply, Complex.ofReal_zero, zero_smul, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, mL_apply_eq, hC, zero_sub, neg_zero] at k2
  simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, Pi.zero_apply]
  rw [← neg_eq_zero, neg_add]
  exact k2
end inner
end CasimirKillsHarmonicCochain
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace CasimirKillsHarmonicCochain

section D
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}

open CodifferentialOrthogonal WedgeContractionCliffordRelations BasicFormProjection FirstOrderOperators
def PlH {I : Type} (S : Sym G A ι κ) (pl : ι → I) [DecidableEq I] (c : Frm G Gf ι) : Prop := ∀ (w : I) x,
  ∑ i with pl i = w, eps ℂ i *ᵥ dRight S (S.Y i) c x = 0 ∧ ∑ i with pl i = w, (eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) c x = 0
structure Good (S : Sym G A ι κ) (g : Glob G Gf) {r : ℕ} (z : CentralDirections S r) (K₀ : Subgroup Gf) (τ : MonoidAlgebra ℂ Gf) (θ₀ : ℂ)
    (Y : L2CochainSpace ι g) : Prop where
  lev : ∀ u ∈ K₀, matOp 1 (rightTranslateL2 g (g.j2 u)) Y = Y
  cen : ∀ j s, matOp 1 (rightTranslateL2 g (g.j1 (S.ex (z.Z j) s))) Y = Y
  eqK : ∀ q ∈ S.K, matOp (complexify₂ (Lam (S.adp q))) (rightTranslateL2 g (g.j1 q)) Y = Y
  zc : ∀ P, Y P ∈ SmoothVectorEstimates.WeakCasimirEigenspace S (piL g) 0
  ctr : ∀ j, matOp (contr (z.z j)) (rightTranslateL2 g 1) Y = 0
  hk : cochainHeckeAlgebraHom τ Y = θ₀ • Y
theorem sH_mat {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (M : Matrix (Finset ι) (Finset ι) ℂ) (T : QuotientL2Space g →L[ℂ] QuotientL2Space g)
    (hT : ∀ v, T (smoothingOp g a v) = smoothingOp g a (T v)) (X : L2CochainSpace ι g) : matOp M T (sH g a X) = sH g a (matOp M T X) := by
  ext P
  simp only [mOp_apply, sH_apply, hT]
  rw [smoothingOp_sum_smul ha ca]
theorem sH_zero (a : G → ℂ) : sH g a (0 : L2CochainSpace ι g) = 0 := by
  ext P
  simp [smoothingOp]
theorem Good.sH {r : ℕ} {z : CentralDirections S r} {K₀ : Subgroup Gf} {τ : MonoidAlgebra ℂ Gf} {θ₀ : ℂ} {Y : L2CochainSpace ι g} (h : Good S g z K₀ τ θ₀ Y)
    {a : G → ℝ} (a1 : IsLocallySmoothRestriction S.toLG a) (a2 : HasCompactSupport a) (a3 : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) :
    Good S g z K₀ τ θ₀ (sH g (fun x => (a x : ℂ)) Y) := by
  have c1 := continuous_ofReal_comp a1.cont
  have c2 := hasCompactSupport_ofReal_comp a2
  refine ⟨fun u hu => ?_, fun j s => ?_, fun q hq => ?_, fun P => smoothingOp_mem_zero_eigenspace c1 c2 (h.zc P), fun j => ?_, ?_⟩
  · rw [sH_mat c1 c2 _ _ (fun v => rightTranslateL2_j2_smoothingOp c1 c2 u v), h.lev u hu]
  · rw [sH_mat c1 c2 _ _ (fun v => map_smoothingOp_of_comm c1 c2 _ (fun y v => by
      rw [← r0_mul, ← r0_mul, ← map_mul, ← map_mul, z.comm j s y]) v), h.cen j s]
  · rw [sH_mat c1 c2 _ _ (fun v => ?_), h.eqK q hq]
    rw [rightTranslateL2_j1_smoothingOp c1 c2]
    congr 1
    funext y
    have := a3 q⁻¹ (inv_mem hq) y
    rw [inv_inv] at this
    rw [this]
  · rw [sH_mat c1 c2 _ _ (fun v => by rw [r0_one, r0_one]), h.ctr j, sH_zero]
  · ext P
    rw [cochainHeckeAlgebraHom_apply, sH_apply, l2HeckeAlgebraHom_smoothingOp c1 c2, ← cochainHeckeAlgebraHom_apply, h.hk]
    simp only [PiLp.smul_apply, sH_apply, smoothingOp_smul]
theorem class_smoothing_convForm {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) {X : L2CochainSpace ι g} {φ : Frm G Gf ι} (hX : IsL2ClassOfForm g X φ) :
    IsL2ClassOfForm g (sH g a X) (convForm g.μG a φ) := by
  have := g.hG
  intro P
  choose φ' a' b' using hX
  obtain ⟨m, e⟩ := integral_smul_rep_jH_eq_jH_conv (hSig0 g) g.hD g.μG (j1_cont g) ha ca (φ' P)
  refine ⟨⟨_, m⟩, ?_, fun x => ?_⟩
  · rw [sH_apply, ← a' P]
    exact e.symm
  · show ∫ z, a z * (φ' P).1 (x * g.j1 z) ∂g.μG = _
    simp only [convForm, b', e_j1]
theorem exists_rep {r : ℕ} {z : CentralDirections S r} {K₀ : Subgroup Gf} {τ : MonoidAlgebra ℂ Gf} {θ₀ : ℂ} {Y : L2CochainSpace ι g} (h : Good S g z K₀ τ θ₀ Y)
    {J₁ : Subgroup Gf} (J₁o : IsOpen (J₁ : Set Gf)) (J₁c : IsCompact (J₁ : Set Gf)) (J₁le : J₁ ≤ K₀)
    {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) : ∃ φ : Frm G Gf ι, IsL2ClassOfForm g (sH g a Y) φ ∧ Continuous φ := by
  have e : ∀ Q, ∀ k ∈ J₁, rightTranslateL2 g (g.j2 k) (Y Q) = Y Q := fun Q k hk => by
    conv_rhs => rw [← h.lev k (J₁le hk)]
    exact (mOp_one _ Y Q).symm
  choose f hf using fun Q => exists_continuous_eq_smoothingOp ha ca J₁o J₁c (e Q)
  refine ⟨fun x P => (f P).1 (g.e.symm x), fun P => ⟨f P, hf P, fun x => by simp⟩, continuous_pi fun P => (f P).2.1.comp g.e.symm.continuous⟩
theorem form_of_cls {r : ℕ} {z : CentralDirections S r} {K₀ : Subgroup Gf} {τ : MonoidAlgebra ℂ Gf} {θ₀ : ℂ} {Y : L2CochainSpace ι g} (h : Good S g z K₀ τ θ₀ Y)
    {f : Frm G Gf ι} (hR : IsL2ClassOfForm g Y f) (hs : IsSmoothForm₂ S f) :
    Form S (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ K₀) f ∧ z.Bas f ∧ heckeAction₂ τ f = θ₀ • f := by
  refine ⟨⟨⟨fun k hK x => ?_, IsL2ClassOfForm.inv hR, fun u x => ?_⟩, hs⟩, fun j x => ⟨?_, fun t => ?_⟩, ?_⟩
  · have h1 := R0_mOp g hR (complexify₂ (Lam (S.adp k))) (g.j1 k)
    rw [h.eqK k hK] at h1
    have h2 := congrFun (IsL2ClassOfForm.inj g hR h1) x
    rw [h2, e_j1', show x * (k, (1 : Gf)) = (x.1 * k, x.2) from Prod.ext rfl (by simp)]
    rfl
  · have h1 := isL2ClassOfForm_rightTranslate g hR (g.j2 u.1)
    rw [h.lev u.1 u.2, e_j2'] at h1
    have h2 := congrFun (IsL2ClassOfForm.inj g hR h1) x
    rw [h2, show x * ((1 : G), u.1) = (x.1, x.2 * u.1) from Prod.ext (by simp) rfl]
    show _ = ((1 : ℂˣ) : ℂ) • _
    simp
  · have h1 := R0_mOp g hR (contr (z.z j)) 1
    rw [h.ctr j] at h1
    have h2 := congrFun (IsL2ClassOfForm.inj g R0_zero h1) x
    funext P
    have h3 := congrFun h2 P
    simp only [map_one, mul_one] at h3
    exact h3.symm
  · have h1 := isL2ClassOfForm_rightTranslate g hR (g.j1 (S.ex (z.Z j) t))
    rw [h.cen j t, e_j1'] at h1
    have h2 := congrFun (IsL2ClassOfForm.inj g hR h1) x
    rw [h2, show x * (S.ex (z.Z j) t, (1 : Gf)) = (x.1 * S.ex (z.Z j) t, x.2) from Prod.ext rfl (by simp)]
  · have a1 := isL2ClassOfForm_hecke hR τ
    rw [h.hk] at a1
    exact IsL2ClassOfForm.inj g a1 (hR.smul _)
theorem D_comm {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
    [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {i j : ι} (h : (S.Y i).1 * (S.Y j).1 = (S.Y j).1 * (S.Y i).1) :
    SmoothVectorEstimates.D S π (S.Y i) * SmoothVectorEstimates.D S π (S.Y j) = SmoothVectorEstimates.D S π (S.Y j) * SmoothVectorEstimates.D S π (S.Y i) := LinearMap.ext fun v => Subtype.ext (by
  obtain ⟨D', B, h1, h2, h3⟩ := SmoothVectorEstimates.jet v.2
  simp only [Module.End.mul_apply, SmoothVectorEstimates.D_coe, h3]
  rw [h1 (S.Y j).1, h]
  )
theorem co_L {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] {w : S.CoefficientSystem δ} (hW : ∀ x, w.W x = 1) {Y : L2CochainSpace ι g}
    (hK : ∀ q ∈ S.K, matOp (complexify₂ (Lam (S.adp q))) (rightTranslateL2 g (g.j1 q)) Y = Y) : (fun p : Finset ι × δ => Y p.1) ∈ w.RelativeLieCochains (piL g) :=
  (SmoothVectorEstimates.mem_Co w).2 fun k hk => funext fun p => by
    obtain ⟨P, d⟩ := p
    obtain rfl : d = default := Subsingleton.elim _ _
    refine (ContinuousRepresentative.tensor_kronecker_trivial_apply hW k _ (fun P => Y P) P).trans ?_
    have := congrArg (fun X : L2CochainSpace ι g => X P) (hK k hk)
    simp only [mOp_apply] at this
    rw [SmoothVectorEstimates.matrixTensorOperator_apply]
    exact this
theorem zero_of {I : Type} [DecidableEq I] (pl : ι → I) (b : I) (B : ι → Matrix (Finset ι) (Finset ι) ℂ) {α : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG α)
    (ca : HasCompactSupport α) {X : L2CochainSpace ι g} {φ : Frm G Gf ι} (hφ : IsL2ClassOfForm g X φ) (φc : Continuous φ)
    (hz : ∀ P, ∑ i with pl i = b, ∑ Q, B i P Q • smoothingOp g (negLeftDeriv S α i) (X Q) = 0) (x : G × Gf) :
    ∑ i with pl i = b, B i *ᵥ dRight S (S.Y i) (convForm g.μG α φ) x = 0 := by
  set M : ι → Matrix (Finset ι) (Finset ι) ℂ := fun i => if pl i = b then B i else 0 with hM
  have e0 : smoothedDifferentialOrCodifferential S M α X = 0 := by
    ext P
    have : ∀ i, ∑ Q, M i P Q • smoothingOp g (negLeftDeriv S α i) (X Q) = if pl i = b then ∑ Q, B i P Q • smoothingOp g (negLeftDeriv S α i) (X Q) else 0 := fun i => by
      by_cases e : pl i = b <;> simp [hM, e]
    rw [Bop_apply]
    simp only [this]
    rw [← Finset.sum_filter, hz P]
    rfl
  have h1 := R0_Bop M ha ca hφ fun y => φc.comp (continuous_id.prodMk continuous_const)
  rw [e0] at h1
  have h2 := congrFun (IsL2ClassOfForm.inj g R0_zero h1) x
  rw [Finset.sum_filter]
  refine Eq.trans ?_ h2.symm
  simp only [DfOp]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : pl i = b <;> simp [hM, e]
theorem place_zero {δ I : Type} [Fintype δ] [DecidableEq δ] [Unique δ] [Fintype I] [DecidableEq I] (w : S.CoefficientSystem δ) (w1 : ∀ x, w.W x = 1)
    (pl : ι → I) (hcm : ∀ i j, pl i ≠ pl j → (S.Y i).1 * (S.Y j).1 = (S.Y j).1 * (S.Y i).1)
    {r : ℕ} {z : CentralDirections S r} {K₀ : Subgroup Gf} {τ : MonoidAlgebra ℂ Gf} {θ₀ : ℂ} {X : L2CochainSpace ι g} (h : Good S g z K₀ τ θ₀ X)
    {a : G → ℝ} (a1 : IsLocallySmoothRestriction S.toLG a) (a2 : HasCompactSupport a) (a3 : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) {φ : Frm G Gf ι}
    (hφ : IsL2ClassOfForm g X φ) (φc : Continuous φ) : PlH S pl (convForm g.μG (fun x => (a x : ℂ)) φ) := by
  have := g.hG
  have ac : IsLocallySmoothRestriction S.toLG fun x => (a x : ℂ) := a1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
  have cc := hasCompactSupport_ofReal_comp a2
  have hs := h.sH a1 a2 a3
  set v : Finset ι → SmoothVectorEstimates.SmoothVectors₄ S (piL g) := fun P => ⟨smoothingOp g (fun x => (a x : ℂ)) (X P), smoothingOp_mem_smoothVectors ac cc _⟩ with hv
  have hco : CommutingSl2Cochains.trivialCoefficientCochain v ∈ SmoothVectorEstimates.SmoothInvariantCochains (piL g) w := co_L w1 hs.eqK
  have hC : ∀ P, SmoothVectorEstimates.CasimirOnSmoothVectors S (piL g) (v P) = 0 := fun P => Subtype.ext (by
    have := SmoothVectorEstimates.casimir_eq_smul_of_mem_Zc g.μG (S := S) (π := piL g) (v := v P) (hs.zc P)
    simpa using this)
  intro b x
  obtain ⟨k1, k2⟩ := kuga_formula_places w w1 pl (fun i j e => D_comm (hcm i j e)) hco hC b
  have dv : ∀ i Q, ((SmoothVectorEstimates.D S (piL g) (S.Y i)) (v Q)).1 = smoothingOp g (negLeftDeriv S (fun x => (a x : ℂ)) i) (X Q) := fun i Q => deriv_smoothingOp ac cc (S.Y i) (X Q)
  refine ⟨zero_of pl b _ ac cc hφ φc (fun P => ?_) x, zero_of pl b _ ac cc hφ φc (fun P => ?_) x⟩
  · have := congrArg (fun y => (y P).1) k1
    simp only [Tw, LinearMap.sum_apply, Module.End.mul_apply, Finset.sum_apply, CommutingSl2Cochains.mE_apply, CommutingSl2Cochains.mL_apply_eq, Submodule.coe_sum, Submodule.coe_smul,
      FrameDerivative, dv] at this
    exact this
  · have := congrArg (fun y => (y P).1) k2
    simp only [PartialCodifferential, LinearMap.sum_apply, Module.End.mul_apply, Finset.sum_apply, CommutingSl2Cochains.mE_apply, CommutingSl2Cochains.mL_apply_eq, Submodule.coe_sum, Submodule.coe_smul,
      FrameDerivative, dv] at this
    exact this
end D
end CasimirKillsHarmonicCochain
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace CasimirKillsHarmonicCochain

section E
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}

open CodifferentialOrthogonal WedgeContractionCliffordRelations BasicFormProjection FirstOrderOperators
def WeaklyHarmonicCuspidalCochains (S : Sym G A ι κ) (g : Glob G Gf) : Set (L2CochainSpace ι g) := {X | (∀ P, X P ∈ Set.range (incl g)) ∧
  (∀ X' b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X' (dExt S b) → ⟪X', X⟫_ℂ = 0) ∧ ∀ X' b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X' (dCod S b) → ⟪X', X⟫_ℂ = 0}
theorem isClosed_ZS : IsClosed (WeaklyHarmonicCuspidalCochains S g (ι := ι)) := by
  have ev : ∀ P, Continuous fun X : L2CochainSpace ι g => X P := fun P => by fun_prop
  have c1 : IsClosed {X : L2CochainSpace ι g | ∀ P, X P ∈ Set.range (incl g)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun P => (incl_closed g).preimage (ev P)
  have c2 : ∀ D : Frm G Gf ι → Frm G Gf ι, IsClosed {X : L2CochainSpace ι g | ∀ X' b, IsCompactTestForm S (latticeImage g) b → IsL2ClassOfForm g X' (D b) → ⟪X', X⟫_ℂ = 0} := fun D => by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun X' => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  exact c1.inter ((c2 _).inter (c2 _))
theorem core {δ I : Type} [Fintype δ] [DecidableEq δ] [Unique δ] [Fintype I] [DecidableEq I] (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf)
    (w : S.CoefficientSystem δ) (w1 : ∀ x, w.W x = 1) (pl : ι → I) (hcm : ∀ i j, pl i ≠ pl j → (S.Y i).1 * (S.Y j).1 = (S.Y j).1 * (S.Y i).1)
    {r : ℕ} {z : CentralDirections S r} {K₀ : Subgroup Gf} (hKo : IsOpen (K₀ : Set Gf)) {τ : MonoidAlgebra ℂ Gf} {θ₀ : ℂ} (h0 : θ₀ ≠ 0)
    (hkill : ∀ c, Form S (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ K₀) c → z.Bas c → PlH S pl c → ∀ P, SymplecticTransfer.Cuspidal g.Γ g.𝒩 fun x => heckeAction₂ τ c (g.e x) P)
    {X : L2CochainSpace ι g} (h : Good S g z K₀ τ θ₀ X)
    {a : G → ℝ} (a1 : IsLocallySmoothRestriction S.toLG a) (a2 : HasCompactSupport a) (a3 : ∀ k ∈ S.K, ∀ x, a (k * x * k⁻¹) = a x) {φ : Frm G Gf ι}
    (hφ : IsL2ClassOfForm g X φ) (φc : Continuous φ) : sH g (fun x => (a x : ℂ)) X ∈ WeaklyHarmonicCuspidalCochains S g := by
  have := g.hG
  have ac : IsLocallySmoothRestriction S.toLG fun x => (a x : ℂ) := a1.comp (f := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
  have cc := hasCompactSupport_ofReal_comp a2
  set f := convForm g.μG (fun x => (a x : ℂ)) φ with hf
  have hR : IsL2ClassOfForm g (sH g (fun x => (a x : ℂ)) X) f := class_smoothing_convForm (continuous_ofReal_comp a1.cont) cc hφ
  have hs : IsSmoothForm₂ S f := smth_convForm ac cc fun y => φc.comp (continuous_id.prodMk continuous_const)
  have hG := h.sH a1 a2 a3
  obtain ⟨hF, hb, hk⟩ := form_of_cls hG hR hs
  have hp := place_zero w w1 pl hcm h a1 a2 a3 hφ φc
  have d1 : dExt S f = 0 := funext fun x => by
    simp only [dExt]
    rw [← Finset.sum_fiberwise _ pl]
    exact Finset.sum_eq_zero fun b _ => (hp b x).1
  have d2 : dCod S f = 0 := funext fun x => by
    simp only [dCod]
    rw [← Finset.sum_fiberwise _ pl, Finset.sum_eq_zero fun b _ => (hp b x).2]
    simp
  have hH : IsHarmonicCochain S g K₀ _ := isHarmonicCochain_of_closed_coclosed hC hl hR ⟨K₀, hKo, hF⟩ (fun u hu x => by
    have := hF.1.lev ⟨u, hu⟩ x
    refine this.trans ?_
    show ((1 : ℂˣ) : ℂ) • f x = f x
    simp) hF.1.eqK d1 d2
  refine ⟨fun P => ?_, hH.od, hH.harmonicOrthogonalCodifferential⟩
  have hc := hkill f hF hb hp P
  obtain ⟨φ₃, a₃, b₃⟩ := isL2ClassOfForm_hecke hR τ P
  have e3 : φ₃.1 = fun x => heckeAction₂ τ f (g.e x) P := funext b₃
  rw [← e3] at hc
  refine ⟨θ₀⁻¹ • jH (hSig g) ⟨φ₃.1, φ₃.2.1, φ₃.2.2.1, φ₃.2.2.2.1, hc⟩, ?_⟩
  rw [incl_smul, inclusion_classMap_eq]
  have e4 : jH (hSig0 g) ⟨φ₃.1, φ₃.2.1, φ₃.2.2.1, φ₃.2.2.2.1, fun _ h => h.elim⟩ = jH (hSig0 g) φ₃ := rfl
  rw [e4, a₃, hG.hk]
  simp [inv_smul_smul₀ h0]
theorem good_mem {δ I : Type} [Fintype δ] [DecidableEq δ] [Unique δ] [Fintype I] [DecidableEq I] (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) (hB : Bump S g.μG)
    (w : S.CoefficientSystem δ) (w1 : ∀ x, w.W x = 1) (pl : ι → I) (hcm : ∀ i j, pl i ≠ pl j → (S.Y i).1 * (S.Y j).1 = (S.Y j).1 * (S.Y i).1)
    {r : ℕ} {z : CentralDirections S r} {K₀ : Subgroup Gf} (hKo : IsOpen (K₀ : Set Gf)) {τ : MonoidAlgebra ℂ Gf} {θ₀ : ℂ} (h0 : θ₀ ≠ 0)
    (hkill : ∀ c, Form S (latticeImage g) (ArithmeticGroupCohomology.Level.triv ℂ K₀) c → z.Bas c → PlH S pl c → ∀ P, SymplecticTransfer.Cuspidal g.Γ g.𝒩 fun x => heckeAction₂ τ c (g.e x) P)
    {J₁ : Subgroup Gf} (J₁o : IsOpen (J₁ : Set Gf)) (J₁c : IsCompact (J₁ : Set Gf)) (J₁le : J₁ ≤ K₀)
    {Y : L2CochainSpace ι g} (h : Good S g z K₀ τ θ₀ Y) : Y ∈ WeaklyHarmonicCuspidalCochains S g :=
  closure_sH hB isClosed_ZS fun b b1 b2 b3 => closure_sH hB isClosed_ZS fun a a1 a2 a3 => by
    obtain ⟨φ, hφ, φc⟩ := exists_rep h J₁o J₁c J₁le (continuous_ofReal_comp b1.cont) (hasCompactSupport_ofReal_comp b2)
    exact core hC hl w w1 pl hcm hKo h0 hkill (h.sH b1 b2 b3) a1 a2 a3 hφ φc
theorem mm1 (M p : Matrix (Finset ι) (Finset ι) ℂ) (T : QuotientL2Space g →L[ℂ] QuotientL2Space g) (X : L2CochainSpace ι g) :
    matOp M T (matOp p (rightTranslateL2 g 1) X) = matOp (M * p) T X := by
  ext P
  simp only [mOp_apply, r0_one, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm
theorem mm2 (p M : Matrix (Finset ι) (Finset ι) ℂ) (T : QuotientL2Space g →L[ℂ] QuotientL2Space g) (X : L2CochainSpace ι g) :
    matOp p (rightTranslateL2 g 1) (matOp M T X) = matOp (p * M) T X := by
  ext P
  simp only [mOp_apply, r0_one, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm
theorem hecke_eigen_matOp_rightTranslate (p : Matrix (Finset ι) (Finset ι) ℂ) (τ : MonoidAlgebra ℂ Gf) {θ₀ : ℂ} {ψ : L2CochainSpace ι g} (h : cochainHeckeAlgebraHom τ ψ = θ₀ • ψ) :
    cochainHeckeAlgebraHom τ (matOp p (rightTranslateL2 g 1) ψ) = θ₀ • matOp p (rightTranslateL2 g 1) ψ := by
  ext P
  have e : ∀ Q, l2HeckeAlgebraHom τ (ψ Q) = θ₀ • ψ Q := fun Q => by rw [← cochainHeckeAlgebraHom_apply, h]; rfl
  rw [cochainHeckeAlgebraHom_apply]
  simp only [mOp_apply, r0_one, map_sum, map_smul, e, PiLp.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun Q _ => smul_comm _ _ _
theorem good_proj {r : ℕ} (z : CentralDirections S r) {K₀ : Subgroup Gf} {T : Type} {t : T → MonoidAlgebra ℂ Gf} {θ : T → ℂ} {k : ℕ} {ψ : L2CochainSpace ι g}
    (hI : IsComp S g z K₀ t θ k ψ) (hz : ∀ P, ψ P ∈ SmoothVectorEstimates.WeakCasimirEigenspace S (piL g) 0) (x₀ : T) :
    Good S g z K₀ (t x₀) (θ x₀) (matOp (proj z.z) (rightTranslateL2 g 1) ψ) := by
  refine ⟨fun u hu => ?_, fun j s => ?_, fun q hq => ?_, fun P => ?_, fun j => ?_, hecke_eigen_matOp_rightTranslate _ _ (hI.hk x₀)⟩
  · rw [mm1, one_mul]
    conv_lhs => rw [← mul_one (proj z.z), ← mm2, hI.lev u hu]
  · rw [mm1, one_mul]
    conv_lhs => rw [← mul_one (proj z.z), ← mm2, hI.cen j s]
  · rw [mm1, ← (proj_comm_K z hq).eq, ← mm2, hI.eqK q hq]
  · simp only [mOp_apply, r0_one]
    exact Submodule.sum_mem _ fun Q _ => Submodule.smul_mem _ _ (hz Q)
  · rw [mm1, contr_proj z.orth]
    ext P
    simp
end E
end CasimirKillsHarmonicCochain
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed LocallySymmetricDeRham.SmoothParametricIntegrals
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace CasimirKillsHarmonicCochain

section F
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}

open CodifferentialOrthogonal WedgeContractionCliffordRelations BasicFormProjection FirstOrderOperators
variable {δ I : Type} [Fintype δ] [DecidableEq δ] [Unique δ] [Fintype I] [DecidableEq I]
theorem deg_proj {r : ℕ} (z : CentralDirections S r) {k : ℕ} {ψ : L2CochainSpace ι g} (hd : ∀ P : Finset ι, P.card ≠ k → ψ P = 0) {P : Finset ι} (hP : P.card ≠ k) :
    matOp (proj z.z) (rightTranslateL2 g 1) ψ P = 0 := by
  have fx : matOp (BasicFormExactness.prj k) (rightTranslateL2 g 1) ψ = ψ := by
    ext Q
    simp only [mOp_apply, r0_one, BasicFormExactness.prj, Matrix.diagonal_apply]
    by_cases e : Q.card = k <;> simp [e, hd]
  have cm : Commute (proj z.z) (BasicFormExactness.prj k) := proj_comm fun j => BasicFormExactness.P_prj j k
  rw [← fx, mm2, cm.eq, ← mm1]
  simp only [mOp_apply, r0_one, BasicFormExactness.prj, Matrix.diagonal_apply]
  simp [hP]
theorem abs3 (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) (hB : Bump S g.μG) {r : ℕ} (z : CentralDirections S r) {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι} (hh : HarmonicRepresentative (S := S) g i h)
    (hLast : ∀ v : Finset ι → g.π.E, (∀ P, v P ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) →
      (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap v = v) →
      (∀ u : Finset ι → g.π.E, (∀ P, S.SmV g.π1 (u P)) → (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap u = u) →
        ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j) 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 ∧
        ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j)ᵀ 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0) →
      ∃ y, ∀ P, i y (P, default) = v P)
    (hIso : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) y, IsIsotypicVector L M y ↔ Form S (latticeImage g) L (h y))
    (hHk : ∀ (t : MonoidAlgebra ℂ Gf) y, h (M.π.asAlgebraHom t y) = heckeAction₂ t (h y))
    (w : S.CoefficientSystem δ) (w1 : ∀ x, w.W x = 1) (pl : ι → I) (hcm : ∀ i j, pl i ≠ pl j → (S.Y i).1 * (S.Y j).1 = (S.Y j).1 * (S.Y i).1)
    {L : ArithmeticGroupCohomology.Level ℂ Gf} (hχ : ∀ u, L.χ u = 1) {J₁ : Subgroup Gf} (J₁o : IsOpen (J₁ : Set Gf)) (J₁c : IsCompact (J₁ : Set Gf)) (J₁le : J₁ ≤ L.K)
    {T : Type} (t : T → MonoidAlgebra ℂ Gf) (θ : T → ℂ) (x₀ : T) (hθ : θ x₀ ≠ 0)
    (hkill : ∀ c, Form S (latticeImage g) L c → z.Bas c → PlH S pl c → ∀ P, SymplecticTransfer.Cuspidal g.Γ g.𝒩 fun x => heckeAction₂ (t x₀) c (g.e x) P)
    (k : ℕ) {c c' : Frm G Gf ι} (hc : Form S (latticeImage g) L c) (hb : z.Bas c) (hd : HasDegree₂ k c) (hcl : dExt S c = 0) (hcs : HasCompactSupportMod (latticeImage g) c)
    (hc' : IsOpenLevelForm S (latticeImage g) c') (hcs' : HasCompactSupportMod (latticeImage g) c') (hcc : dCod S c' = 0) (hne : formInnerProduct₂ g c c' ≠ 0)
    (he : ∀ x, ∃ b, IsCompactTestForm S (latticeImage g) b ∧ heckeAction₂ (t x) c - θ x • c = dExt S b) :
    ∃ y, y ≠ 0 ∧ IsIsotypicVector L M y ∧ HasDegree₂ k (h y) ∧ z.Bas (h y) ∧ ∀ x, M.π.asAlgebraHom (t x) y = θ x • y := by
  have hKo : IsOpen (L.K : Set Gf) := Subgroup.isOpen_mono J₁le J₁o
  obtain ⟨ψ, xc, X', hx, hX', hI, hn, heq⟩ := exists_psi hC hl z hKo t θ k (form_triv hχ hc) (fun j s x => (hb j x).2 s) hd hcl hcs
    hc' hcs' hcc hne he
  have hrm : IsHarmonicCochain S g J₁ ψ := ⟨fun u hu => hI.lev u (J₁le hu), hI.eqK, hI.od, hI.orthogonalCodifferential⟩
  have zc := zcL w1 hB J₁o J₁c hrm
  set Y := matOp (proj z.z) (rightTranslateL2 g 1) ψ with hYd
  have hG : ∀ x, Good S g z L.K (t x) (θ x) Y := good_proj z hI zc
  obtain ⟨hcu, ho, hoc⟩ := good_mem hC hl hB w w1 pl hcm hKo hθ (fun c a b d => hkill c (form_of_triv hχ a) b d) J₁o J₁c J₁le (hG x₀)
  have hH : IsHarmonicCochain S g J₁ Y := ⟨fun u hu => (hG x₀).lev u (J₁le hu), (hG x₀).eqK, ho, hoc⟩
  choose v hv using hcu
  replace hv := fun P => (hv P).symm
  obtain ⟨y₂, e₂⟩ := hLast v (mem_Sm_of_isHarmonicCochain J₁o hH hv) (fun _ hk => harmonic_fixed_K hH hv hk) fun u hu _ => weak_all hB J₁o J₁c hH hv hu
  have hR₂ : IsL2ClassOfForm g Y (h y₂) := R0_rep hv fun P => by
    have := hh.rep y₂ P
    rwa [e₂] at this
  have hF := fun x => form_of_cls (hG x) hR₂ (hh.sm y₂)
  refine ⟨y₂, fun e0 => ?_, ?_, fun x P hP => IsL2ClassOfForm.vanish hR₂ (deg_proj z hI.deg hP) x, (hF x₀).2.1, fun x => ?_⟩
  · have Y0 : Y = 0 := IsL2ClassOfForm.uniq g hR₂ (by rw [e0, map_zero]; exact R0_zero)
    have fx : matOp (proj z.z) (rightTranslateL2 g 1) xc = xc := by
      refine IsL2ClassOfForm.uniq g (R0_hp z hx) ?_
      convert hx using 1
      funext x
      exact proj_fix z.orth fun j => (hb j x).1
    have a := inner_matL_left g (proj z.z) 1 ψ xc
    rw [CodifferentialOrthogonal.proj_H z.orth, inv_one] at a
    have a2 : ⟪Y, xc⟫_ℂ = ⟪ψ, xc⟫_ℂ := by
      have a3 : ⟪matOp (proj z.z) (rightTranslateL2 g 1) ψ, xc⟫_ℂ = ⟪ψ, matOp (proj z.z) (rightTranslateL2 g 1) xc⟫_ℂ := a
      rw [fx] at a3
      exact a3
    rw [Y0, inner_zero_left, heq] at a2
    have p0 : ψ = 0 := inner_self_eq_zero.1 a2.symm
    exact hn (by rw [p0, inner_zero_right])
  · rw [hIso]
    exact form_of_triv hχ (hF x₀).1
  · apply hh.inj
    rw [hHk, map_smul, (hF x).2.2]
end F
end CasimirKillsHarmonicCochain
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
open CodifferentialOrthogonal in
theorem harmonicStatementGL2_holds : HarmonicStatementGL2 := by
  intro hIn0 hAvg E _ _ _ _ u h hh J hJ X t θ x₀ k c c' ht hθ hkill hc hcb hcd hcl hcs hc' hcd' hcs' hcc' hne hev
  obtain ⟨hEP, hStar, hCalc, hFlow, hSmoo, hDecC, hDual, hHR, hHodge⟩ := hIn0
  have hl : HasCompactOpenSubgroupBasis (GLTwoFiniteAdelic E) := u.glTwoFiniteAdelicGroupProperty
  obtain ⟨hO, hCp, hle, -, -, -⟩ := hAvg hCalc E u J hJ
  obtain ⟨-, J₁, J₁o, J₁c, J₁le, -⟩ := hO
  have J₁z : J₁ ≤ (levelWithCentre (E := E) J).K := J₁le.trans hle
  obtain ⟨h₀, hrep, -, -, -, -, hIso, hHk, hLast⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty _ u.w u.d.g _ _ _ _ u.w1 u.glTwoSmoothness u.harm
  have eh : h₀ = h := by
    ext y : 1
    funext x
    ext P
    exact congrFun (ArchimedeanCentralAction.reprUniq (hrep.rep y P) (hh.rep y P)) x
  subst eh
  have hχ : ∀ w, (levelWithCentre (E := E) J).χ w = 1 := fun w => rfl
  have hχ' : ∀ w, (compactLevel (E := E) J).χ w = 1 := fun w => rfl
  have hoC : IsOpen (((compactLevel (E := E) J).K : Subgroup (GLTwoFiniteAdelic E)) : Set (GLTwoFiniteAdelic E)) := Subgroup.isOpen_mono J₁le J₁o
  have hoZ : IsOpen (((levelWithCentre (E := E) J).K : Subgroup (GLTwoFiniteAdelic E)) : Set (GLTwoFiniteAdelic E)) := Subgroup.isOpen_mono J₁z J₁o
  have hcm : ∀ i j, u.pl i ≠ u.pl j → (u.S.Y i).1 * (u.S.Y j).1 = (u.S.Y j).1 * (u.S.Y i).1 := fun i j e => by
    funext p
    show (u.S.Y i).1 p * (u.S.Y j).1 p = (u.S.Y j).1 p * (u.S.Y i).1 p
    by_cases e' : p = u.pl i
    · rw [u.plY j p (by rw [e']; exact e)]
      simp
    · rw [u.plY i p e']
      simp
  refine CasimirKillsHarmonicCochain.abs3 hCalc hl (bump_two u) u.z hh hLast hIso hHk u.w u.w1 u.pl hcm hχ J₁o J₁c J₁z t θ x₀ hθ
    (fun c a b d => hkill c a b fun w x => ?_) k hc hcb hcd hcl hcs
    ⟨_, hoC, form_triv hχ' hc'⟩ hcs' hcc' hne fun x => ?_
  · convert d w x
  · obtain ⟨b, hb, hbs, e⟩ := hev x
    exact ⟨b, ⟨⟨_, hoZ, form_triv hχ hb⟩, hbs⟩, e⟩
end LocallySymmetricDeRham
end
end
