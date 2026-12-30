import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.AlgebraicityStatements
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.HolomorphicSections
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.PolynomialDivisibility
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ReversedPolynomial
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology
open NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
namespace UniformisedCompactification
namespace EisensteinAlgebraicity
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

open Classical in
def eisensteinChartFunction₂ {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a) (j : u.J)
    (L : Matrix RankFourIndex (Fin 2) F) (m : ℕ) (i : ω.I) (y : ComplexPointsOver f) : ℂ :=
  if h : ∃ Z, IsNeg Z ∧ u.π j Z = y.1 then
    poincareEisenstein (u.Γ j) L (2 * m) h.choose * u.φ i j h.choose ^ m else 0

def Grow : Prop := EisensteinSeriesBoundaryValues → (∀ (F : Type) [Field F] [NumberField F] [IsCMField F], MajorantGrowthAlongDisc F) → BranchLiftsWithMonodromy → PiHol →
  ForAllUniformisations fun F _ _ _ _ Y f ω a u => SiegAll F → ∀ j L m i, IsSemi L → IsWt (2 * m) →
    ∀ (W : Y.Opens) (hW : IsAffineOpen W), W ≤ PullbackCoverOpen ω a i → ∀ [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) → IsIntegrallyClosed Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (η : MvPolynomial (Fin n) ℂ) (M : ℕ), η ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ), ∃ C : ℝ,
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → eval (pointCoordinates₂ P σ) η ≠ 0 →
        ‖eisensteinChartFunction₂ u j L m i (jpA hW hA σ)‖ * ‖eval (pointCoordinates₂ P σ) η‖ ^ M ≤ C * (1 + ‖pointCoordinates₂ P σ k‖) ^ M

def Ext : Prop := ∀ (n : ℕ) (B : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra ℂ B]
  (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (g : (B →ₐ[ℂ] ℂ) → ℂ) (b c : B), Function.Injective P → P.toRingHom.Finite →
  c ≠ 0 → (∀ σ : B →ₐ[ℂ] ℂ, σ c ≠ 0 → g σ * σ c = σ b) →
  (∀ R : ℝ, ∃ C : ℝ, ∀ σ : B →ₐ[ℂ] ℂ, ‖pointCoordinates₂ P σ‖ ≤ R → ‖g σ‖ ≤ C) →
  ∃ (e : B) (q : MvPolynomial (Fin n) ℂ), q ≠ 0 ∧ ∀ σ : B →ₐ[ℂ] ℂ, eval (pointCoordinates₂ P σ) q ≠ 0 → g σ = σ e

def Bdd : Prop := ∀ (n : ℕ) (B : Type) [CommRing B] [Algebra ℂ B]
  (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (g : (B →ₐ[ℂ] ℂ) → ℂ), P.toRingHom.Finite →
  (∀ (s : ℕ → B →ₐ[ℂ] ℂ) (σ : B →ₐ[ℂ] ℂ), (∀ x, Tendsto (fun k => s k x) atTop (𝓝 (σ x))) →
    Tendsto (fun k => g (s k)) atTop (𝓝 (g σ))) →
  ∀ R : ℝ, ∃ C : ℝ, ∀ σ : B →ₐ[ℂ] ℂ, ‖pointCoordinates₂ P σ‖ ≤ R → ‖g σ‖ ≤ C

def EisensteinIsSectionFamily : Prop := EisensteinSeriesBoundaryValues → PiHol → ForAllUniformisations fun F _ _ _ _ Y f ω a u => SiegAll F → ∀ j L m, IsSemi L → IsWt (2 * m) →
  UnitarySimilitudeShimura.AutomorphicAmpleness.Fam ω a m (eisensteinChartFunction₂ u j L m) ∧ ∀ i Z, IsNeg Z → ∀ (y : ComplexPointsOver f), u.π j Z = y.1 →
    eisensteinChartFunction₂ u j L m i y = poincareEisenstein (u.Γ j) L (2 * m) Z * u.φ i j Z ^ m

end EisensteinAlgebraicity
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace EisensteinAlgebraicity
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} {m : ℕ}

def HasAxisLineGrowth₂ (f : Y ⟶ Sp ℂ) (ω : Coc X) (a : Y ⟶ X) (S : ω.I → ComplexPointsOver f → ℂ) : Prop :=
  ∀ i (W : Y.Opens) (hW : IsAffineOpen W), W ≤ PullbackCoverOpen ω a i → ∀ [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) → IsIntegrallyClosed Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (η : MvPolynomial (Fin n) ℂ) (M M' : ℕ), η ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ), ∃ C : ℝ,
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → eval (pointCoordinates₂ P σ) η ≠ 0 →
        ‖S i (jpA hW hA σ)‖ * ‖eval (pointCoordinates₂ P σ) η‖ ^ M ≤ C * (1 + ‖pointCoordinates₂ P σ k‖) ^ M'

theorem locReg [IsAffineHom a] (hs : Smooth f) (hL : LineReg2) (hExt : Ext) {S : ω.I → ComplexPointsOver f → ℂ}
    (fam : UnitarySimilitudeShimura.AutomorphicAmpleness.Fam ω a m S) (hG : HasAxisLineGrowth₂ f ω a S) (i₀ : ω.I) {y₀ : ComplexPointsOver f} (h₀ : In y₀ (PullbackCoverOpen ω a i₀)) :
    ∃ (U : Y.Opens) (φ : Γ(Y, U)), In y₀ U ∧ U ≤ PullbackCoverOpen ω a i₀ ∧ ∀ y : ComplexPointsOver f, In y U → S i₀ y = ev U φ y := by
  have hV : IsAffineOpen (PullbackCoverOpen ω a i₀) := (ω.aff i₀).preimage a
  obtain ⟨b, hb1, hb2, dom, ic⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_normal hs hV h₀ h₀
  set D := Y.basicOpen b with hDdef
  have hDa : IsAffineOpen D := hV.basicOpen b
  let := UnitarySimilitudeShimura.AutomorphicAmpleness.algOn f D
  have hA : algebraMap ℂ Γ(Y, D) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f D := rfl
  have sm : Algebra.Smooth ℂ Γ(Y, D) := UnitarySimilitudeShimura.AutomorphicAmpleness.rho_smooth hs hDa
  obtain ⟨s, x, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ Γ(Y, D)
  obtain ⟨η, M, M', hη, hgr⟩ := hG i₀ D hDa hb2 hA dom ic s x hinj hfin
  let : Algebra (MvPolynomial (Fin s) ℂ) Γ(Y, D) := x.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin s) ℂ) Γ(Y, D) :=
    IsScalarTower.of_algebraMap_eq fun z => (x.commutes z).symm
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) Γ(Y, D) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite (MvPolynomial (Fin s) ℂ) Γ(Y, D) := hfin
  let g : (Γ(Y, D) →ₐ[ℂ] ℂ) → ℂ := fun σ => S i₀ (jpA hDa hA σ)
  have hol : ∀ (U : Set (Fin s → ℂ)) (q : (Fin s → ℂ) → (Γ(Y, D) →ₐ[ℂ] ℂ)), IsOpen U →
      (∀ a ∈ U, eval a η ≠ 0) → (∀ a ∈ U, pointCoordinates₂ x (q a) = a) → (∀ b, DifferentiableOn ℂ (fun a => q a b) U) →
      DifferentiableOn ℂ (fun a => g (q a)) U := fun U q hU _ _ h3 a₀ ha₀ => by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd : ∀ b : Γ(Y, D), DifferentiableAt ℂ (fun a => ev D b (jpA hDa hA (q a))) a₀ := fun b => by
      simp only [UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom]
      exact (h3 b).differentiableAt (hU.mem_nhds ha₀)
    exact UnitarySimilitudeShimura.AutomorphicAmpleness.IsLocallyHolomorphicAt.diff (fam.loc i₀ _ ((UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hDa hA (q a₀)).mono hb2)) hDa
      (Eventually.of_forall fun a => UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hDa hA (q a)) hd
  obtain ⟨b', c', hc', hv⟩ := hL s Γ(Y, D) x g η M M' hinj hfin hη hol hgr
  have hbdd : ∀ R : ℝ, ∃ C : ℝ, ∀ σ : Γ(Y, D) →ₐ[ℂ] ℂ, ‖pointCoordinates₂ x σ‖ ≤ R → ‖g σ‖ ≤ C := fun R => by
    have hK : IsCompact {y : ComplexPointsOver f | In y D ∧ ∀ q, ‖ev D (x (MvPolynomial.X q)) y‖ ≤ R} :=
      UnitarySimilitudeShimura.AutomorphicAmpleness.isCompact_K hDa (fun q => x (MvPolynomial.X q)) (fun _ => R) fun e => by
        obtain ⟨Cg, Dg, hC0, hg⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.growth (m := s) (B := Γ(Y, D)) e
        refine ⟨Cg * (1 + max R 0) ^ Dg, fun y hy hq => ?_⟩
        have h1 := hg (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y hy)
        have h2 : ‖UnitarySimilitudeShimura.ExtensionOfPoints.pt s (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y hy)‖ ≤ max R 0 :=
          (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun q => by
            have : UnitarySimilitudeShimura.ExtensionOfPoints.pt s (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y hy) q = ev D (x (MvPolynomial.X q)) y := UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂ hA y hy _
            rw [this]; exact (hq q).trans (le_max_left _ _)
        simp only [UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) hC0)
    have hcont : ContinuousOn (S i₀) {y : ComplexPointsOver f | In y D ∧ ∀ q, ‖ev D (x (MvPolynomial.X q)) y‖ ≤ R} :=
      fun y hy => (fam.loc i₀ y (hy.1.mono hb2)).cont.continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨C, fun σ hσ => hC _ ⟨UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hDa hA σ, fun q => ?_⟩⟩
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom]
    exact (norm_le_pi_norm (pointCoordinates₂ x σ) q).trans hσ
  obtain ⟨e, q, hq0, hqe⟩ := hExt s Γ(Y, D) x g b' c' hinj hfin hc'
    (fun σ hσ => by rw [hv σ hσ, div_mul_cancel₀ _ hσ]) hbdd
  have hjp : ∀ (y : ComplexPointsOver f) (h : In y D), jpA hDa hA (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y h) = y := fun y h =>
    UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hDa (UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hDa hA _) h fun b => by rw [UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom, UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂]
  have hall : ∀ y : ComplexPointsOver f, In y D → S i₀ y = ev D e y := by
    intro y₁ h1
    by_contra hne
    have hcont : ContinuousAt (fun y => S i₀ y - ev D e y) y₁ :=
      (fam.loc i₀ _ (h1.mono hb2)).cont.sub (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont e h1)
    have h2 := hcont.eventually_ne (sub_ne_zero.2 hne)
    have h3 := mem_closure_iff_frequently.1 (UnitarySimilitudeShimura.AutomorphicAmpleness.dense_D hDa hA q hq0 h1)
    obtain ⟨y, hy1, ⟨hy2, hy3⟩⟩ := (h2.and_frequently h3).exists
    apply hy1
    have h4 := hqe (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y hy2) hy3
    simp only [g, hjp, UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂] at h4
    exact sub_eq_zero.2 h4
  exact ⟨D, e, hb1, hb2, hall⟩

end EisensteinAlgebraicity
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace EisensteinAlgebraicity
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
  (u : Unif F f ω a) {j : u.J} {L : Matrix RankFourIndex (Fin 2) F} {m : ℕ}

theorem inv_val (hE : IsHermitianModularForm (u.Γ j) (2 * m) (poincareEisenstein (u.Γ j) L (2 * m))) (i : ω.I) {Z Z' : Frame₃ F} (hZ : IsNeg Z)
    (hZ' : IsNeg Z') (e : u.π j Z = u.π j Z') :
    poincareEisenstein (u.Γ j) L (2 * m) Z * u.φ i j Z ^ m = poincareEisenstein (u.Γ j) L (2 * m) Z' * u.φ i j Z' ^ m := by
  obtain ⟨-, γ, hγ, h, hh, rfl⟩ := (u.eq_iff j j Z Z' hZ hZ').1 e
  have hW := HolomorphicFrames.neg_act ((u.ari j).uni γ hγ) hZ
  have h1 := hE.hom _ h hW hh
  rw [u.φ_hom i j _ h hW hh, u.φ_inv i j Z hZ γ hγ, ← hE.inv γ hγ Z hZ, ← h1]
  ring

theorem eisensteinChartFunction_eq₂ (hE : IsHermitianModularForm (u.Γ j) (2 * m) (poincareEisenstein (u.Γ j) L (2 * m))) (i : ω.I) {Z : Frame₃ F} (hZ : IsNeg Z)
    (y : ComplexPointsOver f) (e : u.π j Z = y.1) : eisensteinChartFunction₂ u j L m i y = poincareEisenstein (u.Γ j) L (2 * m) Z * u.φ i j Z ^ m := by
  have h : ∃ Z, IsNeg Z ∧ u.π j Z = y.1 := ⟨Z, hZ, e⟩
  rw [eisensteinChartFunction₂, dif_pos h]
  exact inv_val u hE i h.choose_spec.1 hZ (h.choose_spec.2.trans e.symm)

theorem eisensteinChartFunction_eq_zero (i : ω.I) {j' : u.J} (hj : j' ≠ j) {Z : Frame₃ F} (hZ : IsNeg Z) (y : ComplexPointsOver f)
    (e : u.π j' Z = y.1) : eisensteinChartFunction₂ u j L m i y = 0 := by
  rw [eisensteinChartFunction₂, dif_neg]
  rintro ⟨Z', hZ', e'⟩
  exact hj ((u.eq_iff j j' Z' Z hZ' hZ).1 (e'.trans e.symm)).1.symm

theorem eisensteinChartFunction_transition₂ (hE : IsHermitianModularForm (u.Γ j) (2 * m) (poincareEisenstein (u.Γ j) L (2 * m))) (i i' : ω.I) (y : ComplexPointsOver f)
    (h : In y (a ⁻¹ᵁ (ω.U i ⊓ ω.U i'))) :
    eisensteinChartFunction₂ u j L m i y = ev _ (UnitarySimilitudeShimura.AutomorphicAmpleness.cc ω a i i') y ^ m * eisensteinChartFunction₂ u j L m i' y := by
  obtain ⟨j', Z, hZ, e⟩ := u.surj y.1 y.2
  by_cases hj : j' = j
  · subst hj
    obtain ⟨y₁, hy₁⟩ := y
    dsimp only at e
    subst e
    have hX : ⊤ ≤ (u.π j' Z ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U i') := h
    have hd : ev _ (UnitarySimilitudeShimura.AutomorphicAmpleness.cc ω a i i') ⟨u.π j' Z, hy₁⟩ = evalAt _ _ hX (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i')) := by
      have := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp (u.π j' Z) a (le_refl _) h hX (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))
      rw [Scheme.Hom.appLE_eq_app] at this
      rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ h]
      exact this.symm
    rw [eisensteinChartFunction_eq₂ u hE i hZ _ rfl, eisensteinChartFunction_eq₂ u hE i' hZ _ rfl, hd, u.φ_chg i i' j' Z hX hZ]
    ring
  · rw [eisensteinChartFunction_eq_zero u i hj hZ y e, eisensteinChartFunction_eq_zero u i' hj hZ y e, mul_zero]

end EisensteinAlgebraicity
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace UniformisedCompactification
namespace EisensteinAlgebraicity
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
  (u : Unif F f ω a) {j : u.J} {L : Matrix RankFourIndex (Fin 2) F} {m : ℕ}

theorem eisensteinChartFunction_locally_holomorphic₂ {n : ℕ} (hs : SmoothOfRelativeDimension n f) (hE : IsHermitianModularForm (u.Γ j) (2 * m) (poincareEisenstein (u.Γ j) L (2 * m)))
    (i : ω.I) {y₀ : ComplexPointsOver f} (h : In y₀ (PullbackCoverOpen ω a i)) : UnitarySimilitudeShimura.AutomorphicAmpleness.IsLocallyHolomorphicAt (eisensteinChartFunction₂ u j L m i) y₀ := by
  classical
  obtain ⟨W, hW, hy, hle, hst⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_std hs h
  let := UnitarySimilitudeShimura.AutomorphicAmpleness.algOn f W
  have : Algebra.IsStandardSmoothOfRelativeDimension n ℂ Γ(Y, W) := hst.toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := Γ(Y, W)) n
  have hfin : Algebra.FiniteType ℂ Γ(Y, W) := inferInstance
  have hf : (hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ f = specMapOfRingHom₂ (algebraMap ℂ Γ(Y, W)) := UnitarySimilitudeShimura.AutomorphicAmpleness.fromSpec_f hW
  have hU : ⊤ ≤ ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) ⁻¹ᵁ ω.U i := by
    intro p _
    change ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) p ∈ ω.U i
    rw [Scheme.Hom.comp_apply]
    exact hle (hW.range_fromSpec ▸ Set.mem_range_self _ : _ ∈ (W : Set Y))
  obtain ⟨c, j', v, hv, hφ, hz⟩ := u.hol i Γ(Y, W) n hW.fromSpec (UnitarySimilitudeShimura.AutomorphicAmpleness.evA y₀ W hy) hf hU
  obtain ⟨t, ht⟩ := c.crd
  let G : (Fin n → ℂ) → ℂ := fun z => if j' = j then poincareEisenstein (u.Γ j) L (2 * m) (v z) * u.φ i j (v z) ^ m else 0
  refine ⟨W, hW, n, t, c.r, G, hy, c.pos, ?_, ?_⟩
  · by_cases hj : j' = j
    · subst hj
      simp only [G, if_pos rfl]
      exact (hE.hol.comp hv fun z hz' => show v z ∈ {Z | IsNeg Z} from (hz z hz').1).mul (hφ.pow m)
    · simp only [G, if_neg hj]
      exact differentiableOn_const (0 : ℂ)
  obtain ⟨S, ε, hε, hS⟩ := c.nhd c.r c.pos
  have e1 : ∀ᶠ z in 𝓝 y₀, ∀ s ∈ S, ‖ev W s z - ev W s y₀‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro s _
    have := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont s hy).tendsto
    rw [Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this ε hε
  filter_upwards [e1, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_in hy] with z h1 h2
  obtain ⟨ζ, hζ, e⟩ := hS (UnitarySimilitudeShimura.AutomorphicAmpleness.evA z W h2) fun s hs' => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]; exact h1 s hs'
  have hζ' := Metric.ball_subset_ball (min_le_left _ _) hζ
  have e3 : ∀ q, ev W (t q) z - ev W (t q) y₀ = ζ q := fun q => by
    have := ht ζ hζ' q
    rw [e, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply] at this
    rw [this]; ring
  have e4 : (fun q => ev W (t q) z - ev W (t q) y₀) = ζ := funext e3
  refine ⟨h2, by rw [e4]; exact hζ', ?_⟩
  rw [e4]
  obtain ⟨h5, h6⟩ := hz ζ hζ'
  have h7 : u.π j' (v ζ) = z.1 := by
    rw [h6, e]
    exact (UnitarySimilitudeShimura.RingValuedSectionValues.eq_spec' hW z.1 h2).symm
  by_cases hj : j' = j
  · subst hj
    simp only [G, if_pos rfl]
    exact eisensteinChartFunction_eq₂ u hE i h5 z h7
  · simp only [G, if_neg hj]
    exact eisensteinChartFunction_eq_zero u i hj h5 z h7

theorem eisensteinChartFunction_section_family {n : ℕ} (hs : SmoothOfRelativeDimension n f) (hE : IsHermitianModularForm (u.Γ j) (2 * m) (poincareEisenstein (u.Γ j) L (2 * m))) :
    UnitarySimilitudeShimura.AutomorphicAmpleness.Fam ω a m (eisensteinChartFunction₂ u j L m) :=
  ⟨fun i i' y h => eisensteinChartFunction_transition₂ u hE i i' y h, fun i _ h => eisensteinChartFunction_locally_holomorphic₂ u hs hE i h⟩

end EisensteinAlgebraicity
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace EisensteinAlgebraicity
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} {m : ℕ}

theorem glue [LocallyOfFiniteType f] [IsAffineHom a] (hs : Smooth f) (hL : LineReg2) (hExt : Ext)
    {S : ω.I → ComplexPointsOver f → ℂ} (fam : UnitarySimilitudeShimura.AutomorphicAmpleness.Fam ω a m S) (hG : HasAxisLineGrowth₂ f ω a S) :
    ∃ s : LocalSectionFamily₂ ω a, ω.Sec a m s ∧ ∀ i (y : ComplexPointsOver f), In y (PullbackCoverOpen ω a i) → S i y = ev _ (s i) y := by
  have := UnitarySimilitudeShimura.AutomorphicAmpleness.isReduced_of_smooth hs
  have hsect : ∀ i₀, ∃ φ : Γ(Y, PullbackCoverOpen ω a i₀), ∀ y : ComplexPointsOver f, In y (PullbackCoverOpen ω a i₀) → S i₀ y = ev _ φ y := fun i₀ => by
    have hr := fun y : {y : ComplexPointsOver f // In y (PullbackCoverOpen ω a i₀)} => locReg hs hL hExt fam hG i₀ y.2
    choose U φ h1 h2 h3 using hr
    have hc : PullbackCoverOpen ω a i₀ ≤ iSup U := UnitarySimilitudeShimura.AutomorphicAmpleness.opens_le_of_complexPoints (f := f) fun y hy => UnitarySimilitudeShimura.AutomorphicAmpleness.in_iSup.2 ⟨⟨y, hy⟩, h1 ⟨y, hy⟩⟩
    obtain ⟨s, hs1⟩ : ∃ s : Γ(Y, PullbackCoverOpen ω a i₀), ∀ y, Y.presheaf.map (homOfLE (h2 y)).op s = φ y :=
      (Y.sheaf.existsUnique_gluing' U (PullbackCoverOpen ω a i₀) (fun y => homOfLE (h2 y)) hc φ
      (fun y y' => UnitarySimilitudeShimura.AutomorphicAmpleness.ext_ev (f := f) fun z hz => by
        have a1 := UnitarySimilitudeShimura.AutomorphicAmpleness.in_inf.1 hz
        change ev _ (Y.presheaf.map (homOfLE inf_le_left).op (φ y)) z =
          ev _ (Y.presheaf.map (homOfLE inf_le_right).op (φ y')) z
        rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ hz, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ hz, ← h3 y z a1.1, ← h3 y' z a1.2])).exists
    refine ⟨s, fun y hy => ?_⟩
    rw [h3 ⟨y, hy⟩ y (h1 _), ← hs1 ⟨y, hy⟩, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ (h1 _)]
  choose s hs using hsect
  refine ⟨s, fun i i' => UnitarySimilitudeShimura.AutomorphicAmpleness.ext_ev (f := f) fun y hy => ?_, hs⟩
  have hi : In y (PullbackCoverOpen ω a i) := hy.mono (a.preimage_mono inf_le_left)
  have hi' : In y (PullbackCoverOpen ω a i') := hy.mono (a.preimage_mono inf_le_right)
  rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ hy, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_mul _ _ hy, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_pow _ _ hy, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ hy, ← hs i y hi, ← hs i' y hi']
  exact fam.tr i i' y hy

def GrowAll : Prop := ForAllUniformisations fun F _ _ _ _ _ f ω a u => SiegAll F → ∀ j L m, IsSemi L → IsWt (2 * m) →
  HasAxisLineGrowth₂ f ω a (eisensteinChartFunction₂ u j L m)

theorem eisenstein_seriesAreSections_of_growth_extension (hAN : EisensteinSeriesBoundaryValues) (hGr : GrowAll) (hExt : Ext) : EisensteinSeriesAreSections := by
  intro F _ _ _ X Y _ f _ ω a _ u hSieg j L m hL hW
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth (domainDim F) f
  have : LocallyOfFiniteType f := inferInstance
  have hE := (hAN F hSieg (u.Γ j) (u.Λ j) u.n L (2 * m) (u.ari j) hL hW).1
  obtain ⟨s, hsec, hval⟩ := glue inferInstance lineReg2 hExt (eisensteinChartFunction_section_family u (n := domainDim F) inferInstance hE)
    (hGr F X Y f ω a u hSieg j L m hL hW)
  refine ⟨s, hsec, fun i j' Z h hZ => ?_⟩
  have hy : In (⟨u.π j' Z, u.ovr j' Z hZ⟩ : ComplexPointsOver f) (PullbackCoverOpen ω a i) := h
  calc evalAt _ _ h (s i) = ev _ (s i) (⟨u.π j' Z, u.ovr j' Z hZ⟩ : ComplexPointsOver f) := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (s i) hy).symm
    _ = eisensteinChartFunction₂ u j L m i ⟨u.π j' Z, u.ovr j' Z hZ⟩ := (hval i _ hy).symm
    _ = _ := by
      dsimp only
      split_ifs with hj
      · subst hj; exact eisensteinChartFunction_eq₂ u hE i hZ _ rfl
      · rw [zero_mul]; exact eisensteinChartFunction_eq_zero u i hj hZ _ rfl

end EisensteinAlgebraicity
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PolynomialGrowthBound

def GrowthWithIndependentExponents₂ : Prop := EisensteinSeriesBoundaryValues → (∀ (F : Type) [Field F] [NumberField F] [IsCMField F], MajorantGrowthAlongDisc F) → BranchLiftsWithMonodromy → PiHol →
  ForAllUniformisations fun F _ _ _ _ Y f ω a u => SiegAll F → ∀ j L m i, IsSemi L → IsWt (2 * m) →
    ∀ (W : Y.Opens) (hW : IsAffineOpen W), W ≤ PullbackCoverOpen ω a i → ∀ [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) → IsIntegrallyClosed Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (η : MvPolynomial (Fin n) ℂ) (M M' : ℕ), η ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ), ∃ C : ℝ,
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → eval (pointCoordinates₂ P σ) η ≠ 0 →
        ‖EisensteinAlgebraicity.eisensteinChartFunction₂ u j L m i (jpA hW hA σ)‖ * ‖eval (pointCoordinates₂ P σ) η‖ ^ M ≤ C * (1 + ‖pointCoordinates₂ P σ k‖) ^ M'

def HodgeBoundNoetherCoords : Prop := ForAllUniformisations fun F _ _ _ _ Y f ω a u => ∀ (i : ω.I) (W : Y.Opens) (hW : IsAffineOpen W),
    W ≤ PullbackCoverOpen ω a i → ∀ [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (a₀ : MvPolynomial (Fin n) ℂ) (K K' : ℕ) (C : ℝ), a₀ ≠ 0 ∧ ∀ (σ : Γ(Y, W) →ₐ[ℂ] ℂ) (j : u.J) (Z : Frame₃ F),
      IsNeg Z → u.π j Z = (jpA hW hA σ).1 →
        ‖u.φ i j Z‖ * ‖eval (pointCoordinates₂ P σ) a₀‖ ^ K ≤ C * (1 + ‖pointCoordinates₂ P σ‖) ^ K' * petF Z

def GrowCov : Prop := BranchLiftsWithMonodromy → ForAllUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (W : Y.Opens) (hW : IsAffineOpen W)
    [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (δ : MvPolynomial (Fin n) ℂ) (R : ℕ), δ ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ),
      ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F) (A : ℝ),
        (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
        ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → eval (pointCoordinates₂ P σ) δ ≠ 0 →
          ∃ β, ∃ v : ℂ, 1 ≤ v.im ∧ |v.re| ≤ 1 ∧ v.im * ‖eval (pointCoordinates₂ P σ) δ‖ ≤ A * (1 + ‖pointCoordinates₂ P σ k‖) ^ R ∧
            u.π (j β) (Z β v) = (jpA hW hA σ).1

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem disc_bound {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) (hT : MajorantGrowthAlongDisc F) {k : ℕ} {g : Frame₃ F → ℂ}
    (hg : HasModerateGrowth₂ Λ k g) : ∃ c : ℕ, ∀ (Zf : ℂ → Frame₃ F), DifferentiableOn ℂ Zf {v | 0 < v.im} →
    (∀ v : ℂ, 0 < v.im → IsNeg (Zf v)) → ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℂ, 1 ≤ v.im → |v.re| ≤ 1 → ‖g (Zf v)‖ ^ 2 * petF (Zf v) ^ k ≤ C * v.im ^ c := by
  obtain ⟨N, hN⟩ := hT
  obtain ⟨C2, c2, hm⟩ := hg
  set n : ℕ := ⌈c2⌉₊ with hn'
  refine ⟨N * n, fun Zf hd hn => ?_⟩
  obtain ⟨C1, hC1, hb⟩ := hN Zf 0 (by simpa using hd) (by simpa using hn) Complex.I (by simp)
  obtain ⟨μ, hμ, hev⟩ := MajorantFiniteness.nrm_low hfg (hn Complex.I (by simp))
  have hlow := hev.self_of_nhds
  refine ⟨max C2 0 * (C1 / μ + 1) ^ n, by positivity, fun v hv hre => ?_⟩
  have hv0 : 0 < v.im := by linarith
  have hpow : 1 ≤ v.im ^ N := one_le_pow₀ hv
  set H : ℝ := C1 * v.im ^ N / μ + 1 with hH
  have hH1 : 1 ≤ H := by
    have : 0 ≤ C1 * v.im ^ N / μ := by positivity
    linarith
  have hZ := hn v hv0
  have key : ∀ w ∈ Λ, w ≠ 0 → 1 ≤ H * nrmF (Zf v) w := by
    intro w hw hw0
    have h1 := (hb v (by simpa using hv) (by simpa using hre) w).1
    have hμw := hlow w hw hw0
    have hnn : 0 ≤ nrmF (Zf v) w :=
      Finset.prod_nonneg fun p _ => MajorantFiniteness.majorantNormSq_nonneg₃ _ (hZ p) _
    simp only [sub_zero] at h1
    have hz : v.im ^ (-(N : ℤ)) * v.im ^ N = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have h2 : C1⁻¹ * v.im ^ (-(N : ℤ)) * μ ≤ nrmF (Zf v) w :=
      le_trans (mul_le_mul_of_nonneg_left hμw (by positivity)) h1
    have h3 : C1 * v.im ^ N / μ * (C1⁻¹ * v.im ^ (-(N : ℤ)) * μ) = 1 := by
      field_simp
      rw [mul_comm (v.im ^ N), hz]
    calc (1 : ℝ) = C1 * v.im ^ N / μ * (C1⁻¹ * v.im ^ (-(N : ℤ)) * μ) := h3.symm
      _ ≤ C1 * v.im ^ N / μ * nrmF (Zf v) w := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ H * nrmF (Zf v) w := by rw [hH, add_mul]; linarith
  have hm1 := hm (Zf v) hZ H hH1 key
  have hr : H ^ c2 ≤ H ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (Nat.le_ceil c2)
  rw [Real.rpow_natCast] at hr
  have hHle : H ≤ (C1 / μ + 1) * v.im ^ N := by
    rw [hH, add_mul, one_mul, div_mul_eq_mul_div]
    linarith
  have hHn : H ^ n ≤ (C1 / μ + 1) ^ n * v.im ^ (N * n) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hHle n
  calc ‖g (Zf v)‖ ^ 2 * petF (Zf v) ^ k ≤ C2 * H ^ c2 := hm1
    _ ≤ max C2 0 * H ^ c2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C2 0 * H ^ n := mul_le_mul_of_nonneg_left hr (le_max_right _ _)
    _ ≤ max C2 0 * ((C1 / μ + 1) ^ n * v.im ^ (N * n)) := mul_le_mul_of_nonneg_left hHn (le_max_right _ _)
    _ = max C2 0 * (C1 / μ + 1) ^ n * v.im ^ (N * n) := by ring

theorem disc_half {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) (hT : MajorantGrowthAlongDisc F) {m : ℕ} {g : Frame₃ F → ℂ}
    (hg : HasModerateGrowth₂ Λ (2 * m) g) : ∃ c : ℕ, 1 ≤ c ∧ ∀ (Zf : ℂ → Frame₃ F), DifferentiableOn ℂ Zf {v | 0 < v.im} →
    (∀ v : ℂ, 0 < v.im → IsNeg (Zf v)) → ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℂ, 1 ≤ v.im → |v.re| ≤ 1 → ‖g (Zf v)‖ * petF (Zf v) ^ m ≤ C * v.im ^ c := by
  obtain ⟨c, hc⟩ := disc_bound hfg hT hg
  refine ⟨c + 1, by omega, fun Zf hd hn => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hc Zf hd hn
  refine ⟨1 + C, by linarith, fun v hv hre => ?_⟩
  have h1 := hC v hv hre
  set x := ‖g (Zf v)‖ * petF (Zf v) ^ m
  have hx : x ^ 2 = ‖g (Zf v)‖ ^ 2 * petF (Zf v) ^ (2 * m) := by
    simp only [x]; rw [mul_pow, ← pow_mul, mul_comm m 2]
  have h2 : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have h3 : v.im ^ c ≤ v.im ^ (c + 1) := pow_le_pow_right₀ hv (by omega)
  have h4 : 1 ≤ v.im ^ (c + 1) := one_le_pow₀ hv
  rw [hx] at h2
  calc x ≤ 1 + C * v.im ^ c := by linarith
    _ ≤ v.im ^ (c + 1) + C * v.im ^ (c + 1) := by gcongr
    _ = (1 + C) * v.im ^ (c + 1) := by ring

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
open MvPolynomial Filter Topology
noncomputable section
namespace UniformisedCompactification
namespace PolynomialGrowthBound

theorem eval_le {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    ‖eval x q‖ ≤ (∑ d ∈ q.support, ‖coeff d q‖) * (1 + ‖x‖) ^ q.totalDegree := by
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : ∀ i, ‖x i ^ d i‖ ≤ (1 + ‖x‖) ^ d i := fun i => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_le_pi_norm x i]) _
  calc ∏ i, ‖x i ^ d i‖ ≤ ∏ i, (1 + ‖x‖) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h1 i
    _ = (1 + ‖x‖) ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + ‖x‖) ^ q.totalDegree := by
      refine pow_le_pow_right₀ (by linarith [norm_nonneg x]) ?_
      have := le_totalDegree hd
      rwa [Finsupp.sum_fintype _ _ (by simp)] at this

theorem line_le {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ) (k : Fin n) (z : ℂ) :
    ‖eval (Function.update c k z) q‖ ≤
      ((∑ d ∈ q.support, ‖coeff d q‖) * (1 + ‖c‖) ^ q.totalDegree) * (1 + ‖z‖) ^ q.totalDegree := by
  refine (eval_le q _).trans ?_
  have h : 1 + ‖Function.update c k z‖ ≤ (1 + ‖c‖) * (1 + ‖z‖) := by
    have : ‖Function.update c k z‖ ≤ ‖c‖ + ‖z‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
      by_cases hl : l = k
      · subst hl; rw [Function.update_self]; linarith [norm_nonneg c]
      · rw [Function.update_of_ne hl]; linarith [norm_le_pi_norm c l, norm_nonneg z]
    nlinarith [norm_nonneg c, norm_nonneg z]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem line_eval {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ) (k : Fin n) (z : ℂ) :
    eval (Function.update c k z) q =
      (aeval (fun l => if l = k then Polynomial.X else Polynomial.C (c l)) q).eval z := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, eval_X, aeval_X, Polynomial.eval_mul, hp]
    congr 1
    by_cases h : l = k
    · subst h; simp
    · simp [h]

theorem log_param (w : ℂ) (hw : w ≠ 0) (hw1 : ‖w‖ ≤ Real.exp (-(2 * Real.pi))) :
    ∃ v : ℂ, Complex.exp (2 * Real.pi * Complex.I * v) = w ∧ 1 ≤ v.im ∧ |v.re| ≤ 1 ∧ v.im ≤ 1 / ‖w‖ := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ⟨⟨Complex.arg w / (2 * Real.pi), -Real.log ‖w‖ / (2 * Real.pi)⟩, ?_, ?_, ?_, ?_⟩
  · have e : 2 * Real.pi * Complex.I * (⟨Complex.arg w / (2 * Real.pi), -Real.log ‖w‖ / (2 * Real.pi)⟩ : ℂ) =
        Complex.log w := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im] <;> field_simp
    rw [e, Complex.exp_log hw]
  · show 1 ≤ -Real.log ‖w‖ / (2 * Real.pi)
    rw [le_div_iff₀ (by positivity)]
    have := Real.log_le_log hn hw1
    rw [Real.log_exp] at this
    linarith
  · show |Complex.arg w / (2 * Real.pi)| ≤ 1
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_one (by positivity)]
    linarith [Complex.abs_arg_le_pi w]
  · show -Real.log ‖w‖ / (2 * Real.pi) ≤ 1 / ‖w‖
    have h1 : -Real.log ‖w‖ = Real.log (1 / ‖w‖) := by rw [one_div, Real.log_inv]
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ‖w‖)
    have h3 : 0 ≤ -Real.log ‖w‖ := by
      have := Real.log_le_log hn hw1
      rw [Real.log_exp] at this
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h4 : 1 / ‖w‖ ≤ 1 / ‖w‖ * (2 * Real.pi) := le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
    linarith

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PolynomialGrowthBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
  (u : Unif F f ω a) {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)]
  (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W) {n : ℕ} (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W))
  (δ : MvPolynomial (Fin n) ℂ) (k : Fin n) (c : Fin n → ℂ) (R : ℕ)

def LineCov (U : Set ℂ) : Prop := ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F) (A : ℝ),
  (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
  ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → pointCoordinates₂ P σ k ∈ U → eval (pointCoordinates₂ P σ) δ ≠ 0 →
    ∃ β, ∃ v : ℂ, 1 ≤ v.im ∧ |v.re| ≤ 1 ∧ v.im * ‖eval (pointCoordinates₂ P σ) δ‖ ≤ A * (1 + ‖pointCoordinates₂ P σ k‖) ^ R ∧
      u.π (j β) (Z β v) = (jpA hW hA σ).1

theorem crd_eq_update {σ : Γ(Y, W) →ₐ[ℂ] ℂ} (h : ∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) :
    pointCoordinates₂ P σ = Function.update c k (pointCoordinates₂ P σ k) := by
  funext l
  by_cases hl : l = k
  · subst hl; simp
  · rw [Function.update_of_ne hl, h l hl]

theorem lineCov_of_eval_eq_zero₂ {U : Set ℂ} (h : ∀ y ∈ U, eval (Function.update c k y) δ = 0) : LineCov u hW hA P δ k c R U := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, 0, fun β => β.elim, fun σ hl hy hne => ?_⟩
  rw [crd_eq_update P k c hl] at hne
  exact absurd (h _ hy) hne

theorem lineCov_mono₂ {U V : Set ℂ} (hVU : V ⊆ U) (h : LineCov u hW hA P δ k c R U) : LineCov u hW hA P δ k c R V := by
  obtain ⟨B, hB, j, Z, A, hZ, hc⟩ := h
  exact ⟨B, hB, j, Z, A, hZ, fun σ hl hy hne => hc σ hl (hVU hy) hne⟩

theorem lineCov_union₂ {U V : Set ℂ} (hU : LineCov u hW hA P δ k c R U) (hV : LineCov u hW hA P δ k c R V) :
    LineCov u hW hA P δ k c R (U ∪ V) := by
  obtain ⟨B, hB, j, Z, A, hZ, hc⟩ := hU
  obtain ⟨B', hB', j', Z', A', hZ', hc'⟩ := hV
  refine ⟨B ⊕ B', inferInstance, Sum.elim j j', Sum.elim Z Z', max A A', fun β => ?_, fun σ hl hy hne => ?_⟩
  · cases β with
    | inl β => exact hZ β
    | inr β => exact hZ' β
  · have ht : 0 ≤ (1 + ‖pointCoordinates₂ P σ k‖) ^ R := by positivity
    rcases hy with hy | hy
    · obtain ⟨β, v, h1, h2, h3, h4⟩ := hc σ hl hy hne
      exact ⟨Sum.inl β, v, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht), h4⟩
    · obtain ⟨β, v, h1, h2, h3, h4⟩ := hc' σ hl hy hne
      exact ⟨Sum.inr β, v, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht), h4⟩

theorem lineCov_biUnion₂ (s : Finset ℂ) (U : ℂ → Set ℂ) (h : ∀ p ∈ s, LineCov u hW hA P δ k c R (U p)) :
    LineCov u hW hA P δ k c R (⋃ p ∈ s, U p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lineCov_of_eval_eq_zero₂ u hW hA P δ k c R (U := ∅) (by simp)
  | insert p s hp ih =>
    rw [Finset.set_biUnion_insert]
    exact lineCov_union₂ u hW hA P δ k c R (h p (Finset.mem_insert_self _ _))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

theorem lineCov_of_isCompact₂ {K : Set ℂ} (hK : IsCompact K) (h : ∀ p ∈ K, ∃ U ∈ 𝓝 p, LineCov u hW hA P δ k c R U) :
    LineCov u hW hA P δ k c R K := by
  classical
  choose! U hU hP using h
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U hU
  exact lineCov_mono₂ u hW hA P δ k c R ht (lineCov_biUnion₂ u hW hA P δ k c R t U fun p hp => hP p (htK p hp))

theorem disc_piece (s₀ : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hloc : ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F),
      (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
        pointCoordinates₂ P σ k = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1)
    (U : Set ℂ) (A : ℝ)
    (hU : ∀ y ∈ U, eval (Function.update c k y) δ ≠ 0 → y ≠ s₀ ∧ ‖y - s₀‖ ≤ Real.exp (-(2 * Real.pi)) * ε ∧
      ε / ‖y - s₀‖ * ‖eval (Function.update c k y) δ‖ ≤ A * (1 + ‖y‖) ^ R) :
    LineCov u hW hA P δ k c R U := by
  obtain ⟨B, hB, j, Z, hZ, hc⟩ := hloc
  refine ⟨B, hB, j, Z, A, hZ, fun σ hl hy hne => ?_⟩
  have hx := crd_eq_update P k c hl
  set y := pointCoordinates₂ P σ k with hy'
  have hg : eval (pointCoordinates₂ P σ) δ = eval (Function.update c k y) δ := by rw [hx]
  rw [hg] at hne ⊢
  obtain ⟨hys, hyn, hyb⟩ := hU y hy hne
  have hd : y - s₀ ≠ 0 := sub_ne_zero.2 hys
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  set w : ℂ := (y - s₀) / ε with hwd
  have hw0 : w ≠ 0 := div_ne_zero hd hε'
  have hwn : ‖w‖ = ‖y - s₀‖ / ε := by
    rw [hwd, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hw1 : ‖w‖ ≤ Real.exp (-(2 * Real.pi)) := by rw [hwn, div_le_iff₀ hε]; linarith
  obtain ⟨v, hv, h1, h2, h3⟩ := log_param w hw0 hw1
  have hyv : y = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) := by
    rw [hv, hwd]; field_simp; ring
  obtain ⟨β, hβ⟩ := hc σ hl v (by linarith) hyv
  refine ⟨β, v, h1, h2, ?_, hβ⟩
  calc v.im * ‖eval (Function.update c k y) δ‖ ≤ 1 / ‖w‖ * ‖eval (Function.update c k y) δ‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = ε / ‖y - s₀‖ * ‖eval (Function.update c k y) δ‖ := by rw [hwn, one_div_div]
    _ ≤ _ := hyb

theorem inf_piece (ε : ℝ) (hε : 0 < ε)
    (hloc : ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F),
      (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
        pointCoordinates₂ P σ k * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1)
    (U : Set ℂ) (A : ℝ)
    (hU : ∀ y ∈ U, eval (Function.update c k y) δ ≠ 0 → y ≠ 0 ∧ 1 ≤ Real.exp (-(2 * Real.pi)) * ε * ‖y‖ ∧
      ε * ‖y‖ * ‖eval (Function.update c k y) δ‖ ≤ A * (1 + ‖y‖) ^ R) :
    LineCov u hW hA P δ k c R U := by
  obtain ⟨B, hB, j, Z, hZ, hc⟩ := hloc
  refine ⟨B, hB, j, Z, A, hZ, fun σ hl hy hne => ?_⟩
  have hx := crd_eq_update P k c hl
  set y := pointCoordinates₂ P σ k with hy'
  have hg : eval (pointCoordinates₂ P σ) δ = eval (Function.update c k y) δ := by rw [hx]
  rw [hg] at hne ⊢
  obtain ⟨hy0, hyn, hyb⟩ := hU y hy hne
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hpos : 0 < ε * ‖y‖ := mul_pos hε (norm_pos_iff.2 hy0)
  set w : ℂ := ((ε : ℂ) * y)⁻¹ with hwd
  have hw0 : w ≠ 0 := inv_ne_zero (mul_ne_zero hε' hy0)
  have hwn : ‖w‖ = 1 / (ε * ‖y‖) := by
    rw [hwd, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, one_div]
  have hw1 : ‖w‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [hwn, div_le_iff₀ hpos]; linarith
  obtain ⟨v, hv, h1, h2, h3⟩ := log_param w hw0 hw1
  have hyv : y * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 := by
    rw [hv, hwd]; field_simp
  obtain ⟨β, hβ⟩ := hc σ hl v (by linarith) hyv
  refine ⟨β, v, h1, h2, ?_, hβ⟩
  calc v.im * ‖eval (Function.update c k y) δ‖ ≤ 1 / ‖w‖ * ‖eval (Function.update c k y) δ‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = ε * ‖y‖ * ‖eval (Function.update c k y) δ‖ := by rw [hwn, one_div_one_div]
    _ ≤ _ := hyb

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
namespace UniformisedCompactification
namespace PolynomialGrowthBound

def NonZeroDivisorRestrictsNonzero : Prop := ∀ (Y : SmallScheme₂) (f : Y ⟶ Sp ℂ) (d : ℕ) [SmoothOfRelativeDimension d f] (V W : Y.Opens) (e : W ≤ V)
  (c : Γ(Y, V)), c ∈ nonZeroDivisors Γ(Y, V) → IsAffineOpen W → IsDomain Γ(Y, W) →
  Y.presheaf.map (homOfLE e).op c ≠ 0

def GrowLoc : Prop := BranchLiftsWithMonodromy → ForAllUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (W : Y.Opens) (hW : IsAffineOpen W)
    [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ δ : MvPolynomial (Fin n) ℂ, δ ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ),
      (∀ (s₀ : ℂ) (ε : ℝ), 0 < ε → (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval (Function.update c k (s₀ + s)) δ ≠ 0) →
        ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F),
          (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
          ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
            pointCoordinates₂ P σ k = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1) ∧
      (∀ ε : ℝ, 0 < ε → (∀ z : ℂ, 1 / ε < ‖z‖ → eval (Function.update c k z) δ ≠ 0) →
        ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F),
          (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
          ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
            pointCoordinates₂ P σ k * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1)

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PolynomialGrowthBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
  (u : Unif F f ω a) {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)]
  (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W) {n : ℕ} (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W))
  (δ : MvPolynomial (Fin n) ℂ) (k : Fin n) (c : Fin n → ℂ)

theorem norm_real_nn {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

theorem coordinate_line_property
    (hfin : ∀ (s₀ : ℂ) (ε : ℝ), 0 < ε → (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval (Function.update c k (s₀ + s)) δ ≠ 0) →
      ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F),
        (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
        ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
          pointCoordinates₂ P σ k = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1)
    (hinf : ∀ ε : ℝ, 0 < ε → (∀ z : ℂ, 1 / ε < ‖z‖ → eval (Function.update c k z) δ ≠ 0) →
      ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F),
        (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
        ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
          pointCoordinates₂ P σ k * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1) :
    LineCov u hW hA P δ k c (δ.totalDegree + 1) Set.univ := by
  classical
  set R := δ.totalDegree + 1 with hR
  set q := aeval (fun l => if l = k then Polynomial.X else Polynomial.C (c l)) δ with hqd
  have hq : ∀ z, eval (Function.update c k z) δ = q.eval z := line_eval δ c k
  by_cases hq0 : q = 0
  · exact lineCov_of_eval_eq_zero₂ u hW hA P δ k c R fun y _ => by rw [hq, hq0, Polynomial.eval_zero]
  set L := (∑ d ∈ δ.support, ‖coeff d δ‖) * (1 + ‖c‖) ^ δ.totalDegree with hLd
  have hL0 : 0 ≤ L := by positivity
  have hLb : ∀ z : ℂ, ‖eval (Function.update c k z) δ‖ ≤ L * (1 + ‖z‖) ^ R := fun z =>
    (line_le δ c k z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)) hL0)
  set κ := Real.exp (-(2 * Real.pi)) with hκd
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ1 : κ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.pi_pos])
  set S := q.roots.toFinset with hSd
  set R1 := ∑ r ∈ S, ‖r‖ + 1 with hR1d
  have hS0 : 0 ≤ ∑ r ∈ S, ‖r‖ := Finset.sum_nonneg fun r _ => norm_nonneg r
  have hR1 : 0 < R1 := by linarith
  have hroot : ∀ z, q.eval z = 0 → ‖z‖ ≤ R1 - 1 := fun z hz => by
    have hz' : z ∈ S := Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 hz)
    have := Finset.single_le_sum (f := fun r => ‖r‖) (fun r _ => norm_nonneg r) hz'
    linarith
  have hinfP : LineCov u hW hA P δ k c R {y | R1 / κ < ‖y‖} := by
    refine inf_piece u hW hA P δ k c R (1 / R1) (by positivity) (hinf (1 / R1) (by positivity) ?_) _
      (1 / R1 * L) ?_
    · intro z hz h0
      rw [one_div_one_div] at hz
      rw [hq] at h0
      have := hroot z h0
      linarith
    · intro y hy hne
      have hy' : R1 / κ < ‖y‖ := hy
      have hRk : 0 < R1 / κ := by positivity
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hy'
        linarith
      refine ⟨hy0, ?_, ?_⟩
      · rw [div_lt_iff₀ hκ0] at hy'
        have e : κ * (1 / R1) * ‖y‖ = κ * ‖y‖ / R1 := by ring
        rw [e, le_div_iff₀ hR1]
        linarith
      · have h1 : ‖y‖ ≤ 1 + ‖y‖ := by linarith
        calc 1 / R1 * ‖y‖ * ‖eval (Function.update c k y) δ‖
            ≤ 1 / R1 * (1 + ‖y‖) * (L * (1 + ‖y‖) ^ δ.totalDegree) := by
              gcongr
              exact line_le δ c k y
          _ = 1 / R1 * L * (1 + ‖y‖) ^ R := by rw [hR, pow_succ]; ring
  have hK : LineCov u hW hA P δ k c R (Metric.closedBall 0 (R1 / κ)) := by
    refine lineCov_of_isCompact₂ u hW hA P δ k c R (isCompact_closedBall 0 _) fun p _ => ?_
    by_cases hp : q.eval p = 0
    ·
      have hT : IsClosed ((S.erase p : Finset ℂ) : Set ℂ) := (S.erase p).finite_toSet.isClosed
      obtain ⟨ε0, hε0, hsub⟩ := Metric.isOpen_iff.1 hT.isOpen_compl p (by simp)
      have hball : ∀ z, ‖z - p‖ < ε0 → z ≠ p → q.eval z ≠ 0 := by
        intro z hz hzp h0
        have hm : z ∈ ((S.erase p : Finset ℂ) : Set ℂ) := by
          rw [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, hSd, Multiset.mem_toFinset,
            Polynomial.mem_roots hq0]
          exact ⟨h0, hzp⟩
        exact hsub (by rwa [Metric.mem_ball, dist_eq_norm]) hm
      set ε := min ε0 1 with hεd
      have hε : 0 < ε := lt_min hε0 one_pos
      have hε1 : ε ≤ 1 := min_le_right _ _
      have hκε : κ * ε ≤ 1 := mul_le_one₀ hκ1 hε.le hε1
      have hdiv := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hp
      obtain ⟨Bq, hBq⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn
        (q /ₘ (Polynomial.X - Polynomial.C p)).continuous.continuousOn
      refine ⟨Metric.ball p (κ * ε), Metric.ball_mem_nhds _ (by positivity),
        disc_piece u hW hA P δ k c R p ε hε (hfin p ε hε ?_) _ (ε * max Bq 0) ?_⟩
      · intro s hs0 hs
        rw [hq]
        refine hball (p + s) ?_ (by simpa using hs0)
        rw [add_sub_cancel_left]
        exact lt_of_lt_of_le hs (min_le_left _ _)
      · intro y hy hne
        have hyp : y ≠ p := by
          rintro rfl
          exact hne (by rw [hq]; exact hp)
        have hd : ‖y - p‖ < κ * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hy
        refine ⟨hyp, hd.le, ?_⟩
        have hfac : eval (Function.update c k y) δ = (y - p) * (q /ₘ (Polynomial.X - Polynomial.C p)).eval y := by
          rw [hq]
          conv_lhs => rw [← hdiv]
          simp [Polynomial.eval_mul]
        have hn : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hyp)
        have hyb : ‖(q /ₘ (Polynomial.X - Polynomial.C p)).eval y‖ ≤ Bq :=
          hBq y (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
        rw [hfac, norm_mul, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
        calc ε * ‖(q /ₘ (Polynomial.X - Polynomial.C p)).eval y‖ ≤ ε * max Bq 0 :=
              mul_le_mul_of_nonneg_left (hyb.trans (le_max_left _ _)) hε.le
          _ ≤ ε * max Bq 0 * (1 + ‖y‖) ^ R :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [norm_nonneg y]))
    ·
      have hO : IsOpen {z : ℂ | q.eval z ≠ 0} := isOpen_ne_fun q.continuous continuous_const
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hO p hp
      set ε := ρ / 2 with hεd
      have hε : 0 < ε := by positivity
      set r : ℝ := κ * ε / 2 with hrd
      have hr : 0 < r := by positivity
      set s₀ : ℂ := p - (r : ℂ) with hs₀
      have hnr : ‖(r : ℂ)‖ = r := norm_real_nn hr.le
      refine ⟨Metric.ball p (κ * ε / 4), Metric.ball_mem_nhds _ (by positivity),
        disc_piece u hW hA P δ k c R s₀ ε hε (hfin s₀ ε hε ?_) _ (4 / κ * L) ?_⟩
      · intro s _ hs
        rw [hq]
        apply hsub
        rw [Metric.mem_ball, dist_eq_norm]
        have e : s₀ + s - p = s - (r : ℂ) := by rw [hs₀]; ring
        rw [e]
        have := norm_sub_le s (r : ℂ)
        have hrε : r ≤ ε / 2 := by rw [hrd]; nlinarith
        linarith
      · intro y hy _
        have hd : ‖y - p‖ < κ * ε / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hy
        have e : y - s₀ = (y - p) + (r : ℂ) := by rw [hs₀]; ring
        have hlo : κ * ε / 4 ≤ ‖y - s₀‖ := by
          have := norm_sub_le (y - s₀) (y - p)
          have e2 : y - s₀ - (y - p) = (r : ℂ) := by rw [e]; ring
          rw [e2, hnr] at this
          rw [hrd] at this
          linarith
        have hhi : ‖y - s₀‖ ≤ κ * ε := by
          rw [e]
          have := norm_add_le (y - p) (r : ℂ)
          rw [hnr, hrd] at this
          linarith
        have hpos : 0 < ‖y - s₀‖ := lt_of_lt_of_le (by positivity) hlo
        refine ⟨fun h => by rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos, hhi, ?_⟩
        have hq1 : ε / ‖y - s₀‖ ≤ 4 / κ := by
          rw [div_le_iff₀ hpos]
          have : 4 / κ * (κ * ε / 4) = ε := by field_simp
          nlinarith
        calc ε / ‖y - s₀‖ * ‖eval (Function.update c k y) δ‖ ≤ 4 / κ * (L * (1 + ‖y‖) ^ R) :=
              mul_le_mul hq1 (hLb y) (norm_nonneg _) (by positivity)
          _ = 4 / κ * L * (1 + ‖y‖) ^ R := by ring
  refine lineCov_mono₂ u hW hA P δ k c R (fun y _ => ?_) (lineCov_union₂ u hW hA P δ k c R hK hinfP)
  by_cases hy : ‖y‖ ≤ R1 / κ
  · left
    rwa [Metric.mem_closedBall, dist_zero_right]
  · right
    exact lt_of_not_ge hy

theorem growCov_of (hL : GrowLoc) : GrowCov := by
  intro hbr F _ _ _ X Y _ f _ ω a _ u W hW _ hA hdom n P hinj hfin
  obtain ⟨δ, hδ, hloc⟩ := hL hbr F X Y f ω a u W hW hA hdom n P hinj hfin
  refine ⟨δ, δ.totalDegree + 1, hδ, fun k c => ?_⟩
  obtain ⟨B, hB, j, Z, A, hZ, hc⟩ := coordinate_line_property u hW hA P δ k c (hloc k c).1 (hloc k c).2
  exact ⟨B, hB, j, Z, A, hZ, fun σ hl hne => hc σ hl (Set.mem_univ _) hne⟩

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PolynomialGrowthBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem peterssonFactor_pos_of_isNeg₃ {Z : Frame₃ F} (hZ : IsNeg Z) : 0 < petF Z :=
  Finset.prod_pos fun w _ => (Complex.pos_iff.mp (hZ w).det_pos).1

theorem one_add_norm_le {n : ℕ} (y c : Fin n → ℂ) (k : Fin n) (h : ∀ l, l ≠ k → y l = c l) :
    1 + ‖y‖ ≤ (1 + ‖c‖) * (1 + ‖y k‖) := by
  have : ‖y‖ ≤ ‖c‖ + ‖y k‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    by_cases hl : l = k
    · subst hl; linarith [norm_nonneg c]
    · rw [h l hl]; linarith [norm_le_pi_norm c l, norm_nonneg (y k)]
  nlinarith [norm_nonneg c, norm_nonneg (y k)]

theorem chain {e ph pt p q im t X C0 Cd A c0 : ℝ} {K K' m c R : ℕ} (he : 0 ≤ e) (hph : 0 ≤ ph) (hpt : 0 ≤ pt)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (him : 0 ≤ im) (ht : 1 ≤ t) (hc0 : 0 ≤ c0) (hCd : 0 ≤ Cd)
    (h1 : ph * p ^ K ≤ C0 * X ^ K' * pt) (hX0 : 0 ≤ X) (hX : X ≤ (1 + c0) * t) (h2 : e * pt ^ m ≤ Cd * im ^ c)
    (h3 : im * q ≤ A * t ^ R) :
    e * ph ^ m * (p ^ (K * m) * q ^ c) ≤ max C0 0 ^ m * (1 + c0) ^ (K' * m) * (Cd * max A 0 ^ c) *
      t ^ (K' * m + R * c) := by
  have h1' : ph * p ^ K ≤ max C0 0 * ((1 + c0) * t) ^ K' * pt := by
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hX0 hX K')
      (by positivity) (le_max_right _ _)) hpt)
  have hA : im * q ≤ max A 0 * t ^ R := h3.trans (by gcongr; exact le_max_left _ _)
  calc e * ph ^ m * (p ^ (K * m) * q ^ c) = e * (ph * p ^ K) ^ m * q ^ c := by ring
    _ ≤ e * (max C0 0 * ((1 + c0) * t) ^ K' * pt) ^ m * q ^ c := by gcongr
    _ = max C0 0 ^ m * ((1 + c0) * t) ^ (K' * m) * (e * pt ^ m) * q ^ c := by ring
    _ ≤ max C0 0 ^ m * ((1 + c0) * t) ^ (K' * m) * (Cd * im ^ c) * q ^ c := by gcongr
    _ = max C0 0 ^ m * ((1 + c0) * t) ^ (K' * m) * Cd * (im * q) ^ c := by ring
    _ ≤ max C0 0 ^ m * ((1 + c0) * t) ^ (K' * m) * Cd * (max A 0 * t ^ R) ^ c := by gcongr
    _ = _ := by rw [mul_pow (1 + c0) t, mul_pow (max A 0), ← pow_mul, pow_add]; ring

theorem growthWithIndependentExponents_of_hodgeBound (hHb : HodgeBoundNoetherCoords) (hCov : GrowCov) : GrowthWithIndependentExponents₂ := by
  intro hE hT hbr _ F _ _ _ X Y _ f _ ω a _ u hS j L m i hL hk W hW hWi _ hA hdom _ n P hinj hfin
  obtain ⟨a₀, K, K', C0, ha₀, hhb⟩ := hHb F X Y f ω a u i W hW hWi hA hdom n P hinj hfin
  obtain ⟨δ, R, hδ, hcov⟩ := hCov hbr F X Y f ω a u W hW hA hdom n P hinj hfin
  have hEj := hE F hS (u.Γ j) (u.Λ j) u.n L (2 * m) (u.ari j) hL hk
  obtain ⟨c, hc1, hdisc⟩ := disc_half (u.ari j).fg (hT F) hEj.2.1
  refine ⟨a₀ ^ (K * m) * δ ^ c, 1, K' * m + R * c, mul_ne_zero (pow_ne_zero _ ha₀) (pow_ne_zero _ hδ),
    fun k cc => ?_⟩
  obtain ⟨B, hB, jb, Zb, A, hZb, hcv⟩ := hcov k cc
  have : Fintype B := Fintype.ofFinite B
  choose Cb hCb0 hCb using fun β => hdisc (Zb β) (hZb β).1 (hZb β).2
  refine ⟨max C0 0 ^ m * (1 + ‖cc‖) ^ (K' * m) * ((∑ β, Cb β) * max A 0 ^ c), fun σ hline hη => ?_⟩
  have hCd : 0 ≤ ∑ β, Cb β := Finset.sum_nonneg fun β _ => hCb0 β
  have hδy : eval (pointCoordinates₂ P σ) δ ≠ 0 := by
    intro h
    apply hη
    rw [eval_mul, eval_pow, eval_pow, h, zero_pow (by omega), mul_zero]
  obtain ⟨β, v, hv1, hre, hvA, hπ⟩ := hcv σ hline hδy
  have hZ : IsNeg (Zb β v) := (hZb β).2 v (by linarith)
  have hRHS : 0 ≤ max C0 0 ^ m * (1 + ‖cc‖) ^ (K' * m) * ((∑ β, Cb β) * max A 0 ^ c) *
      (1 + ‖pointCoordinates₂ P σ k‖) ^ (K' * m + R * c) := by positivity
  by_cases hjb : jb β = j
  · subst hjb
    rw [EisensteinAlgebraicity.eisensteinChartFunction_eq₂ u hEj.1 i hZ (jpA hW hA σ) hπ, eval_mul, eval_pow, eval_pow, pow_one, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_pow]
    have h1 := hhb σ (jb β) (Zb β v) hZ hπ
    have h2 : ‖poincareEisenstein (u.Γ (jb β)) L (2 * m) (Zb β v)‖ * petF (Zb β v) ^ m ≤ (∑ β, Cb β) * v.im ^ c :=
      (hCb β v hv1 hre).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun β _ => hCb0 β) (Finset.mem_univ β)) (by positivity))
    exact chain (norm_nonneg _) (norm_nonneg _) (peterssonFactor_pos_of_isNeg₃ hZ).le (norm_nonneg _) (norm_nonneg _) (by linarith)
      (by linarith [norm_nonneg (pointCoordinates₂ P σ k)]) (norm_nonneg cc) hCd h1 (by positivity)
      (one_add_norm_le _ cc k hline) h2 hvA
  · rw [EisensteinAlgebraicity.eisensteinChartFunction_eq_zero u i hjb hZ _ hπ, norm_zero, zero_mul]
    exact hRHS

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In)
noncomputable section
namespace UniformisedCompactification
namespace NonZeroDivisorRestriction

theorem res_res {Y : Scheme} {U V O : Y.Opens} (h₁ : U ≤ V) (h₂ : V ≤ O) (s : Γ(Y, O)) :
    Y.presheaf.map (homOfLE h₁).op (Y.presheaf.map (homOfLE h₂).op s) =
      Y.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem res_zero {Y : Scheme} {N U : Y.Opens} (hN : IsAffineOpen N) [IsDomain Γ(Y, N)] (e : U ≤ N)
    {x : Y} (hx : x ∈ U) (s : Γ(Y, N)) (hs : Y.presheaf.map (homOfLE e).op s = 0) : s = 0 := by
  obtain ⟨g, hg1, hg2⟩ := hN.exists_basicOpen_le (V := U) ⟨x, hx⟩ (e hx)
  have := hN.isLocalization_basicOpen g
  have h0 : algebraMap Γ(Y, N) Γ(Y, Y.basicOpen g) s = 0 := by
    have h3 := congrArg (Y.presheaf.map (homOfLE hg1).op) hs
    rw [res_res, map_zero] at h3
    exact h3
  obtain ⟨⟨m, hm⟩, hms⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ s).1 h0
  obtain ⟨n, rfl⟩ := hm
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg2
  exact (mul_eq_zero.1 hms).resolve_left (pow_ne_zero _ hg0)

theorem dis {Y : Scheme} {V N U : Y.Opens} (hN : IsAffineOpen N) [IsDomain Γ(Y, N)] (hNV : N ≤ V)
    (c : Γ(Y, V)) (hc : Y.presheaf.map (homOfLE hNV).op c ≠ 0) (hUN : U ≤ N)
    (hU : Y.presheaf.map (homOfLE (hUN.trans hNV)).op c = 0) {x : Y} (hx : x ∈ U) : False :=
  hc (res_zero hN hUN hx _ (by rw [res_res]; exact hU))

end NonZeroDivisorRestriction
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In)
noncomputable section
namespace UniformisedCompactification
namespace NonZeroDivisorRestriction

theorem cover_pt {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} (hs : Smooth f) {V : Y.Opens} (y : ComplexPointsOver f) (hy : In y V) :
    ∃ N : Y.Opens, N ≤ V ∧ IsAffineOpen N ∧ IsDomain Γ(Y, N) ∧ In y N := by
  obtain ⟨W₀, hW₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := y.1 (IsLocalRing.closedPoint ℂ)) (by simp)
  obtain ⟨b, h1, h2, h3, -⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_normal hs hW₀ ((UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff y W₀).2 hx) hy
  exact ⟨_, h2, hW₀.basicOpen b, h3, h1⟩

theorem nonZeroDivisorRestrictsNonzero_holds : PolynomialGrowthBound.NonZeroDivisorRestrictsNonzero := by
  intro Y f d _ V W e c hc _ hWd hcW
  have hs : Smooth f := SmoothOfRelativeDimension.smooth d f
  let F := Y.sheaf
  let ι₀ := {N : Y.Opens // N ≤ V ∧ IsAffineOpen N ∧ IsDomain Γ(Y, N)}
  let rs : ι₀ → Prop := fun i => Y.presheaf.map (homOfLE i.2.1).op c = 0
  let T : Y.Opens := ⨆ i : {i : ι₀ // rs i}, i.1.1
  let S : Y.Opens := ⨆ i : {i : ι₀ // ¬ rs i}, i.1.1
  have hTV : T ≤ V := iSup_le fun i => i.1.2.1
  have hSV : S ≤ V := iSup_le fun i => i.1.2.1
  have key : ∀ (U : Y.Opens) (hU : U ≤ V), Y.presheaf.map (homOfLE hU).op c = 0 → ∀ x, x ∈ U → x ∉ S := by
    intro U hU h0 x hxU hxS
    obtain ⟨j, hxj⟩ := TopologicalSpace.Opens.mem_iSup.1 hxS
    have := j.1.2.2.2
    refine dis j.1.2.2.1 j.1.2.1 c j.2 (U := U ⊓ j.1.1) inf_le_right ?_ (x := x) ⟨hxU, hxj⟩
    have h3 := congrArg (Y.presheaf.map (homOfLE (inf_le_left : U ⊓ j.1.1 ≤ U)).op) h0
    rw [res_res, map_zero] at h3
    exact h3
  have hTS : T ⊓ S = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx.1
    refine (key i.1.1 i.1.2.1 i.2 x hxi hx.2).elim
  have hcov : V ≤ T ⊔ S := by
    have : LocallyOfFiniteType f := inferInstance
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.opens_le_of_complexPoints (f := f) fun y hy => ?_
    obtain ⟨N, h1, h2, h3, h4⟩ := cover_pt hs y hy
    by_cases h : rs ⟨N, h1, h2, h3⟩
    · exact (h4.mono (le_iSup (fun i : {i : ι₀ // rs i} => i.1.1) ⟨⟨N, h1, h2, h3⟩, h⟩)).mono le_sup_left
    · exact (h4.mono (le_iSup (fun i : {i : ι₀ // ¬ rs i} => i.1.1) ⟨⟨N, h1, h2, h3⟩, h⟩)).mono le_sup_right
  have hWT : W ≤ T := by
    intro x hx
    rcases (TopologicalSpace.Opens.mem_sup).1 (hcov (e hx)) with h | h
    · exact h
    · exact (key W e hcW x hx h).elim
  have hsub : Subsingleton (F.obj.obj (op (T ⊓ S))) :=
    CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty hTS)
  let g' := (F.objSupIsoProdEqLocus T S).inv ⟨((1 : Γ(Y, T)), (0 : Γ(Y, S))), Subsingleton.elim _ _⟩
  let g : Γ(Y, V) := Y.presheaf.map (homOfLE hcov).op g'
  have hT1 : Y.presheaf.map (homOfLE hTV).op g = 1 := by
    exact (res_res hTV hcov g').trans (F.objSupIsoProdEqLocus_inv_fst T S _)
  have hS0 : Y.presheaf.map (homOfLE hSV).op g = 0 := by
    exact (res_res hSV hcov g').trans (F.objSupIsoProdEqLocus_inv_snd T S _)
  have cT0 : Y.presheaf.map (homOfLE hTV).op c = 0 := by
    refine F.eq_of_locally_eq' (fun i : {i : ι₀ // rs i} => i.1.1) T
      (fun i => homOfLE (le_iSup (fun i : {i : ι₀ // rs i} => i.1.1) i)) le_rfl _ 0 fun i => ?_
    show Y.presheaf.map _ (Y.presheaf.map _ c) = Y.presheaf.map _ 0
    rw [res_res, map_zero]
    exact i.2
  have gc : g * c = 0 := by
    refine F.eq_of_locally_eq₂ (homOfLE hTV) (homOfLE hSV) hcov _ _ ?_ ?_
    · show Y.presheaf.map _ (g * c) = Y.presheaf.map _ 0
      rw [map_mul, map_zero, hT1, cT0, mul_zero]
    · show Y.presheaf.map _ (g * c) = Y.presheaf.map _ 0
      rw [map_mul, map_zero, hS0, zero_mul]
  have g0 : g = 0 := (mem_nonZeroDivisors_iff.1 hc).2 g gc
  have hW1 : Y.presheaf.map (homOfLE e).op g = 1 := by
    have h3 := congrArg (Y.presheaf.map (homOfLE hWT).op) hT1
    rw [res_res, map_one] at h3
    exact h3
  rw [g0, map_zero] at hW1
  exact zero_ne_one hW1

end NonZeroDivisorRestriction
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PolynomialGrowthBound

theorem growth_P {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (hinj : Function.Injective P) (hfin : P.toRingHom.Finite) (b : B) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ σ : B →ₐ[ℂ] ℂ, ‖σ b‖ ≤ C * (1 + ‖pointCoordinates₂ P σ‖) ^ D := by
  letI : Algebra (MvPolynomial (Fin n) ℂ) B := P.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) B :=
    IsScalarTower.of_algebraMap_eq fun x => (P.commutes x).symm
  haveI : FaithfulSMul (MvPolynomial (Fin n) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : Module.Finite (MvPolynomial (Fin n) ℂ) B := hfin
  obtain ⟨C, D, hC, h⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.growth (m := n) (B := B) b
  exact ⟨C, D, hC, fun σ => h σ⟩

theorem sig_P {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B)
    (σ : B →ₐ[ℂ] ℂ) (e : MvPolynomial (Fin n) ℂ) : σ (P e) = eval (pointCoordinates₂ P σ) e := by
  have h : σ.comp P = aeval (pointCoordinates₂ P σ) := by ext i; simp [pointCoordinates₂]
  have := DFunLike.congr_fun h e
  rw [AlgHom.comp_apply] at this
  rw [this]
  exact congrArg (fun g : MvPolynomial (Fin n) ℂ →+* ℂ => g e) (coe_aeval_eq_eval (pointCoordinates₂ P σ))

theorem evalAt_congr {Y : SmallScheme₂} {x x' : Sp ℂ ⟶ Y} (e : x = x') (U : Y.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (h' : ⊤ ≤ x' ⁻¹ᵁ U) (φ : Γ(Y, U)) : evalAt x U h φ = evalAt x' U h' φ := by
  subst e; rfl

theorem growHb : HodgeBoundNoetherCoords := by
  intro F _ _ _ X Y _ f _ ω a _ u i W hW hWi _ hA hdom n P hinj hfin
  obtain ⟨c₀, S, N, C, hc₀, hb⟩ := u.hb i
  set res : Γ(Y, a ⁻¹ᵁ ω.U i) → Γ(Y, W) := fun x => Y.presheaf.map (homOfLE hWi).op x with hres
  have hc : res c₀ ≠ 0 := NonZeroDivisorRestriction.nonZeroDivisorRestrictsNonzero_holds Y f (domainDim F) (PullbackCoverOpen ω a i) W hWi c₀ hc₀ hW hdom
  letI : Algebra (MvPolynomial (Fin n) ℂ) Γ(Y, W) := P.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin n) ℂ) Γ(Y, W) := hfin
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) ℂ) Γ(Y, W) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨e, h, he, hh⟩ := UnitarySimilitudeShimura.ExtensionOfPoints.exists_mul_eq (A := MvPolynomial (Fin n) ℂ) hc
  have hh' : h * res c₀ = P e := hh
  obtain ⟨Ch, Dh, hCh, hgh⟩ := growth_P P hinj hfin h
  choose Cs Ds hCs hgs using fun x : Γ(Y, a ⁻¹ᵁ ω.U i) => growth_P P hinj hfin (res x)
  set Dt := ∑ s ∈ S, Ds s with hDt
  set Ct := 1 + ∑ s ∈ S, Cs s with hCt
  refine ⟨e, N, N * (Dt + Dh), max C 0 * Ct ^ N * Ch ^ N, he, fun σ j Z hZ hπ => ?_⟩
  set t := 1 + ‖pointCoordinates₂ P σ‖ with htd
  have ht : 1 ≤ t := by linarith [norm_nonneg (pointCoordinates₂ P σ)]
  have hin : In (jpA hW hA σ) (PullbackCoverOpen ω a i) := (UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hW hA σ).mono hWi
  have h' : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i) := by rw [hπ]; exact hin
  have hev : ∀ x : Γ(Y, a ⁻¹ᵁ ω.U i), evalAt (u.π j Z) _ h' x = σ (res x) := by
    intro x
    rw [evalAt_congr hπ _ h' hin x, ← UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of x hin, hres, ← UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res hWi x (UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hW hA σ),
      UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom hW hA σ]
  have hb1 := hb j Z h' hZ
  rw [hev c₀, Finset.sum_congr rfl fun s _ => by rw [hev s]] at hb1
  have hsum : 1 + ∑ s ∈ S, ‖σ (res s)‖ ≤ Ct * t ^ Dt := by
    have hs : ∀ s ∈ S, ‖σ (res s)‖ ≤ Cs s * t ^ Dt := fun s hs =>
      (hgs s σ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht
        (Finset.single_le_sum (f := Ds) (fun _ _ => Nat.zero_le _) hs)) (hCs s))
    calc 1 + ∑ s ∈ S, ‖σ (res s)‖ ≤ t ^ Dt + ∑ s ∈ S, Cs s * t ^ Dt :=
          add_le_add (one_le_pow₀ ht) (Finset.sum_le_sum hs)
      _ = Ct * t ^ Dt := by rw [← Finset.sum_mul, hCt]; ring
  have hpet := (peterssonFactor_pos_of_isNeg₃ hZ).le
  have he' : eval (pointCoordinates₂ P σ) e = σ h * σ (res c₀) := by rw [← sig_P, ← hh', map_mul]
  rw [he', norm_mul, mul_pow]
  have hh1 : ‖σ h‖ ^ N ≤ (Ch * t ^ Dh) ^ N := pow_le_pow_left₀ (norm_nonneg _) (hgh σ) N
  have hX0 : 0 ≤ 1 + ∑ s ∈ S, ‖σ (res s)‖ := by positivity
  have hL0 : 0 ≤ ‖u.φ i j Z‖ * ‖σ (res c₀)‖ ^ N := by positivity
  calc ‖u.φ i j Z‖ * (‖σ h‖ ^ N * ‖σ (res c₀)‖ ^ N) = (‖u.φ i j Z‖ * ‖σ (res c₀)‖ ^ N) * ‖σ h‖ ^ N := by ring
    _ ≤ (C * (1 + ∑ s ∈ S, ‖σ (res s)‖) ^ N * petF Z) * (Ch * t ^ Dh) ^ N :=
        mul_le_mul hb1 hh1 (by positivity) (hL0.trans hb1)
    _ ≤ (max C 0 * (Ct * t ^ Dt) ^ N * petF Z) * (Ch * t ^ Dh) ^ N := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
          (pow_le_pow_left₀ hX0 hsum N) (by positivity) (le_max_right _ _)) hpet) (by positivity)
    _ = max C 0 * Ct ^ N * Ch ^ N * t ^ (N * (Dt + Dh)) * petF Z := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add, mul_comm Dt N, mul_comm Dh N]; ring

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
noncomputable section
namespace UniformisedCompactification
namespace PolynomialGrowthBound

theorem growthWithIndependentExponents_of_local (hL : GrowLoc) : GrowthWithIndependentExponents₂ := growthWithIndependentExponents_of_hodgeBound growHb (growCov_of hL)

end PolynomialGrowthBound
end UniformisedCompactification
end
end
section
open MvPolynomial
noncomputable section
namespace ModularityOverCMFields.DivisibilityPointEvaluation

theorem exists_div {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] (h G : B) (h0 : h ≠ 0)
    (d : ℕ) (a : ℕ → B) (hq : G ^ d + ∑ i ∈ Finset.range d, a i * h ^ (d - i) * G ^ i = 0) :
    ∃ e, h * e = G := by
  let L := FractionRing B
  let θ : L := algebraMap B L G / algebraMap B L h
  have hL : algebraMap B L h ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero h0)
  have hθ : algebraMap B L h * θ = algebraMap B L G := mul_div_cancel₀ _ hL
  let p : Polynomial B := Polynomial.X ^ d +
    ∑ i ∈ Finset.range d, Polynomial.C (a i) * Polynomial.X ^ i
  have hp : p.Monic := by
    refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i hi => ?_
    exact (Polynomial.degree_C_mul_X_pow_le i (a i)).trans_lt
      (by simpa only [Nat.cast_withBot] using WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  have hev : Polynomial.eval₂ (algebraMap B L) θ p = 0 := by
    have h1 : algebraMap B L h ^ d * Polynomial.eval₂ (algebraMap B L) θ p = 0 := by
      have h2 := congrArg (algebraMap B L) hq
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, ← hθ] at h2
      rw [← h2]
      simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, mul_add,
        mul_pow]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h3 : algebraMap B L h ^ d = algebraMap B L h ^ (d - i) * algebraMap B L h ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hi).le]
      rw [h3]
      ring
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hL)
  obtain ⟨e, he⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral B θ from ⟨p, hp, hev⟩)
  refine ⟨e, IsFractionRing.injective B L ?_⟩
  rw [map_mul, he, hθ]

theorem exists_mult {n : ℕ} {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (hfin : P.toRingHom.Finite) {c : B} (c0 : c ≠ 0) :
    ∃ f, f ≠ 0 ∧ c ∣ P f := by
  let _ : Algebra (MvPolynomial (Fin n) ℂ) B := P.toRingHom.toAlgebra
  have hc : IsIntegral (MvPolynomial (Fin n) ℂ) c := hfin.to_isIntegral c
  have h1 := Ideal.comap_ne_bot_of_integral_mem (I := Ideal.span {c}) c0
    (Ideal.mem_span_singleton_self c) hc
  obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  exact ⟨f, f0, Ideal.mem_span_singleton.1 hf⟩

theorem pt_ev {n : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B)
    (σ : B →ₐ[ℂ] ℂ) (r : MvPolynomial (Fin n) ℂ) : σ (P r) = eval (fun i => σ (P (X i))) r := by
  have h1 : σ.comp P = aeval (fun i => σ (P (X i))) := by
    ext i; simp
  have h2 := DFunLike.congr_fun h1 r
  simpa [MvPolynomial.coe_aeval_eq_eval] using h2

theorem pts {B : Type} [CommRing B] [Algebra ℂ B] {g : (B →ₐ[ℂ] ℂ) → ℂ} {b c c' h e : B}
    (hh : h = c * c') (hg : ∀ σ : B →ₐ[ℂ] ℂ, σ c ≠ 0 → g σ * σ c = σ b) (he : h * e = b * c')
    (σ : B →ₐ[ℂ] ℂ) (hs : σ h ≠ 0) : g σ = σ e := by
  subst hh
  have h1 := congrArg σ he
  simp only [map_mul] at h1 hs
  have h2 := hg σ (left_ne_zero_of_mul hs)
  apply mul_left_cancel₀ hs
  rw [h1, ← h2]
  ring

end ModularityOverCMFields.DivisibilityPointEvaluation

open ModularityOverCMFields.DivisibilityPointEvaluation in
theorem UniformisedCompactification.EisensteinAlgebraicity.ext : UniformisedCompactification.EisensteinAlgebraicity.Ext := by
  intro n B _ _ _ _ P g b c hinj hfin c0 hg hbd
  obtain ⟨f, f0, hcf⟩ := exists_mult P hfin c0
  cases n with
  | zero =>
    obtain ⟨c', hc'⟩ := hcf
    have hfC := CompatibilityTheory.MvPolynomial.eq_C_of_isEmpty f
    set a := MvPolynomial.coeff 0 f with ha
    have a0 : a ≠ 0 := by
      intro h
      exact f0 (by rw [hfC, h, map_zero])
    refine ⟨b * c' * P (C a⁻¹), f, f0, fun σ hσ => ?_⟩
    refine pts hc' hg ?_ σ ?_
    · have hu : P f * P (C a⁻¹) = 1 := by
        rw [← map_mul, hfC, ← C_mul, mul_inv_cancel₀ a0, C_1, map_one]
      calc P f * (b * c' * P (C a⁻¹)) = b * c' * (P f * P (C a⁻¹)) := by ring
        _ = b * c' := by rw [hu, mul_one]
    · rw [pt_ev]; exact hσ
  | succ e =>
    obtain ⟨S, η, hm, hd⟩ := UniformisedCompactification.GenericEtaleMonic.exists_monic f f0
    let P' : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] B := P.comp S.toAlgHom
    have hP' : ∀ r, P' r = P (S r) := fun _ => rfl
    obtain ⟨c', hc'⟩ : c ∣ P' η := hcf.trans (by rw [hP']; exact map_dvd P hd)
    have η0 : η ≠ 0 := by
      rintro rfl
      exact hm.ne_zero (map_zero _)
    have hq0 : S η ≠ 0 := fun h => η0 (S.injective (by rw [h, map_zero]))
    have hinj' : Function.Injective P' := hinj.comp S.injective
    have h0 : P' η ≠ 0 := fun h => hq0 (hinj (by rw [← hP', h, map_zero]))
    have hfin' : P'.toRingHom.Finite :=
      RingHom.Finite.comp hfin (RingHom.Finite.of_surjective S.toAlgHom.toRingHom S.surjective)
    obtain ⟨d, a, ha⟩ := UniformisedCompactification.algebraicity_integral e 1 B P' η 1 (b * c') hinj' hfin' hm one_ne_zero (by
      intro cc R _
      obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin (e + 1) → ℂ) (max R ‖cc‖)).exists_bound_of_continuousOn
        (f := fun z (j : Fin (e + 1)) => eval z (S.symm (X j)))
        (continuous_pi fun j => MvPolynomial.continuous_eval _).continuousOn
      obtain ⟨C, hC⟩ := hbd K
      refine ⟨C, fun χ h1 h2 h3 => ?_⟩
      have hz : (fun i => χ (P' (X i))) ∈ Metric.closedBall (0 : Fin (e + 1) → ℂ) (max R ‖cc‖) := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))]
        intro i
        refine Fin.cases (h2.trans (le_max_left _ _)) (fun i => ?_) i
        rw [h1 i]
        exact (norm_le_pi_norm cc i).trans (le_max_right _ _)
      have hcrd : ‖UniformisedCompactification.pointCoordinates₂ P χ‖ ≤ K := by
        have h4 := hK _ hz
        have h5 : (fun j => eval (fun i => χ (P' (X i))) (S.symm (X j))) = UniformisedCompactification.pointCoordinates₂ P χ := by
          funext j
          rw [← pt_ev, hP', S.apply_symm_apply]
        simpa only [h5] using h4
      have h6 := hC χ hcrd
      have h3' : χ c * χ c' ≠ 0 := by rwa [hc', map_mul] at h3
      have h7 := hg χ (left_ne_zero_of_mul h3')
      have h8 : χ (b * c') = g χ * χ (P' η) := by
        rw [hc', map_mul, map_mul, ← h7]; ring
      rw [h8, norm_mul, pow_one]
      exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
    obtain ⟨x, hx⟩ := exists_div (P' η) (b * c') h0 d (fun i => P' (a i))
      (by simpa only [map_mul, map_pow, one_mul] using ha)
    refine ⟨x, S η, hq0, fun σ hσ => pts hc' hg hx σ ?_⟩
    rw [hP', pt_ev]
    exact hσ

end
end
