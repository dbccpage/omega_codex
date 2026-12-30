import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedMapUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.BasisImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.MaximalIdealOpen
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.UnimodularKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Relator

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def groupElementUnit {h : ℕ} (a : Fin h → ℤ_[p]) : (padicIntMvPowerSeries p h)ˣ :=
  ⟨th p a, th p (-a), by rw [← binomialMonomial_add (p := p), add_neg_cancel, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1],
    by rw [← binomialMonomial_add (p := p), neg_add_cancel, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1]⟩

def groupElementUnitHom {X : Ctx p} (M : Mod X) (hab : ∀ i, IsHom p M.V fun y => M.ab y i) :
    M.V →* (padicIntMvPowerSeries p M.h)ˣ where
  toFun v := groupElementUnit (M.ab (v : X.F))
  map_one' := by
    ext1
    show th p (M.ab 1) = 1
    rw [abelianCoords_one hab, (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1]
  map_mul' v w := by
    ext1
    show th p (M.ab ((v : X.F) * w)) = th p (M.ab v) * th p (M.ab w)
    rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add (p := p)]

theorem exists_foxMatrix_section (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) {X : Ctx p}
    (M : Mod X) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V) (hM : MarkSys p α β y) :
    ∃ ψ : M.V →* (padicIntMvPowerSeries p M.h)ˣ, (∀ v, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F))) ∧
      ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ Sum.elim α (Sum.elim β y)) = 1 ∧
      (∀ r, ∑ t, M.D ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) r *
        ProPSurfaceGroupDuality.rho (ψ ∘ Sum.elim α (Sum.elim β y)) t = 0) ∧
      (∀ φ' : M.V → padicIntMvPowerSeries p M.h, ProPSurfaceGroupDuality.IsCoc ψ φ' → ∀ v : M.V, φ' v = ∑ r, M.D (v : X.F) r * φ' (M.b r)) ∧
      ∃ (N : Fin M.R → ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h) (e : ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h)
        (Φ : ProPSurfaceGroupDuality.Gen g n → Fin M.R → padicIntMvPowerSeries p M.h),
        (∀ r' r, ∑ t, N r' t * M.D ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) r = if r' = r then 1 else 0) ∧
        ∀ t t', (if t = t' then (1 : padicIntMvPowerSeries p M.h) else 0) =
          ProPSurfaceGroupDuality.rho (ψ ∘ Sum.elim α (Sum.elim β y)) t * e t' +
            ∑ r, Φ t r * M.D ((Sum.elim α (Sum.elim β y) t' : M.V) : X.F) r := by
  obtain ⟨hVo, hb, act, c, up, U, hP, hD, -⟩ := M.ex
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  set s' : ProPSurfaceGroupDuality.Gen g n → M.V := Sum.elim α (Sum.elim β y) with hs'
  set ψ := groupElementUnitHom M hab with hψ
  have hψv : ∀ v, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F)) := fun v => rfl
  haveI : CompactSpace M.V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  have hPV : ProP p M.V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p X.hyp.1.2.2.1 hVo
  have hPolynomialPresentation : ProPSurfaceGroupDuality.Pres p s' := by
    refine ⟨hM.2.2.1, fun P _ _ hPg σ hσ => ?_⟩
    obtain ⟨t, ht, hu⟩ := hM.2.2.2 P hPg (fun i => σ (ProPSurfaceGroupDuality.ga i)) (fun i => σ (ProPSurfaceGroupDuality.gb i))
      (fun c => σ (ProPSurfaceGroupDuality.gx c)) hσ
    refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (ProPSurfaceGroupDuality.ga i),
      fun i => ht'.2 (ProPSurfaceGroupDuality.gb i), fun c => ht'.2 (ProPSurfaceGroupDuality.gx c)⟩⟩
    rintro (i | i | c)
    · exact ht.2.1 i
    · exact ht.2.2.1 i
    · exact ht.2.2.2 c
  have hCoef : ProPSurfaceGroupDuality.IsCoef p (padicIntMvPowerSeries p M.h) := (hC.2 M.h).1
  have hψc : Continuous fun v : M.V => (ψ v : padicIntMvPowerSeries p M.h) := continuous_of_isLocallyConstant_mk_pow fun k => isLocallyConstant_mk_binomialMonomial hab k
  obtain ⟨hL1, hL2⟩ := hL M.V g n s' hPV hPolynomialPresentation (padicIntMvPowerSeries p M.h) hCoef ψ hψc
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s') = 1 := by rw [map_relG, hPolynomialPresentation.1, map_one]
  obtain ⟨hfox, -, hunit, -⟩ := hF (padicIntMvPowerSeries p M.h) g n (ψ ∘ s') hrel
  let cφ : (Fin M.R → padicIntMvPowerSeries p M.h) → M.V → padicIntMvPowerSeries p M.h := fun φ v => ∑ r, M.D (v : X.F) r * φ r
  have hcb : ∀ φ r, cφ φ (M.b r) = φ r := by
    intro φ r
    show ∑ r', M.D ((M.b r : M.V) : X.F) r' * φ r' = φ r
    rw [hD.2.1 r]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hcoc : ∀ φ, ProPSurfaceGroupDuality.IsCoc ψ (cφ φ) := by
    intro φ
    refine ⟨continuous_of_isLocallyConstant_mk_pow fun k => ?_, fun v w => ?_⟩
    · have hl : IsLocallyConstant fun v : M.V => fun r =>
          Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := isLocallyConstant_pi_fin fun r => hD.2.2.2.1 k r
      have := hl.comp (fun x => ∑ r, x r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (φ r))
      convert this using 1
      funext v
      simp only [cφ, Function.comp_apply, map_sum, map_mul]
    · show ∑ r, M.D ((v : X.F) * w) r * φ r = ∑ r, M.D (v : X.F) r * φ r + ψ v * ∑ r, M.D (w : X.F) r * φ r
      rw [hD.1 v v.2 w w.2, hψv]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc]
  have h1 : ∀ r, ∑ t, M.D ((s' t : M.V) : X.F) r * ProPSurfaceGroupDuality.rho (ψ ∘ s') t = 0 := by
    intro r
    have := hL1 (cφ (Pi.single r 1)) (hcoc _)
    rw [hfox] at this
    have e : ∀ v, cφ (Pi.single r 1) v = M.D (v : X.F) r := fun v => by
      simp [cφ, Pi.single_apply]
    simpa only [dotProduct, Function.comp_apply, e] using this
  have h2 : ∀ a : ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h, ∑ t, a t * ProPSurfaceGroupDuality.rho (ψ ∘ s') t = 0 →
      ∃ φ : Fin M.R → padicIntMvPowerSeries p M.h, ∀ t, a t = ∑ r, M.D ((s' t : M.V) : X.F) r * φ r := by
    intro a ha
    obtain ⟨φ', ⟨hφ', hφs⟩, -⟩ := hL2 a (by rw [hfox]; exact ha)
    refine ⟨fun r => φ' (M.b r), fun t => ?_⟩
    have key : ∀ v, cφ (fun r => φ' (M.b r)) v = φ' v := fun v =>
      crossedMap_ext_of_basis hb (a := fun v : M.V => M.ab (v : X.F)) (fun v w => abelianCoords_mul hab v.2 w.2)
        (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
        (hcoc _).2 hφ'.2 (fun k => isLocallyConstant_mk_maximalIdeal_pow (hcoc _).1 k) (fun k => isLocallyConstant_mk_maximalIdeal_pow hφ'.1 k)
        (fun r => hcb _ r) v
    rw [← congrFun hφs t]
    exact (key (s' t)).symm
  have h3 : ∀ φ : Fin M.R → padicIntMvPowerSeries p M.h, (∀ t, ∑ r, M.D ((s' t : M.V) : X.F) r * φ r = 0) → φ = 0 := by
    intro φ hφ
    have h0 : ProPSurfaceGroupDuality.IsCoc ψ (fun _ => (0 : padicIntMvPowerSeries p M.h)) := ⟨continuous_const, fun v w => by simp⟩
    obtain ⟨φ0, -, hu⟩ := hL2 0 (by rw [hfox]; simp)
    have e1 := hu (cφ φ) ⟨hcoc φ, funext fun t => hφ t⟩
    have e2 := hu (fun _ => 0) ⟨h0, rfl⟩
    funext r
    have := congrFun (e1.trans e2.symm) (M.b r)
    rw [hcb] at this
    exact this
  obtain ⟨N, e, Φ, hN, hΦ⟩ := split_exact_identities_of_unimodular_ker (fun t r => M.D ((s' t : M.V) : X.F) r) (ProPSurfaceGroupDuality.rho (ψ ∘ s'))
    (ProPSurfaceGroupDuality.gx ⟨0, hM.1⟩) (hunit _) h1 h2 h3
  refine ⟨ψ, hψv, hrel, h1, fun φ' hφ' v => ?_, N, e, Φ, hN, hΦ⟩
  exact (crossedMap_ext_of_basis hb (a := fun v : M.V => M.ab (v : X.F)) (fun v w => abelianCoords_mul hab v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
    (hcoc _).2 hφ'.2 (fun k => isLocallyConstant_mk_maximalIdeal_pow (hcoc _).1 k) (fun k => isLocallyConstant_mk_maximalIdeal_pow hφ'.1 k)
    (fun r => hcb _ r) v).symm

theorem foxMatrix_splitting_identity (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) {X : Ctx p} (M : Mod X)
    {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V) (hM : MarkSys p α β y) :
    ∃ ψ : M.V →* (padicIntMvPowerSeries p M.h)ˣ, (∀ v, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F))) ∧
      ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ Sum.elim α (Sum.elim β y)) = 1 ∧
      ∃ (N : Fin M.R → ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h) (e : ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h)
        (Φ : ProPSurfaceGroupDuality.Gen g n → Fin M.R → padicIntMvPowerSeries p M.h),
        (∀ r' r, ∑ t, N r' t * M.D ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) r = if r' = r then 1 else 0) ∧
        ∀ t t', (if t = t' then (1 : padicIntMvPowerSeries p M.h) else 0) =
          ProPSurfaceGroupDuality.rho (ψ ∘ Sum.elim α (Sum.elim β y)) t * e t' +
            ∑ r, Φ t r * M.D ((Sum.elim α (Sum.elim β y) t' : M.V) : X.F) r := by
  obtain ⟨ψ, h1, h2, -, -, h5⟩ := exists_foxMatrix_section hL hF hC M α β y hM
  exact ⟨ψ, h1, h2, h5⟩

theorem foxMatrix_mul_rho_eq_zero (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) {X : Ctx p} (M : Mod X)
    {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V) (hM : MarkSys p α β y) :
    ∃ ψ : M.V →* (padicIntMvPowerSeries p M.h)ˣ, (∀ v, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F))) ∧
      ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ Sum.elim α (Sum.elim β y)) = 1 ∧
      ∀ r, ∑ t, M.D ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) r *
        ProPSurfaceGroupDuality.rho (ψ ∘ Sum.elim α (Sum.elim β y)) t = 0 := by
  obtain ⟨ψ, h1, h2, h3, -⟩ := exists_foxMatrix_section hL hF hC M α β y hM
  exact ⟨ψ, h1, h2, h3⟩

end
end AbsoluteGrothendieck.W71.Du
