import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.Surjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.LineCuspVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.SplittingTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.SplittingTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.FibreCountPermutation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.NearEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.ClassClusters

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent powerSeriesSaturation shiftedSectionSpan eigenDefectOperator differentialLinearMap rad_normal₂)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res ConvergesOnOpenPolydisc₂)
noncomputable section
open AbsoluteGrothendieck.W72.U
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {h R n : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}

open Classical in
theorem exists_eigBasis_of_card_eqv_eq (hio : ∀ a, ‖io a‖ = ‖a‖) (hL : Lin io β) {B : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {x x' : Fin R → CC} {w' : Fin R → Fin R → PowerSeries CC} (hS : Split p β B x' w')
    (key : ∀ y ∈ Set.range x ∪ Set.range x', (Finset.univ.filter fun i => Eqv β y (x i)).card =
      (Finset.univ.filter fun i => Eqv β y (x' i)).card) : ∃ w, EigBasis p β B x w := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_fibre_card_eq (latticeCosetSetoid hL) x x' (fun j => key _ (Or.inl ⟨j, rfl⟩)) fun j => key _ (Or.inr ⟨j, rfl⟩)
  choose a ha using fun i => (show Eqv β (x i) (x' (σ i)) from hσ i)
  have h2 := split_perm_twist_exp (discFunctionProperties_holds₃ p) hio hL hS σ fun i => -a i
  have e : (fun i => x' (σ i) + β (-a i)) = x := funext fun i => by rw [ha i, lin_map_neg hL]; ring
  rw [e] at h2
  exact ⟨_, splittingProperty_holds p CC io _ R β _ _ _ hio hL h2⟩

omit [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] in
theorem holomorphicCycleBijection_one (T0 : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p])
    (w : Fin n → Fin R → PowerSeries CC) : holomorphicCycleBijection β T0 δ w β T0 δ w 1 :=
  ⟨fun u hu => by rwa [one_mulVec], fun u hu => by rwa [one_mulVec], fun u => by rw [one_mulVec, one_mulVec],
    fun f => by rw [one_mulVec]; exact Submodule.subset_span ⟨f, rfl⟩, fun u _ e => by rwa [one_mulVec] at e,
    fun v a b => ⟨v, a, b, (one_mulVec v).symm⟩, fun u _ e => by rwa [one_mulVec] at e⟩

variable (hio : ∀ a, ‖io a‖ = ‖a‖) (hL : Lin io β) (τ : PowerSeries CC → PowerSeries CC)
  (hτ : ∀ f, Hol β f → Hol β (τ f) ∧ τ (PowerSeries.derivative (R := CC) f) = PowerSeries.derivative (R := CC) (τ f) ∧
    ∀ g, Hol β g → τ (f + g) = τ f + τ g ∧ τ (f * g) = τ f * τ g)
  (hX : τ PowerSeries.X = PowerSeries.X) (hCc : ∀ c, τ (PowerSeries.C c) = PowerSeries.C c)
include hio hL hτ hCc

theorem translate_sum_mul {ι : Type} [Fintype ι] {a b : ι → PowerSeries CC} (ha : ∀ i, Hol β (a i)) (hb : ∀ i, Hol β (b i)) :
    τ (∑ i, a i * b i) = ∑ i, τ (a i) * τ (b i) := by
  rw [translation_map_sum (discFunctionProperties_holds₃ p) hio hL τ hτ hCc _ _ fun k => (hol_add_mul_derivative (discFunctionProperties_holds₃ p) hio hL (ha k) (hb k)).2.1]
  exact Finset.sum_congr rfl fun k _ => ((hτ _ (ha k)).2.2 _ (hb k)).2

theorem translate_sub_of_hol {a b : PowerSeries CC} (ha : Hol β a) (hb : Hol β b) : τ (a - b) = τ a - τ b :=
  map_sub (holSubringHom (discFunctionProperties_holds₃ p) hio hL τ hτ hCc) ⟨a, ha⟩ ⟨b, hb⟩

include hX in
open Classical in
theorem exists_split_finrank_KK_map_eq_card {T0 T : Matrix (Fin R) (Fin R) (PowerSeries CC)} (h0 : ∀ i j, Hol β (T0 i j))
    {d : Fin R → PowerSeries CC} (hd : ∀ r, Hol β (d r)) {w Ψ : Fin n → Fin R → PowerSeries CC}
    (hw : ∀ f r, Hol β (w f r)) (hΨ : ∀ f r, Hol β (Ψ f r)) {ρ : PowerSeries CC} (hρ : Hol β ρ) (ρ0 : τ ρ ≠ 0)
    (e : ∀ f f', ∑ r, Ψ f r * w f' r = if f = f' then ρ else 0) {F : Subfield CC}
    (G : Grd F β T0 d (Submodule.span (PowerSeries CC) (Set.range w)) T) {δ : Fin R → Fin h → ℤ_[p]}
    (ed : ∀ r, τ (d r) = es (β (δ r)) - 1) {y : Fin n → CC}
    (H : independentEigensectionFamily β (T0.map τ) δ y fun f r => τ (w f r)) :
    splitsAgreeingModSaturation β (T0.map τ) (T.map τ) δ y (fun f r => τ (w f r)) ∧ ∃ x u i0, Split p β T x u ∧ x i0 = 0 ∧
      ∀ t, finrank CC (KK β (T.map τ) δ t) = (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv β (x i) t).card := by
  obtain ⟨-, g2, g3, -, -, x, u, i0, hE, g6, g7, g8⟩ := G
  have t0 : τ 0 = 0 := by simpa using hCc 0
  have mv : ∀ (A : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v : Fin R → PowerSeries CC), (∀ i j, Hol β (A i j)) →
      (∀ r, Hol β (v r)) → A.map τ *ᵥ (fun r => τ (v r)) = fun r => τ ((A *ᵥ v) r) :=
    fun A v a b => funext fun r => (translate_sum_mul hio hL τ hτ hCc (a r) b).symm
  have hm : ∀ (A : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v : Fin R → PowerSeries CC), (∀ i j, Hol β (A i j)) →
      (∀ r, Hol β (v r)) → ∀ r, Hol β ((A *ᵥ v) r) := fun A v a b r => mulVec_apply_mem_of_mem (holSeriesSubring (discFunctionProperties_holds₃ p) hio hL) a b r
  have dv : ∀ v : Fin R → PowerSeries CC, (∀ r, Hol β (v r)) → dd β δ (fun r => τ (v r)) = τ (d ⬝ᵥ v) := fun v hv => by
    rw [dotProduct, translate_sum_mul hio hL τ hτ hCc hd hv, dd]
    exact Finset.sum_congr rfl fun r _ => by rw [ed, mul_comm]
  have hE2 := splittingProperty_holds p CC io _ R β _ _ _ hio hL (split_map_ringHom (discFunctionProperties_holds₃ p) hio hL τ hτ hX hCc hE.1)
  have d0 : dd β δ (fun r => τ (u i0 r)) = PowerSeries.X := by rw [dv _ (hE.1.2.2.1 i0).1, g7, hX]
  have raw : ∀ f, T.map τ *ᵥ (fun r => τ (w f r)) = T0.map τ *ᵥ fun r => τ (w f r) := fun f => by
    rw [mv _ _ hE.1.1 (hw f), mv _ _ h0 (hw f),
      g2 _ ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨f, rfl⟩⟩]
  refine ⟨⟨fam_of_mulVec_eq H raw, ⟨_, _, hE2⟩, fun v hv => ?_, raw, fun i j => (hτ _ (h0 i j)).1⟩, x, u, i0, hE.1, g6,
    fun t => (W72.Step.st_dim hE2 d0 (fun i hi => by rw [dv _ (hE.1.2.2.1 i).1, g8 i hi, t0]) t).1⟩
  obtain ⟨r0, hr0⟩ : ∃ r, τ (d r) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine PowerSeries.X_ne_zero (R := CC) ?_
    rw [← d0, dd]
    exact Finset.sum_eq_zero fun r _ => by rw [← ed, hc, mul_zero]
  let κ : Fin R → Fin R → PowerSeries CC := fun l => Pi.single l (d r0) - Pi.single r0 (d l)
  have hs : ∀ l m r : Fin R, Hol β ((Pi.single l (d m) : Fin R → PowerSeries CC) r) := fun l m r => by
    rw [Pi.single_apply]
    split_ifs
    exacts [hd m, W72.Iso.hol_zero_series]
  have hκ : ∀ l r, Hol β (κ l r) := fun l r => (holSeriesSubring (discFunctionProperties_holds₃ p) hio hL).sub_mem (hs l r0 r) (hs r0 l r)
  have eκ : ∀ l, (fun r => τ (κ l r)) = Pi.single l (τ (d r0)) - Pi.single r0 (τ (d l)) := fun l => funext fun r => by
    refine (translate_sub_of_hol hio hL τ hτ hCc (hs l r0 r) (hs r0 l r)).trans ?_
    simp only [Pi.sub_apply, Pi.single_apply, apply_ite τ, t0]
  have ev : τ (d r0) • v = ∑ l, v l • fun r => τ (κ l r) := by
    have e1 : ∑ l, v l * τ (d l) = 0 := by simpa only [ed, dd] using hv
    funext r
    simp only [eκ, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Pi.single_apply, mul_ite, mul_zero]
    split_ifs <;> simp [e1, mul_comm (τ (d r0))]
  refine ClosedSurfaceGroupGalois.CuspSections.sat_div hr0 ?_
  rw [← sub_mulVec, ← mulVec_smul, ev, mulVec_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [mulVec_smul, sub_mulVec, mv _ _ hE.1.1 (hκ l), mv _ _ h0 (hκ l)]
  refine Submodule.smul_mem _ _ ⟨τ ρ, ρ0, ?_⟩
  have a1 : ∀ r, Hol β ((T *ᵥ κ l - T0 *ᵥ κ l) r) := fun r =>
    (holSeriesSubring (discFunctionProperties_holds₃ p) hio hL).sub_mem (hm _ _ hE.1.1 (hκ l) r) (hm _ _ h0 (hκ l) r)
  have a2 := smul_eq_sum_of_mem_saturatedSpan e (v := T *ᵥ κ l - T0 *ᵥ κ l) ⟨1, one_ne_zero, by
    rw [one_smul]; exact g3 _ (by simp [κ, dotProduct_sub, mul_comm])⟩
  refine (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨fun f => τ (∑ r, Ψ f r * (T *ᵥ κ l - T0 *ᵥ κ l) r), funext fun r => ?_⟩
  have a3 := congrArg τ (congrFun a2 r)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at a3 ⊢
  rw [((hτ _ hρ).2.2 _ (a1 r)).2, translate_sum_mul hio hL τ hτ hCc (fun f => (holSeriesSubring (discFunctionProperties_holds₃ p) hio hL).sum_mem
    fun r _ => (holSeriesSubring (discFunctionProperties_holds₃ p) hio hL).mul_mem (hΨ f r) (a1 r)) (fun f => hw f r)] at a3
  rw [← a3, Pi.sub_apply, Pi.sub_apply, translate_sub_of_hol hio hL τ hτ hCc (hm _ _ hE.1.1 (hκ l) r) (hm _ _ h0 (hκ l) r)]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
