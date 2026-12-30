import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Lattice.FormPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.CrossedClassFromTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To
variable {X : Ctx p} {A : Arith X.toBase}

theorem mem_decomposition_of_acts_on_ratios₂ (hI : In p) (hG : G0 X) (Φ : Fam A) (a : Φ.J 0) (T : Pre A) (f : ∀ l, Φ.J l → T.KK)
    (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.IsGeneratedByEquivariantFamily T.toPre0 f) (hτ : Φ.CrossedMapsGeneratorsToChain a T.toPre0 f τ)
    (hq : Φ.IsCrossedDecompositionLift T.toPre0 τ q) (hP : PP Φ a T.toPre0 f τ q) : CrossedTowerAuxiliary.Mx T.toPre0 (Φ.V 0) := by
  intro s hs ψ hψ
  have hs0 := (inl_mem_iff_mem_level_zero Φ.toSc s).2 hs
  have hi0 := inv_mem hs0
  have hQ : Φ.IsEmbeddingOverAlgClosure (τ.comp ψ) := fun c => (congrArg τ (hψ.1 c)).trans (hτ.1 c)
  refine (hT.2.2.2.2.2 s hs τ (τ.comp ψ) hτ.1 hQ fun l => ?_).1
  obtain ⟨g, h1, h0, h2⟩ := T2.t2_gen hI (limitPointProperties_holds₄ hI) (towerStabiliserGroup_holds₅ hI) hG Φ a T f τ q hT hτ hq hP l
  have hV := (exists_pair_foxDerivationMatrix₂ (Φ.M l)).1
  have hw := T2.form_abelianization_mem_weightSpace (Φ.z l) (Φ.alg l)
  have hk : ∀ {e : CrossedProduct A}, e ∈ Φ.E0 → ∀ v ∈ Φ.V l, cj e v ∈ Φ.V l := fun he v hv => (Φ.N_eq l _ he v hv).1
  have htr : ∀ w : X.F → ℂ_[p], CrossedTowerAuxiliary.Trn (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s : CrossedProduct A) (Φ.V l) (Φ.V l) w
      fun v => w (cj (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s : CrossedProduct A)⁻¹ v) := fun w v v' h => by
    have e1 : v' = cj (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s : CrossedProduct A) v := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl_injective (h.trans (inl_conj_eq _ v).symm)
    have e2 : cj (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s : CrossedProduct A)⁻¹ v' = v := by
      rw [e1, ← crossed_conj_mul, inv_mul_cancel]
      simp [cj]
    refine ⟨⟨fun hv => e2 ▸ hk hi0 _ hv, fun hv => e1 ▸ hk hs0 _ hv⟩, ?_⟩
    change w (cj _ v') = chi p 1 * (1 : padicAbsGaloisGroup p) • w v
    rw [e2, chi_one_eq_one, padicAbsGalois_one_smul, one_mul]
  have hom : ∀ j, T.IsFormOfHom₂ (Φ.V l) (fun v => form ((Φ.z l).c j) ((Φ.M l).ab (cj (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s : CrossedProduct A)⁻¹ v)))
      (to_v Φ (algebraMap (Qb p) T.KK) (to_N Φ l (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s)⁻¹) g j) := fun j =>
    TowerFormsPoints.KY.markedCuspVector_congr₂ T.toPre0 (TowerFormsPoints.KY.markedCuspVector_sum₂ hI.gal hI.om T hV hw h1
      (to_N Φ l (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s)⁻¹ j) Finset.univ).2 fun v hv => by
        rw [(Φ.N_eq l _ hi0 v hv).2 j, ← to_N_map Φ l hi0]
        change _ = chi p (1 : padicAbsGaloisGroup p)⁻¹ * ∑ k, _ * (1 : padicAbsGaloisGroup p)⁻¹ • _
        simp only [inv_one, chi_one_eq_one, padicAbsGalois_one_smul, one_mul, Matrix.map_apply]
  have hrow : to_v Φ (algebraMap (Qb p) T.KK) (to_N Φ l (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s)⁻¹) g (Φ.ι0 l a) = g (Φ.ι0 l a) :=
    τ.injective ((to_v_map Φ _ (algebraMap (Qb p) (Φ.C 0)) τ (RingHom.id _) hτ.1 _ _ _).trans
      ((congrFun (levelAction_eq_matrixAction Φ l hi0 _).symm _).trans (levelMatrix_action_base_index _ l hi0 _ a)))
  have key : (fun j => (τ.comp ψ) (f l j)) = Φ.nv l (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl s)⁻¹ fun j => τ (f l j) := by
    funext j
    have h3 := hψ.2 _ _ _ _ _ _ _ _ _ _ hV (hw j) (hw (Φ.ι0 l a)) (htr _) (htr _) (h1 j) (h1 _) (hom j) (hom _)
    rw [RingHom.comp_apply, h2 j, h3, hrow, levelAction_eq_matrixAction Φ l hi0]
    refine Eq.trans (congrArg τ ?_) (to_v_map Φ (algebraMap (Qb p) T.KK) (algebraMap (Qb p) (Φ.C 0)) τ (RingHom.id _)
      hτ.1 _ (f l) j)
    simp only [to_v, Matrix.mulVec, dotProduct, h2, Finset.sum_div, mul_div_assoc]
    rfl
  rw [key, ← map_inv]
  have h4 := (levelMatricesCocycle_holds₆ hI X A Φ.toSc l).2.2.2.2.2.2.2.2.2
  exact (h4.1 s hs s⁻¹ (inv_mem hs) _).symm.trans (by rw [mul_inv_cancel]; exact h4.2.1 _)

def cg_From (A : Arith X.toBase) {M : L0.Mod X} (z : Pt M) (x : z.G.CC) : Prop :=
  ∃ T : Pre A, T.Tower ∧ CrossedTowerAuxiliary.Mx T.toPre0 M.V ∧ ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F),
    TowerFormsPoints.IsPt T.toPre0 M.V z.G io q ∧ z.eta x = - z.G.hy fun δ => M.ab (q δ)

theorem cg_from (hI : In p) (hG : G0 X) (Φ : Fam A) (a : Φ.J 0) (hF : ∀ y, Φ.Chain a y → Free Φ y)
    (hP : ∀ (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
      Φ.IsGeneratedByEquivariantFamily T f → Φ.CrossedMapsGeneratorsToChain a T f τ → Φ.IsCrossedDecompositionLift T τ q → PP Φ a T f τ q)
    (y : ∀ l, Φ.J l → Φ.C 0) (hy : Φ.Chain a y) :
    ∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.CrossedPointTendsTo m x (y m) → cg_From A (Φ.z 0) (Φ.x0 (Φ.ancestorZero m x)) := by
  obtain ⟨T, f, τ, hT, hτ, hf⟩ := towerProperty_holds₈ hI X A hG Φ a y hy (hF y hy)
  obtain ⟨-, ⟨q, hq⟩, hW, -⟩ := towerStabiliserGroup_holds₅ hI X A hG Φ a T f τ hT hτ
  have hc : PlaceStabilisersTrivial₃ T := cuspCondition_holds₂ hI X A hG.2.2 T
  have hpp := hP T f τ q hT hτ hq
  let T' : Pre A := { toPre0 := T, ram := ⟨∅, fun O e h1 h2 h3 => absurd (hc O e h1 h3) h2⟩, cusp := hc }
  have htw : T'.Tower := towerFieldIsUnionOfCurveFields_holds₅ hI X A hG Φ a T' f τ q hT hτ hq hpp
  obtain ⟨m1, hm1⟩ := hpp.1
  refine ⟨m1, fun m hm x hx => ⟨T', htw, mem_decomposition_of_acts_on_ratios₂ hI hG Φ a T' f τ q hT hτ hq hpp, τ, q, ⟨hτ.1, hτ.2.1, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hT.2.2.2.1
    have h1 := ((limitPointProperties_holds₄ hI X A hG Φ a 0).2 _ (hτ.2.2 0).1).2.2.2.2.2.1 j
    change isAlgebraicOverSubfield _ (τ T.x)
    rw [hj]
    exact h1
  · obtain ⟨W, h1, ⟨S, h2, h3⟩, -⟩ := hW q hq 0
    refine ⟨S, h2, fun σ hσ => ?_⟩
    have h4 := (h1 σ).1 (h3 σ hσ)
    exact ⟨⟨h4.1.1, h4.2⟩, h4.1.2⟩
  · refine hm1 m hm x ?_
    have : (fun j => τ (f m j)) = y m := funext (hf m)
    rw [this]
    exact hx

open Classical in
theorem visibleClassFromTower_holds₈ (hI : In p) : CrossedTowerAuxiliary.VisibleClassFromTower p := by
  intro X A hns
  have hG : G0 X := ⟨by have := X.hyp.2.1.1; omega, X.hyp.2.1.1, hns⟩
  obtain ⟨N, hN, h3⟩ := hI.n3 X
  refine ⟨N, hN, fun M z hMN hM hL hA y hy => ?_⟩
  obtain ⟨κ1, h1⟩ := freeness_holds₇ hI X A hG
  obtain ⟨κ2, h2⟩ := crossedTowerPersistence_holds hI X A hG
  obtain ⟨S, hS, hb⟩ := stableStepChainsExist_holds₄ hI X A M z hM hL hA (fun V a b => h3 V a (b.trans hMN))
    fun M0 z0 M => max (κ1 M0 z0 M) (κ2 M0 z0 M)
  obtain ⟨Φ, rfl⟩ := (approximantFamilyExists_holds₇ hI X A).1 S
  obtain ⟨rfl, hz⟩ := Sigma.mk.inj hb
  obtain rfl := eq_of_heq hz
  have b1 : Φ.Big κ1 := fun l => (le_max_left _ _).trans (hS l)
  have b2 : Φ.Big κ2 := fun l => (le_max_right _ _).trans (hS l)
  obtain ⟨hA', -, -, hinj, hreps, -, h0⟩ := ancestorLimitsBaseLevel_holds₄ hI X A Φ
  obtain ⟨-, -, -, -, -, -, hx1, -, hx2⟩ := hI.cl X (Φ.M 0) (Φ.z 0)
  have hat : ∀ x x' y', Eqv (Φ.z 0).β x x' → ((Φ.z 0).BlockHasPointAt x' y' ↔ (Φ.z 0).BlockHasPointAt x y') := fun x x' y' e => by
    simp only [Pt.BlockHasPointAt, Pt.E, ((hx1 x).2.2.2.1 x' e).2]
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hy.1
  have ha : y a ≠ 0 := ha
  have hy0 : ((y a)⁻¹ • y) ≠ 0 := smul_ne_zero (inv_ne_zero ha) hy.1
  have hiff : ∀ u : Φ.I 0, Φ.CrossedPointTendsTo 0 u ((y a)⁻¹ • y) ↔ (Φ.z 0).BlockHasPointAt (Φ.x0 u) y := fun u =>
    ((h0 u).2.2.1 _ hy0).trans (top_at_smul _ _ _ (inv_ne_zero ha) y)
  have hn1 : ((y a)⁻¹ • y) (Φ.ι0 0 a) = 1 := inv_mul_cancel₀ ha
  obtain ⟨-, XX, hXX, hne⟩ := id hy
  have hmem : (y a)⁻¹ • y ∈ Φ.CrossedVisiblePointLimits a 0 := by
    refine ⟨hn1, ?_⟩
    have : ∃ x ∈ XX, (Φ.z 0).BlockHasPointAt x y := by
      by_contra hc
      push Not at hc
      apply hne
      funext i k
      simp only [Pt.etaAt, Finset.filter_false_of_mem hc, Finset.sum_empty, Pi.zero_apply]
    obtain ⟨x, hx, hxy⟩ := this
    obtain ⟨x1, h, e⟩ := hreps.2.2 x (hXX.1 x hx)
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h
    have hu : (Φ.z 0).BlockHasPointAt (Φ.x0 u) y := (hat _ _ _ e).1 hxy
    refine ⟨u, ((h0 u).2.2.2 a).2 ?_, (hiff u).2 hu⟩
    have hne' : Φ.CrossedLevelZeroEtaCoordinate u a a ≠ 0 := ((hA' 0 u).2.2.1 a _ ((hiff u).2 hu) hn1).1
    obtain ⟨la, hla⟩ := hu.2 a
    have hl : la ≠ 0 := by
      rintro rfl
      exact hne' (by simpa [Fam.CrossedLevelZeroEtaCoordinate] using hla a)
    have : (fun j => Φ.CrossedLevelZeroEtaCoordinate u j a) = la • y := funext fun j => hla j
    rw [this]
    exact visible_smul _ _ hl _ hy
  obtain ⟨n, w, hn0, hw, hsum⟩ := visibleClassSumOnChains_holds₄ hI X A hG Φ a _ hmem (fun u => cg_From A (Φ.z 0) (Φ.x0 u)) fun c hc _ =>
    cg_from hI hG Φ a (h1 Φ b1 a) (h2 Φ b2 a) c hc
  by_cases hc : ∃ u, w u ≠ 0
  · obtain ⟨u, hu⟩ := hc
    exact ⟨Φ.x0 u, hreps.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)), (hiff u).1 (hw u hu).1, (hw u hu).2⟩
  push Not at hc
  refine absurd (funext fun i => funext fun k => ?_) hne
  obtain ⟨L, hL'⟩ := ((weightZeroOneDecomposition_holds₈ hI).1 X (Φ.M 0) (Φ.z 0) (Φ.full 0)).2.2
  have hE : ∀ u : Φ.I 0, (Φ.z 0).eta (Φ.x0 u) i k = ∑ j, (Φ.z 0).G.io (L i j) * Φ.CrossedLevelZeroEtaCoordinate u j k := fun u =>
    hL' _ (Φ.z 0).G (fun i => (Φ.z 0).eta (Φ.x0 u) i k) (fun c hc => (hx2 _ (hreps.1 _
      (Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ u)))).2.2.1 c hc k) i
  have hβ := top_beta_add (Φ.z 0)
  choose σ hσ using fun x : XX => let ⟨x1, h, e⟩ := hreps.2.2 x (hXX.1 x x.2)
    (let ⟨u, _, h'⟩ := Finset.mem_image.1 h; ⟨u, h' ▸ e⟩ : ∃ u : Φ.I 0, Eqv (Φ.z 0).β (Φ.x0 u) x)
  have hbij : Function.Bijective σ := ⟨fun x x' e => Subtype.ext (hXX.2.1 x x.2 x' x'.2
      (top_eqv_trans hβ (top_eqv_symm hβ (hσ x)) (e ▸ hσ x'))), fun u => by
    have hu := Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ u)
    obtain ⟨x, hx, e⟩ := hXX.2.2 _ (hreps.1 _ hu)
    exact ⟨⟨x, hx⟩, hinj (hreps.2.1 _ (Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ _)) _ hu
      (top_eqv_trans hβ (hσ ⟨x, hx⟩) e))⟩⟩
  have e1 : (Φ.z 0).etaAt XX y i k = ∑ u ∈ Finset.univ.filter (fun u => Φ.CrossedPointTendsTo 0 u ((y a)⁻¹ • y)),
      (Φ.m 0 u : Φ.C 0) * (Φ.z 0).eta (Φ.x0 u) i k := by
    rw [Pt.etaAt, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort XX]
    refine Fintype.sum_bijective σ hbij _ _ fun x => ?_
    rw [((hx1 _).2.2.2.1 x (hσ x)).1, ((hx1 _).2.2.2.1 x (hσ x)).2, (h0 _).1]
    exact if_congr ((hat _ _ _ (hσ x)).trans (hiff _).symm) rfl rfl
  have e2 : ∀ j, ∑ u ∈ Finset.univ.filter (fun u => Φ.CrossedPointTendsTo 0 u ((y a)⁻¹ • y)), (Φ.m 0 u : Φ.C 0) * Φ.CrossedLevelZeroEtaCoordinate u j k = 0 :=
    fun j => by
      have := hsum j k
      simp only [hc, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hn0)
  rw [e1]
  simp only [hE, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [mul_left_comm _ ((Φ.z 0).G.io _), ← Finset.mul_sum, e2, mul_zero]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.CrossedClassFromTower
end
