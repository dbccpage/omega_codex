import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.EnlargementRamification

section
namespace AbsoluteGrothendieck.CrossedProductExtension.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

section
variable (H : enlargementHypotheses₂ X A) (T : Pre A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : Mx T.toPre0 V)
include H hT hV hMx

def enlargedCoordinate₃ : RatFunc (Qb p) →ₐ[Qb p] T.KK := (exists_invariant_coordinate_finite_span₃ H T hT hV hMx).choose

theorem curveStabilizerAction_enlargedCoordinate (e : curveStabilizer₂ H T hT) (he : (e : GroupCrossedProduct A).right = 1) (r : RatFunc (Qb p)) :
    curveStabilizerAction H T hT e (enlargedCoordinate₃ H T hT hV hMx r) = enlargedCoordinate₃ H T hT hV hMx r :=
  (exists_invariant_coordinate_finite_span₃ H T hT hV hMx).choose_spec.1 e he r

@[reducible] def enlargedPreTower₃ : Pre0 A where
  KK := T.KK
  iF := T.iF
  iR := (enlargedCoordinate₃ H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
  iK := T.iK
  iT := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (enlargedCoordinate₃ H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun s => ((enlargedCoordinate₃ H T hT hV hMx).commutes s).symm
  E := curveStabilizer₂ H T hT
  act := curveStabilizerAction H T hT
  faith := curveStabilizerAction_injective H T hT hV hMx
  semi := fun e s => (curveStabilizerHom_towerAction H T hT e).1 s
  cont := fun z => exists_open_curveStabilizerAction_fixes H T hT z
  img := fun N hN => exists_open_subset_image_curveStabilizer H T hT N hN
  D_closed := isClosed_inl_mem_curveStabilizer H T hT hV hMx
  fixX := fun e he r => curveStabilizerAction_enlargedCoordinate H T hT hV hMx e he r
  fin := by
    letI : Algebra (RatFunc (Qb p)) T.KK := (enlargedCoordinate₃ H T hT hV hMx : RatFunc (Qb p) →+* T.KK).toAlgebra
    obtain ⟨B, hB⟩ := (exists_invariant_coordinate_finite_span₃ H T hT hV hMx).choose_spec.2
    refine ⟨B, fun z hz => hB (fun u => u ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK))
      (fun b hb => Submodule.subset_span hb) (Submodule.zero_mem _) (fun a b => Submodule.add_mem _)
      (fun r u hu => Submodule.smul_mem _ r hu) z fun d hd => ?_⟩
    have hE : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
    rw [Pre0.a, dif_pos hE, ← curveStabilizerAction_eq_act H T hT ⟨_, hE⟩]
    exact hz ⟨_, le_curveStabilizer H T hT hE⟩ rfl

@[reducible] def enlargedTower₃ : Pre A where
  toPre0 := enlargedPreTower₃ H T hT hV hMx
  ram := exists_finset_ramified_places_curveStabilizer H T hT hV hMx
  cusp := fun O => place_stabilizer_left_mem_cyc_cusp H T hT hV hMx O

theorem enlargedPreTower_a_eq_curveStabilizerAction {d : X.F} (hd : CrossedProductTowers.GroupCrossedProduct.inl d ∈ curveStabilizer₂ H T hT) (z : T.KK) :
    (enlargedPreTower₃ H T hT hV hMx).a d z = curveStabilizerAction H T hT ⟨_, hd⟩ z := by
  have hE : CrossedProductTowers.GroupCrossedProduct.inl d ∈ (enlargedPreTower₃ H T hT hV hMx).E := hd
  rw [Pre0.a, dif_pos hE]

theorem enlargedPreTower_a_of_mem_D₃ {d : X.F} (hd : d ∈ T.D) (z : T.KK) : (enlargedPreTower₃ H T hT hV hMx).a d z = T.a d z := by
  have hE : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd
  rw [enlargedPreTower_a_eq_curveStabilizerAction H T hT hV hMx (le_curveStabilizer H T hT hE), Pre0.a, dif_pos hE]
  exact curveStabilizerAction_eq_act H T hT ⟨_, hE⟩ z

end
end
end AbsoluteGrothendieck.CrossedProductExtension.W82.En
end

section
namespace AbsoluteGrothendieck.CrossedProductExtension.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem point_value_mem_algClosed_subfield (hGal : GaloisTheoryStatement p) (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (S : Subfield G.CC) (hS : IsAlgClosed S) (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) ∈ S)
    (hx : io T.x ∈ S) (z : T.KK) : io z ∈ S := by
  let j : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hp : ∀ q : Polynomial (Qb p), j (algebraMap _ (RatFunc (Qb p)) q) ∈ S := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      have : j (algebraMap _ (RatFunc (Qb p)) (Polynomial.C a)) = io (algebraMap (Qb p) T.KK a) := by
        rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]; rfl
      rw [this]; exact hio a
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial k a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem ha ?_
      rw [RatFunc.algebraMap_X]; exact hx
  have hj : ∀ r, j r ∈ S := fun r => by
    rw [← RatFunc.num_div_denom r, map_div₀]; exact div_mem (hp _) (hp _)
  obtain ⟨q, hqm, hq⟩ := e3_int hGal T z
  have hi : IsIntegral S (io z) := by
    refine ⟨q.map (j.codRestrict S hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one S _
    (IsAlgClosed.degree_eq_one_of_irreducible S (minpoly.irreducible hi))
  rw [← ha]; exact a.2

section
variable (H : enlargementHypotheses₂ X A) (T : Pre A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : Mx T.toPre0 V)
include H hT hV hMx

theorem om_mul_derivation_of_om_enlarged (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {W : Subgroup X.F}
    {w : X.F → ℂ_[p]} {g : T.KK} (hg : (enlargedPreTower₃ H T hT hV hMx).IsDifferentialFormOf₂ W w g) :
    T.IsDifferentialFormOf₂ W w (g * Dx (enlargedCoordinate₃ H T hT hV hMx RatFunc.X)) := by
  classical
  obtain ⟨m, c, P, h1, h2, h3⟩ := hg
  refine ⟨m, c, P, h1, h2, ?_⟩
  intro n G io q L x0 F hL D hio hxC hxL hD hEv
  obtain ⟨-, hext, -, -⟩ := ((H.pnt X A T.toPre0).2 n G io hio hxC).2 L x0 F hL D hxL hD
  obtain ⟨L', x1, F', hL', D', hle, hB, hD', hag⟩ := hext {enlargedCoordinate₃ H T hT hV hMx RatFunc.X}
  have hyL : io (enlargedCoordinate₃ H T hT hV hMx RatFunc.X) ∈ L' := hB _ (Finset.mem_singleton_self _)
  obtain ⟨-, -, -, hder⟩ := ((H.pnt X A T.toPre0).2 n G io hio hxC).2 L' x1 F' hL' D' (hle hxL) hD'
  have hyC : io (enlargedCoordinate₃ H T hT hV hMx RatFunc.X) ∉ G.C' := fun k =>
    hxC (embedding_mem_constants_of_coord_mem H.gal (enlargedPreTower₃ H T hT hV hMx) G io hio k T.x)
  obtain ⟨S, hS, hS2⟩ := hEv
  obtain ⟨k1, k2⟩ := h3 n G io q L' x1 F' hL' D' hio hyC hyL hD' ⟨S, hS, fun σ hσ => by
    obtain ⟨a1, a2⟩ := hS2 σ hσ
    refine ⟨⟨le_curveStabilizer H T hT a1.1, a1.2⟩, fun z => ?_⟩
    rw [enlargedPreTower_a_of_mem_D₃ H T hT hV hMx a1.1]; exact a2 z⟩
  refine ⟨k1, fun k => (k2 k).trans ?_⟩
  have e : D' k (io (enlargedCoordinate₃ H T hT hV hMx RatFunc.X)) =
      io (Dx (enlargedCoordinate₃ H T hT hV hMx RatFunc.X)) * D k (io T.x) := by
    rw [hder Dx hDx _ hyL k, hag k _ hxL]
  show _ * D' k (io (enlargedCoordinate₃ H T hT hV hMx RatFunc.X)) = _
  rw [e]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one, map_mul]
  ring

theorem enlargedTower_tower₂ : (enlargedTower₃ H T hT hV hMx).Tower := by
  intro z
  obtain ⟨W, hW, hz⟩ := hT z
  refine ⟨W, hW, ?_⟩
  have := e3_fd H.gal T.toPre0 hW
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T W hW).2
  have key : ∀ g ∈ T.Frm W, ∃ g0 : T.KK, g0 ∈ (enlargedPreTower₃ H T hT hV hMx).Frm W ∧
      g = g0 * Dx (enlargedCoordinate₃ H T hT hV hMx RatFunc.X) := by
    rintro g ⟨w, hw, hg⟩
    have k := characterForm_spec H.gal H.om (enlargedTower₃ H T hT hV hMx) hW hw
    refine ⟨_, ⟨w, hw, k⟩, ?_⟩
    rw [← characterForm_eq H.gal H.om T hW hw hg]
    exact characterForm_eq H.gal H.om T hW hw (om_mul_derivation_of_om_enlarged H T hT hV hMx Dx hDx k)
  have hle : T.KY W ≤ (enlargedPreTower₃ H T hT hV hMx).KY W := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨g, hg, g', hg', rfl⟩
    obtain ⟨a, ha, rfl⟩ := key g hg
    obtain ⟨b, hb', rfl⟩ := key g' hg'
    by_cases hc : Dx (enlargedCoordinate₃ H T hT hV hMx RatFunc.X) = 0
    · rw [hc, mul_zero, zero_div]; exact zero_mem _
    · rw [mul_div_mul_right _ _ hc]
      exact IntermediateField.subset_adjoin _ _ ⟨a, ha, b, hb', rfl⟩
  exact hle hz

end
end
end AbsoluteGrothendieck.CrossedProductExtension.W82.En
end

section
namespace AbsoluteGrothendieck.CrossedProductExtension.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

section
variable (H : enlargementHypotheses₂ X A) (T : Pre A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : Mx T.toPre0 V)
include H hT hV hMx

theorem form_eq_enlarged_form_mul_derivation₃ (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄ A W) :
    characterForm₂ T.toPre0 W w = characterForm₂ (enlargedPreTower₃ H T hT hV hMx) W w * Dx (enlargedCoordinate₃ H T hT hV hMx RatFunc.X) :=
  characterForm_eq H.gal H.om T hW hw
    (om_mul_derivation_of_om_enlarged H T hT hV hMx Dx hDx (characterForm_spec H.gal H.om (enlargedTower₃ H T hT hV hMx) hW hw))

theorem derivation_enlargedCoordinate_ne_zero₃ (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) :
    Dx (enlargedCoordinate₃ H T hT hV hMx RatFunc.X) ≠ 0 := by
  intro hc
  have hx : Transcendental (Qb p) T.x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 RatFunc.transcendental_X
  obtain ⟨W, hW, hxW⟩ := hT T.x
  rw [imageCurveField_eq_adjoin H.gal H.om T hW] at hxW
  have hle : IntermediateField.adjoin (Qb p) (e3_S T.toPre0 W) ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    rw [characterFormRatio₂, form_eq_enlarged_form_mul_derivation₃ H T hT hV hMx Dx hDx hW hw, hc, mul_zero, zero_div]
    exact zero_mem _
  obtain ⟨s, hs⟩ := IntermediateField.mem_bot.1 (hle hxW)
  exact hx (hs ▸ isAlgebraic_algebraMap s)

theorem formRatio_eq_formRatio_enlarged (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {W : Subgroup X.F}
    (hW : IsOpen (W : Set X.F)) {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄ A W) (hw' : w' ∈ WeightOneHoms₄ A W) :
    characterFormRatio₂ T.toPre0 W w w' = characterFormRatio₂ (enlargedPreTower₃ H T hT hV hMx) W w w' := by
  rw [characterFormRatio₂, characterFormRatio₂, form_eq_enlarged_form_mul_derivation₃ H T hT hV hMx Dx hDx hW hw, form_eq_enlarged_form_mul_derivation₃ H T hT hV hMx Dx hDx hW hw',
    mul_div_mul_right _ _ (derivation_enlargedCoordinate_ne_zero₃ H T hT hV hMx Dx hDx)]

theorem mx_enlargedPreTower_top₂ : Mx (enlargedPreTower₃ H T hT hV hMx) ⊤ := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd H.gal T.toPre0 htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  intro s _ ψ hψ
  have h := (good_iff_towerAction H (enlargedTower₃ H T hT hV hMx) _ ψ).1 hψ
  refine ⟨ψ, h.1, fun W hW w hw w' hw' => ?_⟩
  obtain ⟨hW', ht⟩ := isOpen_conj_and_conj_form_mem H.conj T (CrossedProductTowers.GroupCrossedProduct.inl s) hW hw
  obtain ⟨-, ht'⟩ := isOpen_conj_and_conj_form_mem H.conj T (CrossedProductTowers.GroupCrossedProduct.inl s) hW hw'
  rw [formRatio_eq_formRatio_enlarged H T hT hV hMx Dx hDx hW hw hw', formRatio_eq_formRatio_enlarged H T hT hV hMx Dx hDx hW' ht ht']
  exact h.2 W hW w hw w' hw'

theorem isPt_enlargedPreTower₂ {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F)
    (h : AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.IsPt T.toPre0 V G io q) : AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.IsPt (enlargedPreTower₃ H T hT hV hMx) V G io q := by
  obtain ⟨h1, h2, h3, S, hS, h4⟩ := h
  have hCF : ∀ c ∈ G.C', c ∈ G.FF := fun c hc => by
    have : c ∈ (G.FF : Set G.CC) := by
      rw [G.FF_eq]; exact subset_closure (Subfield.subset_closure (Or.inl hc))
    exact this
  have hA : IsAlgClosed (algebraicClosure G.FF G.CC) := IsAlgClosure.isAlgClosed G.FF
  refine ⟨h1, fun k => h2 (embedding_mem_constants_of_coord_mem H.gal (enlargedPreTower₃ H T hT hV hMx) G io h1 k T.x), ?_,
    S, hS, fun σ hσ => ?_⟩
  · have key := point_value_mem_algClosed_subfield H.gal T.toPre0 G io (algebraicClosure G.FF G.CC).toSubfield hA
      (fun s => by
        rw [h1 s]
        exact (algebraicClosure G.FF G.CC).algebraMap_mem ⟨_, hCF _ ((G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)⟩)
      (mem_algebraicClosure_iff.2 (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield _ _ h3)) (enlargedCoordinate₃ H T hT hV hMx RatFunc.X)
    exact AbsoluteGrothendieck.CrossedProductExtension.W71.Gh.gh_alg_of _ _ (mem_algebraicClosure_iff.1 key)
  · obtain ⟨a1, a2⟩ := h4 σ hσ
    refine ⟨⟨le_curveStabilizer H T hT a1.1, a1.2⟩, fun z => ?_⟩
    rw [enlargedPreTower_a_of_mem_D₃ H T hT hV hMx a1.1]; exact a2 z

end
end
end AbsoluteGrothendieck.CrossedProductExtension.W82.En
end

section
namespace AbsoluteGrothendieck.CrossedProductExtension.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

variable (p) in
theorem towerEnlargementToStabilizer_of_in₃ (h : In p) : TowerEnlargementToStabilizer p := by
  intro X A T V _ hV hT hMx
  have H : enlargementHypotheses₂ X A := ⟨h.h.gal, h.h.om, h.h.conj, h.h.pnt, h.h.gi, h.h.cuspCondition₂⟩
  exact ⟨enlargedTower₃ H T hT hV hMx, RingEquiv.refl T.KK, enlargedTower_tower₂ H T hT hV hMx, mx_enlargedPreTower_top₂ H T hT hV hMx,
    fun n G io q hq => isPt_enlargedPreTower₂ H T hT hV hMx G io q hq⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.W82.En
end
