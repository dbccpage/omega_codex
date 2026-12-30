import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.BlockChart
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianMatrixCells
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
open Matrix Topology NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.t6_conv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

instance finDimCol : FiniteDimensional ℝ (ColumnBlock n) := inferInstanceAs (FiniteDimensional ℝ (Fin n → Fin 1 → ℂ))

instance finDimSq : FiniteDimensional ℝ (Msq n) := inferInstanceAs (FiniteDimensional ℝ (Fin n → Fin n → ℂ))

abbrev HoroballChartSpace (E : Type) [Field E] [NumberField E] (n : ℕ) : Type := AutomorphicRepresentationsGL.CP E → Msq n × ColumnBlock n × ℝ

def chartG (Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1)) : HoroballChartSpace E n := fun w => (chartA (Q.1 w), chartU (Q.1 w), chartT (Q.1 w))

variable (E n) in
def horoballChartImage : Set (HoroballChartSpace E n) := {p | (∀ w, (p w).1.PosDef) ∧ ∑ w, (p w).2.2 = 0}

theorem chartG_mem (Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1)) : chartG Q ∈ horoballChartImage E n := by
  refine ⟨fun w => posDef_chartBlock (Q.2.1 w), ?_⟩
  have hre : ∀ w, (((Q.1 w).det.re : ℝ) : ℂ) = (Q.1 w).det := fun w => (real_of_pos (Q.2.1 w).det_pos).1
  have hp : ((∏ w, (Q.1 w).det.re : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_prod]
    simpa only [hre] using Q.2.2
  have hp' : ∏ w, (Q.1 w).det.re = 1 := by exact_mod_cast hp
  show ∑ w, chartT (Q.1 w) = 0
  simp only [chartT]
  rw [← Real.log_prod fun w _ => (real_of_pos (Q.2.1 w).det_pos).2.ne', hp', Real.log_one]

def chartInverse (p : HoroballChartSpace E n) (hp : p ∈ horoballChartImage E n) : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) :=
  ⟨fun w => mkMat (p w).1 (p w).2.1 (p w).2.2, fun w => mkQ_posDef _ _ (hp.1 w),
    (Finset.prod_congr rfl fun w _ => mkQ_det (p w).2.1 (p w).2.2 (hp.1 w)).trans (by
      rw [← Complex.ofReal_prod, ← Real.exp_sum, hp.2, Real.exp_zero, Complex.ofReal_one])⟩

theorem chart_chartInverse₂ (p : HoroballChartSpace E n) (hp : p ∈ horoballChartImage E n) : chartG (chartInverse p hp) = p := by
  funext w
  obtain ⟨h1, h2, h3⟩ := chart_mkQ (p w).2.1 (p w).2.2 (hp.1 w)
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem convex_horoballChartImage : Convex ℝ (horoballChartImage E n) := fun p hp q hq a b ha hb hab => by
  refine ⟨fun w => posDef_comb (hp.1 w) (hq.1 w) ha hb hab, ?_⟩
  have e : ∀ w, ((a • p + b • q) w).2.2 = a * (p w).2.2 + b * (q w).2.2 := fun w => rfl
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2, mul_zero, add_zero]

theorem chartG_cont : Continuous (chartG : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) → HoroballChartSpace E n) :=
  continuous_pi fun w => cont_chart ((continuous_apply w).comp continuous_subtype_val) fun Q => Q.2.1 w

theorem chartG_emb : IsEmbedding (chartG : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) → HoroballChartSpace E n) := by
  let W := {p : HoroballChartSpace E n // ∀ w, (p w).1.det ≠ 0}
  let G : W → (AutomorphicRepresentationsGL.CP E → Msq (n + 1)) := fun p w => mkMat (p.1 w).1 (p.1 w).2.1 (p.1 w).2.2
  let F : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) → W := fun Q => ⟨chartG Q, fun w => det_ne (posDef_chartBlock (Q.2.1 w))⟩
  have cF : Continuous F := chartG_cont.subtype_mk _
  have cG : Continuous G := continuous_pi fun w => by
    have hp : Continuous fun p : W => p.1 w := (continuous_apply w).comp continuous_subtype_val
    exact cont_mkQ (continuous_fst.comp hp) (continuous_fst.comp (continuous_snd.comp hp))
      (continuous_snd.comp (continuous_snd.comp hp)) fun p => p.2 w
  have hgf : G ∘ F = fun Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) => Q.1 := by
    funext Q w
    exact mkQ_chart (Q.2.1 w)
  have hE : IsEmbedding (G ∘ F) := by
    rw [hgf]
    exact IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp cF cG hE)

def coordsAtPlace (w : AutomorphicRepresentationsGL.CP E) (x : Fin (n + 1) → E) : Fin n → ℂ := fun i => AutomorphicRepresentationsGL.coE w (x (splitE n (Sum.inl i)))

theorem archimedeanHeight_eq (Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1)) {x : Fin (n + 1) → E} (hx : x (Fin.last n) = 0) :
    UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight Q.1 x = ∏ w, inverseFormValue (coordsAtPlace w x) (chartG Q w).1 := by
  unfold UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight
  refine Finset.prod_congr rfl fun w _ => ?_
  have h0 : (fun i => AutomorphicRepresentationsGL.coE w (x i)) (Fin.last n) = 0 := by simp [hx]
  rw [quad_last (Q.1 w) h0]
  show _ = (star (coordsAtPlace w x) ⬝ᵥ ((chartA (Q.1 w))⁻¹ *ᵥ coordsAtPlace w x)).re
  rw [chartA, inv_inv_of_posDef₂ (posDef_upperLeftBlock (Q.2.1 w))]
  rfl

theorem image_eq {x : Fin (n + 1) → E} (hx : x (Fin.last n) = 0) (c : ℝ) :
    chartG '' {Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) | UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight Q.1 x < c} =
      {p | p ∈ horoballChartImage E n ∧ ∏ w, inverseFormValue (coordsAtPlace w x) (p w).1 < c} := by
  ext p
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨chartG_mem Q, ?_⟩
    rw [← archimedeanHeight_eq Q hx]
    exact hQ
  · rintro ⟨hp, h⟩
    refine ⟨chartInverse p hp, ?_, chart_chartInverse₂ p hp⟩
    show UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight _ x < c
    rw [archimedeanHeight_eq _ hx, chart_chartInverse₂]
    exact h

theorem conv_img {x : Fin (n + 1) → E} (hx : x (Fin.last n) = 0) {c : ℝ} (c0 : 0 < c) :
    Convex ℝ (chartG '' {Q : UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E (n + 1) | UnitaryCusps.UnitarySymmetricSpace₂.archimedeanHeight Q.1 x < c}) := by
  rw [image_eq hx]
  by_cases hx0 : (fun i => x (splitE n (Sum.inl i))) = 0
  · have h0 : ∀ (w : AutomorphicRepresentationsGL.CP E) (Y : Msq n), inverseFormValue (coordsAtPlace w x) Y = 0 := fun w Y => by
      have : coordsAtPlace w x = 0 := by
        funext i
        have hi : x (splitE n (Sum.inl i)) = 0 := congrFun hx0 i
        show AutomorphicRepresentationsGL.coE w (x (splitE n (Sum.inl i))) = 0
        rw [hi, map_zero]
      simp [inverseFormValue, this]
    simp only [h0]
    by_cases h : ∏ _w : AutomorphicRepresentationsGL.CP E, (0 : ℝ) < c
    · convert convex_horoballChartImage (E := E) (n := n) using 1
      ext p
      exact and_iff_left h
    · convert convex_empty (𝕜 := ℝ) (E := HoroballChartSpace E n) using 1
      ext p
      exact ⟨fun q => h q.2, False.elim⟩
  · have hw : ∀ w : AutomorphicRepresentationsGL.CP E, coordsAtPlace w x ≠ 0 := fun w h => hx0 (by
      funext i
      have := congrFun h i
      simpa [coordsAtPlace] using this)
    refine conv_prod (C := horoballChartImage E n) (fun w p => inverseFormValue (coordsAtPlace w x) (p w).1)
      (fun w p hp => qvalue_pos (hp.1 w) (hw w))
      (fun w => ⟨convex_horoballChartImage, fun p hp q hq a b ha hb hab => ?_⟩) convex_horoballChartImage c0
    exact concave_inv_inverseFormValue (hw w) (hp.1 w) (hq.1 w) ha hb hab

theorem qvalue_scalar {t : ℝ} (ht : 0 < t) (x : Fin n → ℂ) :
    inverseFormValue x (((t⁻¹ : ℝ) : ℂ) • (1 : Msq n)) = t * (star x ⬝ᵥ x).re := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : (((t⁻¹ : ℝ) : ℂ) • (1 : Msq n))⁻¹ = (t : ℂ) • (1 : Msq n) := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, Matrix.mul_one, Complex.ofReal_inv, mul_inv_cancel₀ hc, one_smul]
  rw [inverseFormValue, e, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem nonempty_complexPlace₅ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] : Nonempty (AutomorphicRepresentationsGL.CP E) :=
  ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩

end ArtinGaloisProofs.t6_conv

namespace ArtinGalois.RCt
open ArtinGaloisProofs.t6_conv

theorem horoballConvexity_holds : ConvG := by
  intro E _ _ _ n
  obtain ⟨r, ⟨ψ⟩⟩ := ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo.exists_lin (HoroballChartSpace E n)
  refine ⟨r, ψ ∘ chartG, ψ.toHomeomorph.isEmbedding.comp chartG_emb, fun c hc => ⟨fun x hx => ?_, fun s hs => ?_⟩⟩
  · rw [Set.image_comp]
    exact (conv_img hx hc).linear_image ψ.toLinearEquiv.toLinearMap
  · have := nonempty_complexPlace₅ E
    obtain ⟨t, ht, h⟩ := ArithmeticGroupCohomology.PositiveDefiniteTwoByTwo.small_t s (fun x w => (star (coordsAtPlace w x) ⬝ᵥ coordsAtPlace w x).re) hc
    have hp : (fun _ : AutomorphicRepresentationsGL.CP E => ((((t⁻¹ : ℝ) : ℂ) • (1 : Msq n), 0, 0) :
        Msq n × ColumnBlock n × ℝ)) ∈ horoballChartImage E n :=
      ⟨fun w => PosDef.one.smul (Complex.zero_lt_real.2 (inv_pos.2 ht)), by simp⟩
    refine ⟨chartInverse _ hp, fun x hx => ?_⟩
    rw [archimedeanHeight_eq _ (hs x hx), chart_chartInverse₂]
    simpa only [qvalue_scalar ht] using h x hx

end ArtinGalois.RCt
