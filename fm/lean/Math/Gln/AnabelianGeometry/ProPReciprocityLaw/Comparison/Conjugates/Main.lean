import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Conjugates.Congruence
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Steps
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Matrix MumfordTateTateForms.LG Family Analytic

namespace Conjugates
variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ ≃+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {z y : Fin n → ℂ} {Z : LevelRing.Lin n g} {F₀ F : ThetaLaw ℂ_[p] g}
  {U₀ U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]} {φ : Mx g ℤ} {Q : Φ.ι → MvPolynomial Φ.ι ℂ_[p]}
  {ψ : Fin g → MvPowerSeries (Fin g) ℂ_[p]} {f : MvPowerSeries (Fin g) ℂ_[p]}

section matrices
variable {L L' L'' : Fin (g + g) → MvPowerSeries (Fin g) ℂ_[p]} {A B : Mx g ℂ_[p]}

variable (U L L' A) in
def IsTransform : Prop := ∀ i, IsAnalyticElement U (L' i - ∑ j, A i j • L j)

theorem sum_smul_sub_sum (i) : ∑ j, B i j • (L' j - ∑ k, A j k • L k) =
    ∑ j, B i j • L' j - ∑ k, (B * A) i k • L k := by
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, mul_apply, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

theorem IsTransform.trans (h' : IsTransform U L' L'' B) (h : IsTransform U L L' A) :
    IsTransform U L L'' (B * A) := fun i => by
  simpa only [sum_smul_sub_sum, sub_add_sub_cancel] using
    (h' i).add (.sum (s := .univ) fun j _ => (h j).smul (B i j))

theorem IsTransform.symm (h : IsTransform U L L' A) (hA : IsUnit A.det) : IsTransform U L' L A⁻¹ :=
  fun i => by
    simpa [sum_smul_sub_sum, nonsing_inv_mul _ hA, one_apply] using
      (IsAnalyticElement.sum (s := .univ) fun j _ => (h j).smul (A⁻¹ i j)).neg

end matrices

theorem eq_zero_of_isAnalyticElement (hI : IntegralsIndependent p)
    (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z) (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U)
    {c : Fin (g + g) → ℂ_[p]} (h : IsAnalyticElement U (∑ j, c j • F.quasiLog j)) : c = 0 := by
  obtain ⟨C, hC⟩ := hI _ _ _ Φ ι r y Z G F U M
  by_contra hc
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt (norm_pos_iff.2 hc) C
  obtain ⟨k, hk, b⟩ := h ε hε
  exact lt.not_ge <| hC c k ε hk (Analytic.boundedBy_pderiv b) <|
    ((b.subst M.isOver_top.constantCoeff_add fun i d => (M.isOver_top.add_mem i d).2).sub
      (b.subst (fun _ => constantCoeff_X _) fun _ => Analytic.boundedBy_X _)).sub
      (b.subst (fun _ => constantCoeff_X _) fun _ => Analytic.boundedBy_X _)

theorem isAnalyticElement_subst (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z)
    (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U) (hψ : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U φ Q ψ)
    (hf : IsAnalyticElement U f) : IsAnalyticElement U (subst ψ f) := by
  obtain ⟨q, bq, q1, hq⟩ := hψ.series
  have h (i) : IsRegularSeries U (subst ψ (U i) * q) := by
    rw [mul_comm, ← hq]
    exact isRegularSeries_aeval _
  have : IsRegularSeries U (formAt ι r none fun i => subst ψ (U i) * q) := .sum fun i _ => (h i).smul _
  rw [formAt_mul, formAt_none_subst G M hψ.constantCoeff_eq, one_mul] at this
  exact (hf.subst hψ.constantCoeff_eq hψ.integral).trans
    (fun i => ((h i).of_mul this bq q1).isAnalyticElement) fun i => ⟨1, M.boundedBy i⟩

section disc
variable (hH : Horizontal p) (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r z Z)
  (hy : InDisc Φ (ι : ℂ →+* ℂ_[p]) z y) (M₀ : IsModel Φ (ι : ℂ →+* ℂ_[p]) r z F₀ U₀)
  (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U)
include hH G hy M₀ M

theorem isAnalyticElement_of_inDisc (hf : IsAnalyticElement U f) : IsAnalyticElement U₀ f :=
  let ⟨_, _, h⟩ := (hH _ _ _ Φ ι r z Z G y F₀ U₀ F U hy M₀ M).1
  hf.trans (fun i => (h i).2) fun i => ⟨1, M₀.boundedBy i⟩

theorem isAnalyticElement_subst_of_inDisc (hψ : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U φ Q ψ)
    (f) (hf : IsAnalyticElement U₀ f) : IsAnalyticElement U₀ (subst ψ f) :=
  isAnalyticElement_of_inDisc hH G hy M₀ M <| isAnalyticElement_subst (G.of_inDisc hy) M hψ <|
    isAnalyticElement_of_inDisc hH (G.of_inDisc hy) (inDisc_symm G.integral.mem hy) M M₀ hf

theorem isUnit_det_transport (hs : ∃ C, Φ.Slow (ι : ℂ →+* ℂ_[p]) C z) :
    IsUnit (LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y y)).det := by
  have h : IsUnit (riemannForm ℂ_[p] g).det := by
    rw [riemannForm, det_reindex_self]
    exact isUnit_det_of_right_inverse (B := fromBlocks 0 (-1) 1 0) (by simp [fromBlocks_multiply])
  rw [← ((hH _ _ _ Φ ι r z Z G y F₀ U₀ F U hy M₀ M).2 hs).1, det_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem isTransform_subst (hs : ∃ C, Φ.Slow (ι : ℂ →+* ℂ_[p]) C z)
    (hψ : IsFormalMap Φ (ι : ℂ →+* ℂ_[p]) r y F U φ Q ψ) :
    letI J := LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y y)
    IsTransform U₀ F₀.quasiLog (fun i => subst ψ (F₀.quasiLog i)) (J⁻¹ * (deRham Φ y φ).map ι * J) := by
  have h : IsTransform U₀ F₀.quasiLog F.quasiLog (LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y y)) :=
    ((hH _ _ _ Φ ι r z Z G y F₀ U₀ F U hy M₀ M).2 hs).2
  refine .trans (.trans (L' := fun i => subst ψ (F.quasiLog i))
    (.symm (fun i => ?_) (isUnit_det_transport hH G hy M₀ M hs))
    fun i => isAnalyticElement_of_inDisc hH G hy M₀ M (hψ.quasiLog i).isAnalyticElement) h
  simpa only [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hψ.constantCoeff_eq), map_sub, map_sum,
    map_smul] using isAnalyticElement_subst_of_inDisc hH G hy M₀ M hψ _ (h i)

end disc

theorem map_nsmul_intCast {R : Type} [Ring R] (N : ℕ) (φ : Mx g ℤ) :
    (N • φ).map (Int.cast : ℤ → R) = N • φ.map (Int.cast : ℤ → R) :=
  map_nsmul (Int.castRingHom R).mapMatrix N φ

theorem map_deRham_nsmul (N : ℕ) :
    (deRham Φ y (N • φ)).map ι = (N : ℂ_[p]) • (deRham Φ y φ).map ι := by
  rw [deRham, map_nsmul_intCast, mul_smul_comm, smul_mul_assoc, Nat.cast_smul_eq_nsmul]
  exact map_nsmul ι.mapMatrix N _

end Conjugates
open Conjugates

theorem berthelotOgus_of (p : ℕ) [Fact p.Prime] (hM : ModelExists p) (hF : FormalMapExists p)
    (hH : Horizontal p) (hI : IntegralsIndependent p) : BerthelotOgus p := by
  intro K₀ n g Φ ι r z Z τ y y' γ φ φ' G₀ hs hy hy' halg hτ hγ hφ hφ' hcomm
  obtain ⟨l, -, hΦ⟩ := G₀.fam
  have G := G₀.of_inDisc hy
  have G' := G₀.of_inDisc hy'
  obtain ⟨F₀, U₀, M₀⟩ := hM _ _ _ Φ ι r z Z G₀
  obtain ⟨F, U, M⟩ := hM _ _ _ Φ ι r y Z G
  obtain ⟨F', U', M'⟩ := hM _ _ _ Φ ι r y' Z G'
  obtain ⟨N, hN, h⟩ := hF _ _ _ Φ ι r y Z G F U φ M ((Rational.hom_iff_isHom G.std hΦ hy.1 hy.1).2 hφ)
  obtain ⟨N', hN', h'⟩ := hF _ _ _ Φ ι r y' Z G' F' U' φ' M'
    ((Rational.hom_iff_isHom G.std hΦ hy'.1 hy'.1).2 hφ')
  obtain ⟨Q, ψ, hψ⟩ := h N'
  obtain ⟨Q', ψ', hψ'⟩ := h' N
  rw [mul_comm] at hψ
  obtain ⟨ρ, hρ, b⟩ := exists_boundedBy_sub G M G' M' hψ hψ' hγ
    (by simp only [map_nsmul_intCast, mul_smul_comm, smul_mul_assoc, hcomm]) hτ halg
  have aψ := isAnalyticElement_subst_of_inDisc hH G₀ hy M₀ M hψ
  have aψ' := isAnalyticElement_subst_of_inDisc hH G₀ hy' M₀ M' hψ'
  have aδ (a) : IsAnalyticElement U₀ (ψ' a - ψ a) := by
    have hX := (M₀.isRegularSeries_X G₀ a).isAnalyticElement
    simpa only [subst_X (hasSubst_of_constantCoeff_zero hψ.constantCoeff_eq),
      subst_X (hasSubst_of_constantCoeff_zero hψ'.constantCoeff_eq)] using (aψ' _ hX).sub (aψ _ hX)
  have unique {A A'} (t : IsTransform U₀ F₀.quasiLog (fun i => subst ψ (F₀.quasiLog i)) A)
      (t' : IsTransform U₀ F₀.quasiLog (fun i => subst ψ' (F₀.quasiLog i)) A') : A = A' := by
    refine funext fun i => sub_eq_zero.1 (eq_zero_of_isAnalyticElement hI G₀ M₀ ?_)
    convert ((t' i).sub (t i)).sub (isAnalyticElement_subst_sub_subst (fun i => ⟨1, M₀.boundedBy i⟩)
      M₀.isRegular_ratio (M₀.isRegular_quasiLog i) hψ.constantCoeff_eq hψ'.constantCoeff_eq hρ
      hψ.integral b aδ aψ) using 1
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    ring
  have e := unique (isTransform_subst hH G₀ hy M₀ M hs hψ) (isTransform_subst hH G₀ hy' M₀ M' hs hψ')
  have u := isUnit_det_transport hH G₀ hy M₀ M hs
  have u' := isUnit_det_transport hH G₀ hy' M₀ M' hs
  rw [frame]
  generalize LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y y) = J at e u ⊢
  generalize LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y y') = J' at e u' ⊢
  simp only [map_deRham_nsmul, mul_smul_comm, smul_mul_assoc] at e
  rw [smul_right_inj (Nat.cast_ne_zero.2 (mul_ne_zero hN hN'))] at e
  have key : ι.mapMatrix.symm (J' * J⁻¹) * deRham Φ y φ = deRham Φ y' φ' * ι.mapMatrix.symm (J' * J⁻¹) := by
    apply ι.mapMatrix.injective
    simp only [map_mul ι.mapMatrix, RingEquiv.apply_symm_apply]
    simpa [mul_assoc, mul_nonsing_inv _ u, mul_nonsing_inv_cancel_left _ _ u'] using
      congrArg (J' * · * J⁻¹) e
  rw [mul_assoc, ← nonsing_inv_mul_cancel_right _ (Φ.per y * _) (per_det hΦ hy.1).isUnit, ← deRham,
    ← mul_assoc, ← mul_assoc]
  exact congrArg (· * Φ.per y) key

end MainClauses.AnabelianReciprocity.ProP.Comparison
