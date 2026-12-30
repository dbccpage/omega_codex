import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSplitting.LevelGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSplitting.IdempotentColumns
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.SpectralNorm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Basic

namespace AbsoluteGrothendieck.ConstantClassPlane.Lg
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.ConstantClassPlane.Rho AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.UniformSenBounds.Core AbsoluteGrothendieck.W71.Ti Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) {L : LeafData s.S}
  {Y : leafFunctionData s.S L} {n : ℕ} (hn : L.n0 ≤ n) {D : senModuleData s.S L Y}
  {C C' : Matrix (Fin D.R) (Fin D.R) s.S.PS} {N : leafBundle s.S L Y} {eqv : Fin N.B.n ≃ Fin (D.R + D.R)}

theorem norm_leafScale_eq_one_atEveryPrime : ‖firstGaussVariable₂AtEveryPrime s‖ = 1 := norm_gaussVariable_eq_one₃_atEveryPrime s _

theorem leafScale_ne_zero_atEveryPrime : firstGaussVariable₂AtEveryPrime s ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_leafScale_eq_one_atEveryPrime]; exact one_ne_zero)

open Classical in
include hn in
theorem exists_level_eigenvector_generators_atEveryPrime (H : Subgroup s.Γ) (bp : s.BaseProperties₂ H) (hRe : realizesInCoordinates D C C' N eqv)
    {T : Matrix (Fin D.R) (Fin D.R) (IteratedPowerSeries s.G.CC)} (hT : ∀ i j, rhoAtEveryPrime s n (Y.jt n (D.T i j)) = T i j)
    (XX : Finset s.G.CC) (E : s.G.CC → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) s.S.PS) (mx : s.G.CC → ℕ)
    (hLC : leafClassDecomposition N XX E mx) (yy : s.G.CC → s.G.CC) (hyy : ∀ x ∈ XX, yy x - x ∈ leafClassLattice s.S) (Cb : ℝ)
    (hb : ∀ x ∈ XX, ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
      vectorSpectralNorm s.S (firstCoordinates eqv (((E x (Y.rho n)).map (Y.jt n)).mulVec v)) ≤ Cb * vectorSpectralNorm s.S (firstCoordinates eqv v))
    (hsp : ∀ u ∈ s.S.A n ⊤, (s.pb H bp).sp n (rhoAtEveryPrime s n u) ≤ s.S.snorm u) (x : s.G.CC)
    (hx : (∀ x' ∈ XX, firstGaussVariable₂AtEveryPrime s * yy x' ≠ x) ∨ ∃ x1 ∈ XX, ∀ x' ∈ XX, (firstGaussVariable₂AtEveryPrime s * yy x' = x ↔ x' = x1)) :
    ∃ (N' : ℕ) (w : Fin N' → Fin D.R → IteratedPowerSeries s.G.CC) (xs : Fin N' → s.G.CC),
      (∀ j, xs j ∈ XX.image (fun x' => firstGaussVariable₂AtEveryPrime s * yy x') ∧ (∀ r, (s.pb H bp).A n ⊤ (w j r)) ∧ IsThetaEigenvector T (xs j) (w j)) ∧
      (∀ k : Fin D.R, ∃ f : Fin N' → IteratedPowerSeries s.G.CC, (∀ j, (s.pb H bp).A n ⊤ (f j)) ∧ ∀ r, T r k = ∑ j, f j * w j r) ∧
      ∀ k : Fin D.R, ∃ f : Fin N' → IteratedPowerSeries s.G.CC, (∀ j, (s.pb H bp).A n ⊤ (f j)) ∧
        (∀ r, (if r = k then (PowerSeries.X : IteratedPowerSeries s.G.CC) else 0) = ∑ j, f j * w j r) ∧
        ∀ r, (s.pb H bp).sp n (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j * w j r) ≤
          (max Cb 0 * ‖s.S.vr‖) * (p : ℝ) ^ n := by
  have hr := Y.rho_mem n
  obtain ⟨N', W, cl, hW, hgen⟩ := exists_eigensection_class_decomposition N XX E mx hLC yy hyy hr
  have hWm : ∀ j a, W j a ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) := fun j a => (hW j).2.1.1 a
  have hA : ∀ f ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n), (s.pb H bp).A n ⊤ (rhoAtEveryPrime s n (Y.jt n f)) :=
    fun f hf => (rho_A_atEveryPrime s H bp n).1 (Y.levelRestriction_mem₂ n hn f hf)
  refine ⟨N', fun j i => rhoAtEveryPrime s n (Y.jt n (W j (eqv.symm (Fin.castAdd D.R i)))), fun j => firstGaussVariable₂AtEveryPrime s * yy (cl j),
    fun j => ⟨Finset.mem_image_of_mem _ (hW j).1, fun r => hA _ (hWm _ _),
      isThetaEigenvector_planeRestriction_atEveryPrime s hn hRe hT (hW j).2.1 (hW j).2.2⟩, fun k => ?_, fun k => ?_⟩
  · obtain ⟨f, hf, hv, -⟩ := hgen _ (column_mem_idempotentBundleSections_atEveryPrime s N n (eqv.symm (Fin.castAdd D.R k)))
    refine ⟨fun j => rhoAtEveryPrime s n (Y.jt n (f j)), fun j => hA _ (hf j), fun r => ?_⟩
    rw [← planeRestriction_sum_smul₂_atEveryPrime s hn _ f W hf hWm, ← hv]
    beta_reduce
    rw [idempotent_apply_eq_senBlockIdempotent_atEveryPrime s hRe, senBlockIdempotent_castAdd_castAdd, hT]
  · have hc := column_mem_idempotentBundleSections_atEveryPrime s N n (eqv.symm (Fin.natAdd D.R k))
    obtain ⟨f, hf, hv, hE⟩ := hgen _ hc
    obtain ⟨Sb, hSb⟩ := (s.pb H bp).A_ring n (F' := ⊤) le_top
    obtain ⟨hk1, hk2⟩ := twoVarTate_planeConst_and_gaussNorm ((s.pb H bp).r_pos n) ((s.pb H bp).ρ_pos n) (firstGaussVariable₂AtEveryPrime s)⁻¹
    have hkA := (s.pb H bp).A_T2 n (F' := ⊤) hk1 (fun _ _ => Subfield.mem_top _)
    refine ⟨fun j => kC (firstGaussVariable₂AtEveryPrime s)⁻¹ * rhoAtEveryPrime s n (Y.jt n (f j)),
      fun j => (hSb _).1 (Sb.mul_mem ((hSb _).2 hkA) ((hSb _).2 (hA _ (hf j)))), fun r => ?_, fun r => ?_⟩
    · simp only [mul_assoc]
      rw [← Finset.mul_sum, ← planeRestriction_sum_smul₂_atEveryPrime s hn _ f W hf hWm, ← hv]
      beta_reduce
      rw [idempotent_apply_eq_senBlockIdempotent_atEveryPrime s hRe, senBlockIdempotent_castAdd_natAdd, Matrix.smul_apply, Matrix.one_apply]
      split_ifs
      · rw [smul_eq_mul, mul_one, planeRestriction_coordinate_eq_mul_X_atEveryPrime s Y hn, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (leafScale_ne_zero_atEveryPrime s), map_one, one_mul]
      · rw [smul_zero, polydisc_jt_zero Y hn, map_zero, mul_zero]
    · have hCb : 0 ≤ max Cb 0 := le_max_right _ _
      suffices h : ∀ g : IteratedPowerSeries s.G.CC, g = ∑ j ∈ Finset.univ.filter (fun j => firstGaussVariable₂AtEveryPrime s * yy (cl j) = x),
          kC (firstGaussVariable₂AtEveryPrime s)⁻¹ * rhoAtEveryPrime s n (Y.jt n (f j)) * rhoAtEveryPrime s n (Y.jt n (W j (eqv.symm (Fin.castAdd D.R r)))) →
          (s.pb H bp).sp n g ≤ (max Cb 0 * ‖s.S.vr‖) * (p : ℝ) ^ n from h _ rfl
      intro g hg
      rcases hx with hx | ⟨x1, hx1, hx⟩
      · rw [Finset.filter_eq_empty_iff.2 fun j _ => hx _ (hW j).1, Finset.sum_empty] at hg
        subst hg
        have h0 := (hSb 0).1 Sb.zero_mem
        refine ((s.pb H bp).levelSpectralNorm_le_levelNorm h0).trans ?_
        rw [((s.pb H bp).componentNorm_eq_zero_iff h0).2 rfl]
        positivity
      · have hE1 := (hLC.2.2.2.1 _ hr x1 hx1).1
        have hm : (E x1 (Y.rho n)).mulVec (fun a => N.B.e (Y.rho n) a (eqv.symm (Fin.natAdd D.R k)))
            (eqv.symm (Fin.castAdd D.R r)) ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) := by
          rw [Matrix.mulVec, dotProduct]
          exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hE1 _ j) (hc.1 j)
        rw [Finset.filter_congr fun j _ => hx _ (hW j).1] at hg
        simp only [mul_assoc] at hg
        rw [← Finset.mul_sum, ← planeRestriction_sum_smul₂_atEveryPrime s hn _ f W hf hWm, ← hE x1 hx1] at hg
        rw [hg, mul_assoc]
        have h1 := (s.pb H bp).spectralNorm_eq_and_mul hk1 (hA _ hm)
        have h2 : (s.pb H bp).ga n (kC (firstGaussVariable₂AtEveryPrime s)⁻¹) = 1 := hk2.trans (by rw [norm_inv, norm_leafScale_eq_one_atEveryPrime, inv_one])
        refine (h1.2.trans ((congrArg (· * _) h2).trans (one_mul _))).le.trans ?_
        refine (hsp _ (Y.levelRestriction_mem₂ n hn _ hm)).trans ?_
        rw [polydisc_jt_mulVec Y hn _ _ hE1 hc.1]
        refine (le_ciSup (f := fun i => s.S.snorm (firstCoordinates eqv (((E x1 (Y.rho n)).map (Y.jt n)).mulVec
          fun a => Y.jt n (N.B.e (Y.rho n) a (eqv.symm (Fin.natAdd D.R k)))) i)) (Finite.bddAbove_range _) r).trans ?_
        refine (hb x1 hx1 _ (mem_subbundleTowerSections_of_mem_atEveryPrime s hn hc)).trans ?_
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (anorm_nonneg _ _)).trans
          (mul_le_mul_of_nonneg_left (vectorSpectralNorm_idempotent_column_le_atEveryPrime s hn hRe k) hCb)

end

end AbsoluteGrothendieck.ConstantClassPlane.Lg
