import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.Conclusion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.VisiblePoints


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_span_zero_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (v : Fin M.h → z.G.CC)
    (h0 : ∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 0 c → z.G.frm c v = 0) (h1 : ∀ j, z.G.frm (z.c j) v = 0) : v = 0 := by
  obtain ⟨act, c, up, U, hP, -, ⟨hHT, -⟩, hc, -⟩ := (((hC.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  have hu : ∀ l a, form (fun i => up l (Pi.single i 1)) a = up l (toV p a) := fun l a =>
    (Tp.continuous_addHom_toV_eq_sum _ (hHT.2.2.2.1 l) a).symm
  have hw : ∀ l, M.ClosedFormHasWeight 0 fun i => up l (Pi.single i 1) := fun l => by
    refine ⟨act.G, act.G_open, hP.1, ⟨?_, fun a b => ?_⟩, fun σ hσ u hu' => ?_⟩
    · simp only [hu]
      refine (hHT.2.2.2.1 l).comp (continuous_pi fun i => continuous_subtype_val.comp ?_)
      exact (hP.2.2.1 i).1.restrict
    · simp only [hu]
      rw [← map_add]
      congr 1
      funext i
      exact congrArg Subtype.val ((hP.2.2.1 i).2 a a.2 b b.2)
    · simp only [hu]
      rw [zpow_zero, Units.val_one, map_one, one_mul, ← hHT.2.2.2.2.2.2.1 σ hσ]
      congr 1
      funext i
      exact hP.2.2.2.2 σ hσ u u.2 i
  have h2 : v ᵥ* (linearFormMatrix c up).map z.G.io = 0 := by
    funext k
    rw [vecMul, dotProduct, Pi.zero_apply]
    induction k using Fin.addCases with
    | left j =>
      rw [← h1 j, GF.frm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (Pi.single i 1 : padicRationalSpace p M.h) = toV p (Pi.single i 1) := funext fun l => by
        by_cases h : l = i <;> simp [toV, h]
      rw [Matrix.map_apply, linearFormMatrix_left, e, hc, form, Finset.sum_eq_single i
        (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
      simp [mul_comm]
    | right l =>
      rw [← h0 _ (hw l), GF.frm]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.map_apply, linearFormMatrix_right, mul_comm]
  have h3 := congrArg (· ᵥ* (linearFormMatrixInv c up).map z.G.io) h2
  simp only [vecMul_vecMul, zero_vecMul] at h3
  rwa [← Matrix.map_mul, linearFormMatrix_mul_linearFormMatrixInv hHT, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at h3

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def lr_Pack_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (XX : Finset z.G.CC) : Prop :=
  ∃ (δ : ℕ) (U : Fin δ → Fin (M.d + 1) → z.G.CC) (MU : Fin δ → z.G.CC)
    (A B : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) (w : z.G.CC → Fin (M.d + 1) → z.G.CC),
    A * B = 1 ∧ B * A = 1 ∧ (∀ a, U a 0 = 1) ∧ Function.Injective U ∧ (∀ a, MU a ≠ 0) ∧
    (∀ a, ∑ l, z.G.θ l * lr_mv z.G.io B (U a) l = 0) ∧
    (∀ x ∈ XX, z.E x = 0 ∨ (w x ≠ 0 ∧ ∃ ρ : z.G.CC, ρ ≠ 0 ∧ ∀ j k, z.E x j k = ρ * w x j * w x k)) ∧
    (∀ a j k, lr_S XX (fun x => (z.m x : z.G.CC)) z.E w (lr_mv z.G.io B (U a)) j k =
      MU a * lr_mv z.G.io B (U a) j * lr_mv z.G.io B (U a) k) ∧
    (∀ v, v ≠ 0 → (∀ a (c : z.G.CC), v ≠ c • lr_mv z.G.io B (U a)) →
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w v = 0) ∧
    (∀ mm, MvPolynomial.coeff mm (∏ a, ∑ j, MvPolynomial.C (U a j) * MvPolynomial.X j) ∈
      IntermediateField.adjoin ℂ_[p] (Set.range z.G.θ)) ∧
    (∀ a, Algebra.trdeg ℂ_[p] (Rat p (U a)) ≤ 1) ∧
    ∀ a, ∃ H G V W : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ∀ a',
      (∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p],
        MvPolynomial.aeval (U a) P = 0 ↔ MvPolynomial.aeval (U a') P = 0) →
      ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
        MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W ∈ L →
        ∀ i, MU a' * U a' i = MvPolynomial.aeval (U a') H / MvPolynomial.aeval (U a') G *
          ∑ l, z.G.io (A i l) * (z.G.θ l)⁻¹ *
            D l (MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_last_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (XX : Finset z.G.CC) (w : z.G.CC → Fin (M.d + 1) → z.G.CC)
    {δ : ℕ} (U : Fin δ → Fin (M.d + 1) → z.G.CC) (MU : Fin δ → z.G.CC)
    (A B : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]) (hAB : A * B = 1) (hBA : B * A = 1)
    (hU0 : ∀ a, U a 0 = 1)
    (hvis : ∀ y, z.IsVisiblePoint₂ y ↔ y ≠ 0 ∧ ∃ (a : Fin δ) (la : z.G.CC), y = la • lr_mv z.G.io B (U a))
    (hfrm : ∀ XX', z.Reps XX' → ∀ y j k, z.G.frm (z.c j) (fun i => z.etaAt XX' y i k) =
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y j k)
    (h1 : ∀ a j k, lr_S XX (fun x => (z.m x : z.G.CC)) z.E w (lr_mv z.G.io B (U a)) j k =
      MU a * lr_mv z.G.io B (U a) j * lr_mv z.G.io B (U a) k)
    (hform : ∀ a, ∃ H G V W : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ∀ a',
      (∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p],
        MvPolynomial.aeval (U a) P = 0 ↔ MvPolynomial.aeval (U a') P = 0) →
      ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
        (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
        MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W ∈ L →
        ∀ i, MU a' * U a' i = MvPolynomial.aeval (U a') H / MvPolynomial.aeval (U a') G *
          ∑ l, z.G.io (A i l) * (z.G.θ l)⁻¹ *
            D l (MvPolynomial.aeval (U a') V / MvPolynomial.aeval (U a') W)) :
    ∀ y, z.IsVisiblePoint₂ y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → L0.Rat p y) (v : L0.Rat p y),
        ∀ (φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsVisiblePoint₂ y' →
        (∀ (j k : Fin (M.d + 1)) (r : L0.Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v) := by
  intro y hy XX' hXX'
  obtain ⟨hy0, a, la, hya⟩ := (hvis y).1 hy
  obtain ⟨H, G, V, W, hf⟩ := hform a
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hy0
  let r : Fin (M.d + 1) → L0.Rat p y := fun l => ⟨y l / y b, IntermediateField.subset_adjoin _ _ ⟨l, b, rfl⟩⟩
  let u : Fin (M.d + 1) → L0.Rat p y := fun i =>
    (∑ l, algebraMap ℂ_[p] _ (A i l) * r l) / ∑ l, algebraMap ℂ_[p] _ (A 0 l) * r l
  have hu : ∀ (ψ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC) (a' : Fin δ) (la' : z.G.CC),
      y' = la' • lr_mv z.G.io B (U a') → y' b ≠ 0 → (∀ l, ψ (r l) = y' l / y' b) → ∀ i, ψ (u i) = U a' i :=
    fun ψ y' a' la' e h0 hr i => by
      rw [lr_ratio z.G.io hAB (hU0 a') e h0 i]
      simp only [u, map_div₀, map_sum, map_mul, AlgHom.commutes, hr]
      rfl
  have hp : ∀ (ψ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (U' : Fin (M.d + 1) → z.G.CC), (∀ i, ψ (u i) = U' i) →
      ∀ P : MvPolynomial (Fin (M.d + 1)) ℂ_[p], ψ (aeval u P) = aeval U' P := fun ψ U' h P => by
    rw [← AlgHom.comp_apply, comp_aeval, funext h]
  refine ⟨fun j => (∑ m, algebraMap ℂ_[p] _ (B j m) * u m) * (aeval u H / aeval u G), aeval u V / aeval u W,
    fun φ y' hy' hφ L x0 F hL D hD hr j k => ?_⟩
  obtain ⟨hy0', a', la', hya'⟩ := (hvis y').1 hy'
  have hb' : y' b ≠ 0 := fun h => by
    have := hφ b b 1 (by rw [div_self hb]; rfl)
    rw [map_one, h, div_zero] at this
    exact one_ne_zero this
  have e1 := hu φ y' a' la' hya' hb' fun l => hφ l b _ rfl
  have e2 := hp φ _ e1
  have e3 := hp (L0.Rat p y).val _ (hu (L0.Rat p y).val y a la hya hb fun l => rfl)
  have e4 : φ (aeval u V / aeval u W) = aeval (U a') V / aeval (U a') W := by rw [map_div₀, e2, e2]
  have e5 := hf a' (fun P => by
    rw [← e2, ← e3, map_eq_zero φ, map_eq_zero (L0.Rat p y).val])
    L x0 F hL D hD (e4 ▸ hr _)
  have hθ : z.G.θ k ≠ 0 := fun h => by
    have := z.G.gauss (MvPolynomial.X k)
    rw [eval₂_X, mvPolynomialGaussNorm, support_X, Finset.sup_singleton, coeff_X, h] at this
    simp at this
  have e6 : MU a' * lr_mv z.G.io B (U a') k = aeval (U a') H / aeval (U a') G *
      ((z.G.θ k)⁻¹ * D k (aeval (U a') V / aeval (U a') W)) := by
    rw [← congrFun (lr_mv_back z.G.io hBA fun l => (z.G.θ l)⁻¹ * D l (aeval (U a') V / aeval (U a') W)) k,
      lr_mv, lr_mv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_left_comm, e5, mul_left_comm, lr_mv]
    simp only [mul_assoc]
  rw [hfrm XX' hXX', hya', lr_S_smul _ _ _ _ _ _ (fun h => hy0' (by rw [hya', h, zero_smul])), h1, e4, map_mul,
    map_div₀, e2, e2, map_sum, mul_right_comm (MU a'), e6]
  simp only [map_mul, AlgHom.commutes, e1]
  change _ = lr_mv z.G.io B (U a') j * _ * _
  field_simp

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem abelConverse_conclusion_of_data_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (XX : Finset z.G.CC) (hXX : z.Reps XX)
    (hab : hasAbelConverseDataAtEveryPrime z XX) : lr_Pack_atEveryPrime z XX := by
  classical
  obtain ⟨K, _, _, _, _, iK, hdisc, hnorm, HH, _, _, _, _, D', jH, E, yv, ρ, N, x, hEmb, hjE, hdat⟩ := hab
  obtain ⟨-, h, hh, φ, hφc, hφκ, hφθ, hφD, HH', _, _, _, _, ψ, hψ, D'', hD'', Y, _, u, Mm, hyp, hg1, hg2,
    hpost⟩ := abAB_whole_thm K hdisc M.d HH D' XX (fun i => ((z.m i : ℕ) : K)) E yv ρ (Fin N) x hdat
  obtain ⟨hκ, hθ, -, hD⟩ := hEmb
  have hyp0 := hyp
  obtain ⟨hD1, hinj, hu0, hune, hMne, -, -, -, -, -, hθu⟩ := id hyp
  set j' : HH' →+* z.G.CC := jH.comp ψ.symm.toRingHom with hj'
  have hj'ψ : ∀ b, j' (ψ b) = jH b := fun b => by simp [j']
  have hdet : IsUnit h.det := (inverseCongruentOne_thm K (M.d + 1) h hh).1
  have hhinv : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h hdet
  have hinvh : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h hdet
  have hκ' : ∀ c, j' (extensionConstHom K M.d HH' c) = z.G.io (iK c) := by
    intro c
    have h1 : φ.symm (gaussCompletionConst K M.d c) = gaussCompletionConst K M.d c := by rw [RingEquiv.symm_apply_eq, hφκ]
    calc j' (extensionConstHom K M.d HH' c) = j' (algebraMap _ HH' (φ.symm (gaussCompletionConst K M.d c))) := by rw [h1]; rfl
      _ = jH (algebraMap _ HH (gaussCompletionConst K M.d c)) := by rw [← hψ, hj'ψ]
      _ = z.G.io (iK c) := hκ c
  have hθ' : ∀ a, j' (extensionVar K M.d HH' a) = ∑ l, z.G.io (iK (h⁻¹ l a)) * z.G.θ l := by
    intro a
    calc j' (extensionVar K M.d HH' a) = j' (algebraMap _ HH' (φ.symm (φ (gaussCompletionVar K M.d a)))) := by
          rw [RingEquiv.symm_apply_apply]; rfl
      _ = jH (algebraMap _ HH (φ (gaussCompletionVar K M.d a))) := by rw [← hψ, hj'ψ]
      _ = ∑ l, z.G.io (iK (h⁻¹ l a)) * z.G.θ l := by
          rw [hφθ, map_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, map_mul]
          exact congrArg₂ (· * ·) (hκ _) (hθ l)
  let A' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) z.G.CC := (h.map iK).map z.G.io
  let B' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) z.G.CC := (h⁻¹.map iK).map z.G.io
  have hAB : A' * B' = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hhinv, Matrix.map_one _ (map_zero iK) (map_one iK),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hBA : B' * A' = 1 := mul_eq_one_comm.1 hAB
  let w : z.G.CC → Fin (M.d + 1) → z.G.CC := fun x => if hx : x ∈ XX then (fun l => jH (yv ⟨x, hx⟩ l)) else 0
  have hw : ∀ i : XX, (fun a => j' (ψ (∑ l, extensionConstHom K M.d HH (h a l) * yv i l))) = A'.mulVec (w i) := fun i => by
    funext a
    simp only [hj'ψ, map_sum jH, map_mul, hκ, w, dif_pos i.2]
    rfl
  have hE : ∀ i : XX, (∃ a k, E i a k ≠ 0) ↔ z.E i ≠ 0 := fun i => by
    simp only [ne_eq, funext_iff, not_forall, ← hjE, Pi.zero_apply, map_eq_zero]
  have hw0 : ∀ i : XX, z.E i ≠ 0 → w i ≠ 0 := fun i hi h0 => by
    obtain ⟨a, k, h1⟩ := (hE i).2 hi
    refine ((hdat.2.1 i).resolve_left fun h2 => h1 (h2 a k)).2.2.1 (funext fun l => jH.injective ?_)
    simpa [w] using congrFun h0 l
  have hv0 : ∀ i : XX, z.E i ≠ 0 → (fun a => ψ (∑ l, extensionConstHom K M.d HH (h a l) * yv i l)) ≠ 0 := fun i hi h0 =>
    hw0 i hi (by
      rw [← Matrix.one_mulVec (w i), ← hBA, ← Matrix.mulVec_mulVec, ← hw]
      exact (congrArg B'.mulVec (funext fun a => by rw [congrFun h0 a]; exact map_zero _)).trans
        (Matrix.mulVec_zero _))
  have hT : ∀ v : Fin (M.d + 1) → HH', v ≠ 0 → ∀ a k, j' (∑ i, (if (∃ a k, E i a k ≠ 0) ∧
      areProportional (fun a => ψ (∑ l, extensionConstHom K M.d HH (h a l) * yv i l)) v
      then extensionConstHom K M.d HH' ((z.m i : ℕ) : K) * ψ (∑ a', ∑ k', extensionConstHom K M.d HH (h a a') *
        extensionConstHom K M.d HH (h k k') * E i a' k') else 0)) = ∑ a', ∑ k', A' a a' * A' k k' *
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w (B'.mulVec fun l => j' (v l)) a' k' := fun v hv a k => by
    rw [← lr_abs_T _ _ _ _ A' B' hBA hAB, lr_T, ← Finset.sum_coe_sort XX, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [apply_ite j', map_zero]
    refine if_congr ?_ ?_ rfl
    · rw [hE]
      exact and_congr_right fun hi => by rw [lr_prop_map j' _ _ (hv0 i hi) hv, hw]
    · simp only [map_mul, hj'ψ, map_sum jH, hκ, hjE, map_natCast]
      rfl
  have hwi : ∀ i : XX, w ↑i = fun l => jH (yv i l) := fun i => by simp [w, i.2]
  let e := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun a l => j' (u (e.symm a) l), fun a => j' (Mm (e.symm a)), h.map iK, h⁻¹.map iK,
    w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hhinv, Matrix.map_one _ (map_zero iK) (map_one iK)]
  · rw [← Matrix.map_mul, hinvh, Matrix.map_one _ (map_zero iK) (map_one iK)]
  · intro a
    simp only [hu0, map_one]
  · intro a a' hE
    have h2 : u (e.symm a) = u (e.symm a') := funext fun l => j'.injective (congrFun hE l)
    exact e.symm.injective (hinj h2)
  · intro a
    exact (map_ne_zero j').2 (hMne _)
  · intro a
    have h3 := congrArg j' (hθu (e.symm a))
    rw [map_sum, map_zero] at h3
    simp only [map_mul, hθ', lr_mv, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul] at h3 ⊢
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring).trans h3
  · intro x hx
    rcases hdat.2.1 ⟨x, hx⟩ with h0 | ⟨hρ, hEρ, hyv, -⟩
    · left
      funext a k
      rw [← hjE ⟨x, hx⟩ a k, h0, map_zero]
      rfl
    · right
      refine ⟨?_, jH (ρ ⟨x, hx⟩), (map_ne_zero jH).2 hρ, fun a k => ?_⟩
      · have hw1 := hwi ⟨x, hx⟩
        dsimp only at hw1
        rw [hw1]
        intro h0
        apply hyv
        funext l
        exact jH.injective (by simpa using congrFun h0 l)
      · have hw1 := hwi ⟨x, hx⟩
        dsimp only at hw1
        rw [← hjE ⟨x, hx⟩ a k, hEρ, hw1, map_mul, map_mul]
  · intro a j k
    refine (abs_unmat A' B' hBA _ (fun j k => j' (Mm (e.symm a)) * j' (u (e.symm a) j) * j' (u (e.symm a) k))
      (fun j k => (hT (u (e.symm a)) (fun h0 => hune _ 0 (congrFun h0 0)) j k).symm.trans
        (by rw [hg1, map_mul, map_mul])) j k).trans ?_
    simp only [lr_mv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [B', Matrix.map_apply]; ring
  · intro v hv hn
    by_contra h0
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
    obtain ⟨i, hi, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    obtain ⟨h2, c, hc⟩ : z.E i ≠ 0 ∧ ∃ c : z.G.CC, w i = c • v := by_contra fun h => h1 (if_neg h)
    have hc0 : c ≠ 0 := fun h => hw0 ⟨i, hi⟩ h2 (by rw [hc, h, zero_smul])
    have hb : B'.mulVec (A'.mulVec (w i)) = w i := by rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    refine hk (((abs_unmat A' B' hBA _ (fun _ _ => 0) (fun a k => ?_) a k)).trans (by simp))
    rw [← lr_S_smul _ _ _ _ _ c hc0, ← hc, ← hb, ← hw ⟨i, hi⟩, ← hT _ (hv0 ⟨i, hi⟩ h2), hg2 _ (hv0 ⟨i, hi⟩ h2), map_zero]
    intro y hy
    obtain ⟨c', hc'⟩ := (lr_prop_map j' _ _ (hv0 ⟨i, hi⟩ h2) fun h0 => hune _ 0 (congrFun h0 0)).1 hy
    refine hn (e y) (c⁻¹ * c') ?_
    rw [hw] at hc'
    simp only [e.symm_apply_apply]
    rw [mul_smul, eq_inv_smul_iff₀ hc0, ← hc, ← hb, hc', Matrix.mulVec_smul]
    rfl
  · exact fun mm => coeff_prod_linearForms_mem hdisc hyp iK j' hκ' _ (fun a => by
      rw [hθ']
      exact sum_mem fun l _ => mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)) e mm
  · exact fun a => lr_p11 hdisc hyp iK j' hκ' _
  · intro a
    obtain ⟨H, G, V, W, h12⟩ := aeval_relations_map_to_gaussField hdisc hyp iK j' hκ' (e.symm a)
    refine ⟨H, G, V, W, fun a' hs L x0 F hL D hDD hm i => ?_⟩
    obtain ⟨v, hv, h13⟩ := h12 (e.symm a') hs
    rw [h13, ← hv]
    congr 1
    refine (derivation_eq_sum_after_change_of_basis ψ jH D' (fun i l => extensionConstHom K M.d HH (h i l)) hD'' z.G.θ
      (gaussField_theta_algebraicIndependent z.G).linearIndependent.ne_zero D v (fun k => hD L x0 F hL D hDD k _ (by rw [← hv] at hm; exact hm)) i).trans ?_
    exact Finset.sum_congr rfl fun l _ => by rw [hκ]; rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr

end
