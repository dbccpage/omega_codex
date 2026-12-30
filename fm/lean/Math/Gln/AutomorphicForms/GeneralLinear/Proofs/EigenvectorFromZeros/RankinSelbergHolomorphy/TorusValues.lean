import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZeroPaddedExponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃

theorem padZero_eq_snoc_zero {J : ℕ} (lam : Fin (J + 1) → ℤ) : padWithZeros (J + 1 + 1) lam = (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; unfold padWithZeros; rw [dif_neg (by simp)]
  · rw [Fin.snoc_castSucc]; unfold padWithZeros; rw [dif_pos (by simpa using j.2)]; rfl

theorem lastEntry_eq_apply_last₂ {R : Type} [CommRing R] {J : ℕ} (z : Fin (J + 1) → R) : lastEntry z = z (Fin.last J) := by
  unfold lastEntry
  rw [Finset.sum_eq_single (Fin.last J)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (Fin.ext (by simpa using h))
  · simp

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → ShintaniWhittakerFormula → TranslatedWhittakerTorusValue := by
  intro K hC hF k _ _ _ _ J c S a l F Θ aw u ϖ ws hϖ hu
  obtain ⟨w1, s, hs, s0, w2⟩ := wF K hC hF ws u hu ϖ hϖ
  refine ⟨s, hs, s0, fun g' hg' hgu => ?_⟩
  have C := K.cmp k (J + 1 + 1)
  have C' := K.cmp k (J + 1)
  have hX : ∀ h : G k (J + 1), uh h * g' ∈ CentreMirabolicLocus S := fun h => by
    refine ⟨?_, fun w hw => ?_⟩
    · rw [map_mul, archComponent_adelicBlockEmbed]; exact GeneralLinearForms.Proofs₂.LocalRayVector.centreMirabolic_mul (GeneralLinearForms.Proofs₂.LocalRayVector.centreMirabolic_blockEmbed K.mat _) hg'.1
    · rw [map_mul, localComponent_adelicBlockEmbed₂, hg'.2 w hw, mul_one]; exact GeneralLinearForms.Proofs₂.LocalRayVector.centreMirabolic_blockEmbed K.mat _
  have i1 : ∀ h, ∀ κ ∈ KO u (J + 1), RestrictedWhittakerTranslate c F g' (h * finitePlaceEmbedding u κ) = RestrictedWhittakerTranslate c F g' h := by
    intro h κ hκ
    unfold RestrictedWhittakerTranslate
    have e : uh (h * finitePlaceEmbedding u κ) * g' = uh h * g' * finitePlaceEmbedding u (up (J + 1).le_succ κ) := by
      refine C.ext _ _ ?_ fun w => ?_
      · simp only [map_mul, archComponent_adelicBlockEmbed, (C'.jF u κ).1, (C.jF u _).1, map_one, mul_one]
      · by_cases hw : w = u
        · subst hw; simp only [map_mul, localComponent_adelicBlockEmbed₂, (C'.jF w κ).2.1, (C.jF w _).2.1, hgu, mul_one]
        · simp only [map_mul, localComponent_adelicBlockEmbed₂, (C'.jF u κ).2.2 w hw, (C.jF u _).2.2 w hw, map_one, mul_one]
    rw [e, w1 _ (hX h) _ (blockEmbed_mem_maximalCompact u κ hκ)]
  refine ⟨i1, fun x lam h hh => ?_⟩
  obtain ⟨h0, e1, e2, -, e3, e4⟩ := split K u h
  set dl : GL (Fin (J + 1)) (u.adicCompletion k) := dg fun j => ϖ ^ lam j with hdl
  set z := (dl * gv u h).val *ᵥ x with hz
  have key : uh (finitePlaceEmbedding u dl * h) * (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) =
      finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) z) * (uh (h0 * finitePlaceEmbedding u (dl * gv u h)) * g') := by
    refine C.ext _ _ ?_ fun w => ?_
    · simp only [map_mul, archComponent_adelicBlockEmbed, (C'.jF u _).1, (C.jF u _).1, map_one, mul_one, one_mul, e3]
    · by_cases hw : w = u
      · subst hw
        simp only [map_mul, localComponent_adelicBlockEmbed₂, (C'.jF w _).2.1, (C.jF w _).2.1, hgu, mul_one, one_mul, e1, map_one]
        rw [← map_mul]
        exact ((K.mat _ (J + 1 + 1)).cj (J + 1) (J + 1).le_succ (dl * gv w h) x).1
      · simp only [map_mul, localComponent_adelicBlockEmbed₂, (C'.jF u _).2.2 w hw, (C.jF u _).2.2 w hw, map_one, mul_one, one_mul, e4 w hw]
  have r := whittakerRestriction_unramified_torus_value K u hu ϖ s w1 w2 g' hg' (by rw [hgu]; exact one_mem _) h0 e1 (gv u h) hh lam
  have hcol := (K.mat (u.adicCompletion k) (J + 1 + 1)).col (J + 1) z z
  have hU := GeneralLinearForms.Proofs₂.LocalZetaIntegral.unipotent_localEmbedding₂ (K.bas k) u hcol.1.1
  have hq : ((√(q u) : ℝ) : ℂ) ^ twoRhoPairing (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) ≠ 0 :=
    zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 (q_pos K u)).ne')
  have hl : lastEntry z = (ϖ ^ lam (Fin.last J) : (u.adicCompletion k)ˣ).val * ((gv u h).val *ᵥ x) (Fin.last J) := by
    rw [lastEntry_eq_apply_last₂, hz, Units.val_mul, ← Matrix.mulVec_mulVec]
    show ((diagonal fun j => (ϖ ^ lam j : (u.adicCompletion k)ˣ).val) *ᵥ _) _ = _
    rw [Matrix.mulVec_diagonal]
  show co c 0 F (uh (finitePlaceEmbedding u dl * h) * (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x))) = _
  rw [key, (hC k (J + 1 + 1) c F (J + 1 + 1) ws.cont ws.inv 0 (Nat.zero_le _)).2.2.1 _ _ (((K.mat (Ad k) (J + 1 + 1)).z0 _).2.2.1.1 hU.1),
    hU.2, hcol.2.2 0, if_pos ⟨by omega, by omega⟩, hl, mul_assoc]
  congr 1
  have r1 := r.1
  rw [padZero_eq_snoc_zero] at r1
  have r2 : RestrictedWhittakerTranslate c F g' h = RestrictedWhittakerTranslate c F g' h0 := by conv_lhs => rw [e2]; exact r.2
  rw [r2]
  show RestrictedWhittakerTranslate c F g' (h0 * finitePlaceEmbedding u (dl * gv u h)) = _
  rw [mul_right_comm, ← r1, mul_assoc, mul_inv_cancel₀ hq, mul_one]

end GeneralLinearForms.Proofs₂.ZeroPaddedExponents
