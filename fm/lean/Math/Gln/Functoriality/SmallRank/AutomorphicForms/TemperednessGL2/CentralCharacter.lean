import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NormCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum
open TotallyRealFunctoriality.Ba (InducedArchimedeanData ArchimedeanContinuousParameter ArchimedeanDiscreteParameter qj pj)
section one
variable {k : Fld} [NumberField k]
theorem split_id (x : (RP k → ℝˣ) × (CP k → ℂˣ)) :
    ((x, 1) : IdeleGroup₃ k) = (∏ w, iR w (x.1 w)) * ∏ w, iC w (x.2 w) := by
  have a := map_prod ((MonoidHom.inl ((RP k → ℝˣ) × (CP k → ℂˣ)) (FiniteAdeles₄ k)ˣ).comp
    (MonoidHom.inl (RP k → ℝˣ) (CP k → ℂˣ))) (fun w => Pi.mulSingle w (x.1 w)) Finset.univ
  have b := map_prod ((MonoidHom.inl ((RP k → ℝˣ) × (CP k → ℂˣ)) (FiniteAdeles₄ k)ˣ).comp
    (MonoidHom.inr (RP k → ℝˣ) (CP k → ℂˣ))) (fun w => Pi.mulSingle w (x.2 w)) Finset.univ
  rw [Finset.univ_prod_mulSingle] at a b
  have a' : (∏ w, iR w (x.1 w)) = ((x.1, 1), 1) := a.symm
  have b' : (∏ w, iC w (x.2 w)) = ((1, x.2), 1) := b.symm
  rw [a', b']
  simp

theorem hi_iff (χ : Hecke k) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) : HasInfinityType₄ χ q p ↔ ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q.1 p.1 q.2 p.2 := by
  constructor
  · rintro ⟨hR, hC⟩ x
    rw [split_id, map_mul, map_prod, map_prod, Units.val_mul, Units.coe_prod, Units.coe_prod]
    congr 1
    · exact Finset.prod_congr rfl fun w _ => hR w (x.1 w)
    · exact Finset.prod_congr rfl fun w _ => hC w (x.2 w)
  · intro h
    exact ⟨fun w x => ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.re_eq h w x, fun w x => ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.co_eq h w x⟩
end one
section two
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
theorem weight_eq_embeddingCases (q : ArchimedeanDiscreteParameter k) (φ : k →+* ℂ) : (if c : (InfinitePlace.mk φ).IsComplex then
    (if φ = (InfinitePlace.mk φ).embedding then q.2 ⟨_, c⟩ else -q.2 ⟨_, c⟩) else 0) =
    embeddingCases (fun _ => (0 : ℤ)) (fun v => q.2 v) (fun v => -q.2 v) φ := by
  rcases emb_tri φ with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [embeddingCases_real]
    simp only [InfinitePlace.mk_embedding]
    rw [dif_neg (InfinitePlace.not_isComplex_iff_isReal.2 v.2)]
  · rw [embeddingCases_complex]
    simp only [InfinitePlace.mk_embedding]
    rw [dif_pos v.2, if_pos trivial]
  · rw [embeddingCases_conj]
    simp only [mk_embeddingConj, InfinitePlace.mk_embedding]
    rw [dif_pos v.2, if_neg (embeddingConj_complex_ne v)]

theorem exponent_eq_embeddingCases (p : ArchimedeanContinuousParameter k) (φ : k →+* ℂ) : (if c : (InfinitePlace.mk φ).IsComplex then p.2 ⟨_, c⟩
    else p.1 ⟨_, InfinitePlace.not_isComplex_iff_isReal.1 c⟩) =
    embeddingCases (fun v => p.1 v) (fun v => p.2 v) (fun v => p.2 v) φ := by
  rcases emb_tri φ with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [embeddingCases_real]
    simp only [InfinitePlace.mk_embedding]
    rw [dif_neg (InfinitePlace.not_isComplex_iff_isReal.2 v.2)]
  · rw [embeddingCases_complex]
    simp only [InfinitePlace.mk_embedding]
    rw [dif_pos v.2]
  · rw [embeddingCases_conj]
    simp only [mk_embeddingConj, InfinitePlace.mk_embedding]
    rw [dif_pos v.2]

theorem baseChange_weight_eq (q : ArchimedeanDiscreteParameter k) (w : CP k') : upL h q w = UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters.bl h q w := weight_eq_embeddingCases q (φb h w)
theorem baseChangeComplexParameter_eq (p : ArchimedeanContinuousParameter k) (w : CP k') : baseChangeComplexParameter h p w = UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters.bz h p w := exponent_eq_embeddingCases p (φb h w)
end two
theorem nm : InfinityTypeNormComparison := by
  refine ⟨fun k _ χ q p => hi_iff χ q p, ?_⟩
  intro k k' _ _ s σ η C _ χ q p hi w x
  rw [baseChange_weight_eq, baseChangeComplexParameter_eq]
  exact UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters.heckeCharCompNorm_complex_component C.le ((hi_iff χ q p).1 hi) w x
section cen
variable {k : Fld} [NumberField k]
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem arch_re {π : Cusp k (Fin 2)} {ω : Hecke k} (hω : π.IsCC ω) {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {w : RP k}
    (hM : ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i)), IsGK P ∧ Maps (jR w) P π.1)
    (y : ℝˣ) : (ω.re w y : ℂ) = chR (e 0 + e 1) (u 0 + u 1) y := by
  obtain ⟨a, b⟩ := BaseChangeAndInduction.ThetaCharacterExistence.ccn (χ := fun i => chR (e i) (u i)) (realCharHom (e 0 + e 1) (u 0 + u 1)) (contDiffOn_realCharHom _ _) (fun y => by
      rw [Fin.prod_univ_two, realCharHom_apply]
      exact chR_mul _ _ _ _ y.ne_zero) ((Units.coeHom ℂ).comp (ω.re w)) (fun φ hφ z g => by
      rw [jR_scalar_eq_scA_detA, ← AutomorphicRepresentationsGL.adelicScalar_comm, hω φ hφ, hecke_det_realInclusion]; rfl) hM
  rw [← realCharHom_apply]
  rcases y.ne_zero.lt_or_gt with p | p
  · have := a (Real.log (-y)) (-y) (by rw [← Real.exp_eq_exp_ℝ, Real.exp_log (by simpa using p)]; simp)
    rw [show y = -1 * -y by simp, map_mul, Units.val_mul, Units.val_mul, map_mul, ← show _ = realCharHom _ _ ((-y : ℝˣ) : ℝ) from this,
      ← show _ = realCharHom _ _ ((-1 : ℝˣ) : ℝ) from b]
    rfl
  · exact a (Real.log y) y (by rw [← Real.exp_eq_exp_ℝ, Real.exp_log p])

theorem arch_co {π : Cusp k (Fin 2)} {ω : Hecke k} (hω : π.IsCC ω) {l : Fin 2 → ℤ} {z : Fin 2 → ℂ} {w : CP k}
    (hM : ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (l i) (z i)), IsGK P ∧ Maps (jC w) P π.1)
    (y : ℂˣ) : (ω.co w y : ℂ) = chC (l 0 + l 1) (z 0 + z 1) y := by
  obtain ⟨a, -⟩ := BaseChangeAndInduction.ThetaCharacterExistence.ccn (χ := fun i => chC (l i) (z i)) (complexCharHom (l 0 + l 1) (z 0 + z 1)) (contDiffOn_complexCharHom _ _) (fun y => by
      rw [Fin.prod_univ_two]
      exact chC_mul _ _ _ _ y.ne_zero) ((Units.coeHom ℂ).comp (ω.co w)) (fun φ hφ z g => by
      rw [jC_scalar_eq_scA_detA, ← AutomorphicRepresentationsGL.adelicScalar_comm, hω φ hφ, hecke_det_complexInclusion]; rfl) hM
  exact a (Complex.log y) y (by rw [← Complex.exp_eq_exp_ℂ, Complex.exp_log y.ne_zero])
end cen
theorem cen : Cen := by
  intro k _ π d hu hd
  obtain ⟨ω, hω⟩ := π.exists_cc
  have hU : UH ω := by
    obtain ⟨s, s0, hs⟩ := hu
    obtain ⟨φ, hφ, g, h0⟩ := π.exists_ne
    have h1 := hs φ hφ 1 g
    rw [hω φ hφ] at h1
    have h3 : (ω.χ (aI 1) : ℂ) = Complex.exp s := by
      have := mul_right_cancel₀ h0 h1
      simpa using this
    exact (Hecke.unitary_iff ω).1 (Hecke.unitary_of ω (by rw [h3, Complex.norm_exp]; simp [s0]))
  refine ⟨ω, hU, fun v => ?_, fun w x => arch_re hω (hd.1 w) x, fun w x => arch_co hω (hd.2 w) x⟩
  have L := LocalHarmonicAnalysis.locAll.1 k 2 π v
  exact cc_cl (x := ptV k v) L.1.1 (L.2.2.2.2.2.1 ω hω)
end GT.H
