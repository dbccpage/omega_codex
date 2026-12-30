import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.CuspidalClosure
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.ComponentAtInfinity
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ComplexPlaceComponent
open UnitaryTraceComparison UnitaryTraceComparison.Arc SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap LocalHarmonicAnalysis.Lr UnitaryBaseChange.ConjugateCoefficientVector
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem dec_w (w : CP K) {κ : GL (Fin n) ℂ →* GL (Fin n) ℂ} (hκ : Surjective κ) (h : AutomorphicRepresentationsGL.GA K (Fin n)) :
    ∃ g c, (∀ a, c * (jC w).comp κ a = (jC w).comp κ a * c) ∧ h = c * (jC w).comp κ g := by
  obtain ⟨g, hg⟩ := hκ (h.1.2 w)
  refine ⟨g, ((h.1.1, Function.update h.1.2 w 1), h.2), fun a => ?_, ?_⟩
  · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun u => ?_)) (by simp [jC])
    by_cases e : u = w
    · subst e; simp [jC]
    · simp [jC, e]
  · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun u => ?_)) (by simp [jC])
    by_cases e : u = w
    · subst e; simp [jC, hg]
    · simp [jC, e]
theorem comp_gen {E : URep (AutomorphicRepresentationsGL.GA K (Fin n))} {j : GL (Fin n) ℂ →* AutomorphicRepresentationsGL.GA K (Fin n)}
    (dec : ∀ h, ∃ g c, (∀ a, c * j a = j a * c) ∧ h = c * j g) {X A : URep (GL (Fin n) ℂ)}
    (hX : BoundedIntertwiners X (ur E) j ≠ ⊥) (hA : BoundedIntertwiners A (ur E) j ≠ ⊥) {a : A.E} (a0 : a ≠ 0) (m : Maps j (MatrixCoefficientModule A a) π.1)
    {u₀ : X.E} (u0 : u₀ ≠ 0) : ShintaniLocalBaseChange.Comp j π.1 (MatrixCoefficientModule X u₀) := by
  have c1 : Ch (1 : GL (Fin n) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  have h1 : BoundedIntertwiners A (ur X) (MonoidHom.id _) ≠ ⊥ := down hX dec (ι := MonoidHom.id _)
    (by rw [MonoidHom.comp_id]; exact hA)
  have iX := irrGK_range_coefficient X c1 u0
  have iA := irrGK_range_coefficient A c1 a0
  exact ⟨iX, AutomorphicRepresentationsGL.Loc.maps_comp iA (BadulescuRenardClassification.maps_symm iA iX (maps_coefficientModule_of_equiv h1 a0 u0)) m⟩
theorem comp_dat (D : Dat π) (s0 : D.s = 0) (w : CP K) {κ : GL (Fin n) ℂ →* GL (Fin n) ℂ}
    (hκ : κ = MonoidHom.id _ ∨ κ = GeneralLinearGroup.map (starRingEnd ℂ)) {X : URep (GL (Fin n) ℂ)}
    (hX : BoundedIntertwiners X (ur D.E) ((jC w).comp κ) ≠ ⊥) {u₀ : X.E} (u0 : u₀ ≠ 0) :
    ShintaniLocalBaseChange.Comp ((jC w).comp κ) π.1 (MatrixCoefficientModule X u₀) := by
  obtain ⟨A, a, a0, hA, m⟩ := loc_maps D s0 w
  rcases hκ with rfl | rfl
  · rw [MonoidHom.comp_id] at hX ⊢
    exact comp_gen (fun h => by simpa using dec_w w (κ := MonoidHom.id _) surjective_id h) hX hA a0 m u0
  · have cs : Surjective (Loc.cjG : GL (Fin n) ℂ → GL (Fin n) ℂ) := fun g => ⟨_, Loc.conjGL_conjGL₃ g⟩
    obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 hA
    refine comp_gen (A := complexConjugateRep A) (a := a) (dec_w w cs) hX
      ((Submodule.ne_bot_iff _).2 ⟨T, fun g u => hT (Loc.cjG g) u, T0⟩) a0 ?_ u0
    exact Loc.maps_aut Loc.cjG Loc.conjGL_conjGL₃ (fun _ => Loc.conjGL_mem_unitaryMaximalCompact) Loc.exists_conjGL_expG_eq (MonoidHom.id _) surjective_id
      (fun _ => rfl) (fun _ h => h) (fun f hf => comp_cjG_mem_UM_of_twc A a hf) (fun f hf => comp_cjG_mem_UM_twc A a hf) m
end UnitaryBaseChange.ComplexPlaceComponent
namespace UnitaryBaseChange
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange.ComplexPlaceComponent
theorem arc : SimpleTraceFormula.UnitaryComponentDeterminesModule := by
  intro K _ _ n c _ _ μ _ D hD hn hc X π w κ t hκ ho u₀ u0
  obtain ⟨T, hT, T0, hz⟩ := ho
  have S := SimpleTraceFormula.soft K n
  have B := SimpleTraceFormula.cuspidalModelComparison_holds K n c μ D hD hn hc
  have h : SymplecticTransfer.CuspRep (Gam K n c) (AdelicUnipotentRadicals K n) μ D π.1 := (B.1 π.1).2 ⟨π, rfl, t⟩
  have hΓ := S.disc hn c hc
  have hf := (S.fd hn c hc μ inferInstance).2 D hD
  have hs := SimpleTraceFormula.Arc.smoother SimpleTraceFormula.soft SimpleTraceFormula.smoothedCuspFormsBounded₂_holds hD hn hc
  have := comp_dat (UnitaryBaseChange.CuspidalSubspaceClosure.cuspClosureDatum h hD hΓ hf hs) rfl w hκ (UnitaryBaseChange.CuspidalSubspaceClosure.hom_back h hD hΓ X _ hT T0 hz) u0
  rw [← UnitaryBaseChange.ConjugateCoefficientVector.kFiniteCoefficientSpan_eq] at this
  exact this
end UnitaryBaseChange
