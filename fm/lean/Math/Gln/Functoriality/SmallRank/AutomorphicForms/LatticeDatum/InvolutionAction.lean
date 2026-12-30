import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.SpectralComparison
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ConjugateDual
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.SameWeight
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AutomorphicRepresentationsGL (GA Cusp coE jC)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum UnitaryBaseChange.CuspidalSubspaceClosure
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.MatrixAlgebraLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
def ClTriv (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop := ∀ Pi : Cusp E (Fin (n + 1)), Pi.Unitary → IsConjugateSelfDual₂ Pi → Triv (Real.log 2) Pi
def ClTh : Prop := SimpleTraceFormula.CuspidalModelComparison → ∀ I₀, IsCompositionOperator d.g.𝒩 d.g.hD d.g.θ I₀ → ∀ Pi, Triv (Real.log 2) Pi →
  ((∀ z ∈ d.Zs Pi, I₀ z ∈ d.Zs Pi) ↔ IsConjugateSelfDual₂ Pi)
def ClInf : Prop := SimpleTraceFormula.CuspidalModelComparison → SimpleTraceFormula.UnitaryComponentDeterminesModule → RankinSelbergTheory.ArchimedeanComponentProperty → ∀ Pi, Triv (Real.log 2) Pi → ∀ X : SymplecticTransfer.URep (A0 E n).ArchimedeanGLProduct, IsArchComponent d.g X (d.Zs Pi) → ∀ j Y, OccursAlongFactor₂ X j Y →
  ∀ u₀ ≠ 0, ∀ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → Pi.inf ((A0 E n).φ j) = AutomorphicRepresentationsGL.pz φ ∧
    Pi.inf (ComplexEmbedding.conjugate ((A0 E n).φ j)) = AutomorphicRepresentationsGL.antiholomorphicExponents φ ∧ ∀ p ∈ φ, |p.2.re| < 1 / 2
def LanglandsParameterOccurrence : Prop := SimpleTraceFormula.CuspidalModelComparison → SimpleTraceFormula.UnitaryComponentDeterminesModule → ∀ Pi, Triv (Real.log 2) Pi → ∀ X : SymplecticTransfer.URep (A0 E n).ArchimedeanGLProduct, IsArchComponent d.g X (d.Zs Pi) → ∀ j, ∃ Y, OccursAlongFactor₂ X j Y ∧
  ∃ u₀, u₀ ≠ 0 ∧ ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ
def ClSame : Prop := SimpleTraceFormula.CuspidalModelComparison → SimpleTraceFormula.UnitaryComponentDeterminesModule → RankinSelbergTheory.H2 → Wt.W5 → ∀ Pi Pi' (a : (E →+* ℂ) → Fin (n + 1) → ℤ), Triv (Real.log 2) Pi → Triv (Real.log 2) Pi' → Pi.Wt a →
  Pi'.Wt a → ∀ X, IsArchComponent d.g X (d.Zs Pi) → IsArchComponent d.g X (d.Zs Pi')
theorem clTriv : ClTriv E n := fun Pi _ h =>
  ⟨0, UnitaryBaseChange.ConjugateCoefficientVector.centralExponent_zero_of_isConjugateSelfDual h, by simp⟩
theorem clTh : ClTh d := fun b I₀ hI Pi hT => by
  have := d.hS.lgA; have := d.cnt; have := d.uh
  refine (LatticeDatumTwistedDual.th_iff (d.hD d.μ) b (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos (sg E) _ (fun x => adelicInvolution_apply x) hI hT).trans ?_
  refine ⟨fun e => ?_, fun e => ?_⟩
  · show Pi.cj (sg E) = Pi.dual
    rw [← LatticeDatumTwistedDual.cuspConj_cuspConj Pi.dual (sg E) (fun a => IsCMField.complexConj_apply_apply _ a), e]
  · have e' : Pi.cj (sg E) = Pi.dual := e
    rw [← e']
    exact LatticeDatumTwistedDual.cuspConj_cuspConj Pi (sg E) (fun a => IsCMField.complexConj_apply_apply _ a)
theorem placeIndex_ne {j : (A0 E n).I} {w : AutomorphicRepresentationsGL.CP E} (e : w ≠ wI (A0 E n) j) : ix (A0 E n) w ≠ j := fun h => e (by rw [← h, archPlace_archIndex])
theorem archEmbedding_single (j : (A0 E n).I) (h : GL (Fin (n + 1)) ℂ) :
    d.g.j1 (singleTerm₂ j h) = jC (wI (A0 E n) j) (sw (A0 E n) j (((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ * h * (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)) := by
  refine Prod.ext (Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (funext fun w => ?_)) (map_one (e0 E (n + 1)))
  show sw (A0 E n) (ix (A0 E n) w) (((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) (ix (A0 E n) w))⁻¹ * (singleTerm₂ j h) (ix (A0 E n) w) * (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) (ix (A0 E n) w)) =
    (Pi.mulSingle (wI (A0 E n) j) (sw (A0 E n) j (((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ * h * (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)) : AutomorphicRepresentationsGL.CP E → _) w
  by_cases e : w = wI (A0 E n) j
  · subst e
    rw [archIndex_archPlace, Pi.mulSingle_eq_same]
    simp [singleTerm₂]
  · rw [Pi.mulSingle_eq_of_ne e]
    simp [singleTerm₂, Pi.mulSingle_eq_of_ne (placeIndex_ne e)]
theorem dec_j1 (h : GA E (Fin (n + 1))) : ∃ g c, (∀ a, c * d.g.j1 a = d.g.j1 a * c) ∧ h = c * d.g.j1 g := by
  refine ⟨eI (A0 E n) (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) h.1, (1, h.2), fun a => ?_, ?_⟩
  · have e : ∀ a, d.g.j1 a = ((eI (A0 E n) (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ)).symm a, 1) := fun a => Prod.ext rfl (map_one (e0 E (n + 1)))
    rw [e]; simp
  · have e : d.g.j1 (eI (A0 E n) (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) h.1) = (h.1, 1) := Prod.ext ((eI (A0 E n) (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ)).symm_apply_apply h.1) (map_one (e0 E (n + 1)))
    rw [e]; simp
section tw
variable {π : UnitaryContinuousRep (GA E (Fin (n + 1)))} {Y : SymplecticTransfer.URep (GL (Fin (n + 1)) ℂ)} (j : (A0 E n).I)
theorem tw1 {T} (hT : T ∈ BoundedIntertwiners Y π ((show _ →* GA E (Fin (n + 1)) from d.g.j1).comp (singleTerm₂ j))) :
    T ∘L (ur Y).L ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) ∈ BoundedIntertwiners Y π ((jC (wI (A0 E n) j)).comp (sw (A0 E n) j)) := fun g u => by
  have := hT ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j * g * ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹) (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) u)
  show T (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) (Y.ρ g u)) = π.ρ (jC (wI (A0 E n) j) (sw (A0 E n) j g)) (T (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) u))
  have e1 : Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j * g * ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹) (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) u) = Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) (Y.ρ g u) := by
    rw [← (ur Y).mul, ← (ur Y).mul]
    simp
  have e2 : (show _ →* GA E (Fin (n + 1)) from d.g.j1).comp (singleTerm₂ j) ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j * g * ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹) = jC (wI (A0 E n) j) (sw (A0 E n) j g) := by
    show d.g.j1 (singleTerm₂ j _) = _
    rw [archEmbedding_single]
    congr 2
    group
  rwa [e1, e2] at this
theorem tw2 {T} (hT : T ∈ BoundedIntertwiners Y π ((jC (wI (A0 E n) j)).comp (sw (A0 E n) j))) :
    T ∘L (ur Y).L ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ ∈ BoundedIntertwiners Y π ((show _ →* GA E (Fin (n + 1)) from d.g.j1).comp (singleTerm₂ j)) := fun g u => by
  have := hT (((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ * g * (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ u)
  show T (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ (Y.ρ g u)) = π.ρ (d.g.j1 (singleTerm₂ j g)) (T (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ u))
  have e1 : Y.ρ (((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ * g * (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ u) = Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ (Y.ρ g u) := by
    rw [← (ur Y).mul, ← (ur Y).mul]
    simp [mul_assoc]
  rw [archEmbedding_single]
  rwa [e1] at this
end tw
theorem exists_cuspComponent_exponent_zero (hB : SimpleTraceFormula.CuspidalModelComparison) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi) (X : SymplecticTransfer.URep (A0 E n).ArchimedeanGLProduct)
    (o : IsArchComponent d.g X (d.Zs Pi)) : ∃ D : LocalHarmonicAnalysis.NumberFieldFlath.Dat Pi, D.s = 0 ∧ BoundedIntertwiners X (ur D.E) d.g.j1 ≠ ⊥ := by
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have B := hB E (n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  have h : SymplecticTransfer.CuspRep (Gam E (n + 1) (Real.log 2)) (AdelicUnipotentRadicals E (n + 1)) d.μ d.D Pi.1 := (B.1 Pi.1).2 ⟨Pi, rfl, t⟩
  have hΓ := d.hS.disc (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  have hf := (d.hS.fd (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD d.μ)
  have hs := CuspidalSpectrum.smoother d.hS (d.secondHypothesis E _ _ d.μ d.D (d.hD _) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos)
  obtain ⟨T, hT, T0, hz⟩ := o
  exact ⟨cuspClosureDatum h (d.hD d.μ) hΓ hf hs, rfl, hom_back h (d.hD d.μ) hΓ X d.g.j1 hT T0 hz⟩
end UnitaryTraceFormula.MatrixAlgebraLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AutomorphicRepresentationsGL (GA Cusp coE jC)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum UnitaryBaseChange.CuspidalSubspaceClosure
open UnitaryTraceComparison UnitaryTraceComparison.Arc SymplecticTransfer LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap LocalHarmonicAnalysis.Lr UnitaryBaseChange.ConjugateCoefficientVector
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.MatrixAlgebraLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem z_of (I : T.LocInf) {Pi : Cusp E (Fin (n + 1))} {π : UnitaryContinuousRep (GA E (Fin (n + 1)))} (j : (A0 E n).I)
    {Y : URep (GL (Fin (n + 1)) ℂ)} {a : Y.E} (a0 : a ≠ 0) (y : BoundedIntertwiners Y π (jC (wI (A0 E n) j)) ≠ ⊥)
    (m : Maps (jC (wI (A0 E n) j)) (MatrixCoefficientModule Y a) Pi.1) :
    ∃ (Q : URep (GL (Fin (n + 1)) ℂ)) (z : Q.E), z ≠ 0 ∧ BoundedIntertwiners Q π ((jC (wI (A0 E n) j)).comp (UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E n) j)) ≠ ⊥ ∧
      HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Q z) (swp ((A0 E n).φ j) (wI (A0 E n) j) (Pi.parC (wI (A0 E n) j))) ∧
      ∀ φ, HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Q z) φ → φ = swp ((A0 E n).φ j) (wI (A0 E n) j) (Pi.parC (wI (A0 E n) j)) := by
  have c1 : Ch (1 : GL (Fin (n + 1)) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  have P := fun φ => parC_iff_eq_of_irrGK_maps I (π := Pi) (w := wI (A0 E n) j) ⟨irrGK_range_coefficient Y c1 a0, m⟩ φ
  have cs : Function.Surjective (Loc.cjG : GL (Fin (n + 1)) ℂ → GL (Fin (n + 1)) ℂ) := fun g => ⟨_, Loc.conjGL_conjGL₃ g⟩
  by_cases c : (A0 E n).φ j = coE (wI (A0 E n) j)
  · rw [swp, if_pos c]
    have e : UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E n) j (N := n + 1) = MonoidHom.id _ := by rw [UnitaryBaseChange.MatrixLatticeDatum.sw, if_pos c]
    refine ⟨Y, a, a0, ?_, (P _).2 rfl, fun φ h => (P φ).1 h⟩
    rwa [e, MonoidHom.comp_id]
  · rw [swp, if_neg c]
    have e : UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E n) j (N := n + 1) = UnitaryBaseChange.MatrixLatticeDatum.cj := by rw [UnitaryBaseChange.MatrixLatticeDatum.sw, if_neg c]
    obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 y
    refine ⟨complexConjugateRep Y, a, a0, (Submodule.ne_bot_iff _).2 ⟨T, fun g u => ?_, T0⟩, ?_, fun φ h => ?_⟩
    · rw [e]; exact hT (Loc.cjG g) u
    · exact Loc.complexParameter_conj (j := MonoidHom.id _) (j' := MonoidHom.id _) Loc.cjG cs (fun _ => rfl)
        (fun f hf => comp_cjG_mem_UM_twc Y a hf) ((P _).2 rfl)
    · have := (P _).1 (Loc.complexParameter_conj (j := MonoidHom.id _) (j' := MonoidHom.id _) Loc.cjG cs (fun _ => rfl)
        (fun f hf => comp_cjG_mem_UM_of_twc Y a hf) h)
      rw [← this, Multiset.map_map]
      simp
theorem fam (hB : SimpleTraceFormula.CuspidalModelComparison) (I : T.LocInf) (Pi : Cusp E (Fin (n + 1))) (t : Triv (Real.log 2) Pi) (X : URep (A0 E n).ArchimedeanGLProduct)
    (o : IsArchComponent d.g X (d.Zs Pi)) (j : (A0 E n).I) :
    ∃ (Q : URep (GL (Fin (n + 1)) ℂ)) (z : Q.E), z ≠ 0 ∧ BoundedIntertwiners Q (ur X) (singleTerm₂ j) ≠ ⊥ ∧
      HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Q z) (swp ((A0 E n).φ j) (wI (A0 E n) j) (Pi.parC (wI (A0 E n) j))) ∧
      ∀ φ, HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Q z) φ → φ = swp ((A0 E n).φ j) (wI (A0 E n) j) (Pi.parC (wI (A0 E n) j)) := by
  obtain ⟨D, s0, hX⟩ := exists_cuspComponent_exponent_zero d hB Pi t X o
  obtain ⟨Y, a, a0, y, m⟩ := loc_maps D s0 (wI (A0 E n) j)
  obtain ⟨Q, z, z0, q, P, U⟩ := z_of I j a0 y m
  refine ⟨Q, z, z0, ?_, P, U⟩
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 q
  refine UnitaryTraceComparison.Arc.down hX (dec_j1 d) (ι := singleTerm₂ j) ((Submodule.ne_bot_iff _).2 ⟨_, tw2 d j hT, fun e => T0 ?_⟩)
  refine ContinuousLinearMap.ext fun u => ?_
  have h0 : T (Q.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ (Q.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) u)) = 0 := DFunLike.congr_fun e (Q.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) u)
  have e2 : Q.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ (Q.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) u) = u := by
    rw [← (ur Q).mul]; simp
  rw [e2] at h0
  exact h0
theorem clOcc : LanglandsParameterOccurrence d := fun hB _ Pi t X o j => by
  obtain ⟨Q, z, z0, q, P, -⟩ := fam d hB LocalHarmonicAnalysis.locAll.2.1 Pi t X o j
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 q
  exact ⟨Q, ⟨T, hT, T0⟩, z, z0, _, by rw [UnitaryBaseChange.ConjugateCoefficientVector.kFiniteCoefficientSpan_eq]; exact P⟩
theorem exists_eq_commute_mul_single (i : (A0 E n).I) (h : (A0 E n).I → GL (Fin (n + 1)) ℂ) :
    ∃ g c, (∀ a, c * UnitaryBaseChange.singleTerm₂ i a = UnitaryBaseChange.singleTerm₂ i a * c) ∧ h = c * UnitaryBaseChange.singleTerm₂ i g := by
  refine ⟨h i, Function.update h i 1, fun a => funext fun k => ?_, funext fun k => ?_⟩
  · by_cases e : k = i
    · subst e; simp
    · simp [e]
  · by_cases e : k = i
    · subst e; simp
    · simp [e]
theorem clInf : ClInf d := fun hB _ MS Pi t X o j Y' hO u₀ u0 φ P => by
  have I : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have un : Pi.Unitary := (hB E (n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos).2.1 Pi t
  obtain ⟨Q, z, z0, q, Pq, U⟩ := fam d hB I Pi t X o j
  have c1 : Ch (1 : GL (Fin (n + 1)) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  obtain ⟨T, hT, T0⟩ := hO
  have hY : BoundedIntertwiners Y' (ur X) (UnitaryBaseChange.singleTerm₂ j) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨T, hT, T0⟩
  have h1 : BoundedIntertwiners Q (ur Y') (MonoidHom.id _) ≠ ⊥ := UnitaryTraceComparison.Arc.down hY (exists_eq_commute_mul_single j) (ι := MonoidHom.id _)
    (by rw [MonoidHom.comp_id]; exact q)
  rw [UnitaryBaseChange.ConjugateCoefficientVector.kFiniteCoefficientSpan_eq] at P
  have i1 := irrGK_range_coefficient Y' c1 u0
  have h2 := BadulescuRenardClassification.maps_symm (irrGK_range_coefficient Q c1 z0) i1 (maps_coefficientModule_of_equiv h1 z0 u0)
  obtain ⟨b, b1, b2, b3⟩ := P
  obtain rfl := U φ ⟨b, b1, b2, AutomorphicRepresentationsGL.Loc.maps_comp i1 b3 h2⟩
  obtain ⟨e1, e2⟩ := infinityType_eq_of_mk_eq Pi ((A0 E n).φ j) (wI (A0 E n) j) rfl
  exact ⟨e1, e2, forall_mem_swp_snd (P := fun c => |c.re| < 1 / 2)
    ((MS E (n + 1) Pi (Nat.succ_pos _) un).2 (wI (A0 E n) j) _ ((((I E (n + 1) Pi).2 (wI (A0 E n) j)).1 _).2 rfl))⟩
omit d in
theorem lGrp_standardMatrixAlgebra_finiteAdelic : HasCompactOpenSubgroupBasis (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := fun U hU => by
  have hc : Continuous (e0 E (n + 1)).symm := (e0 E (n + 1)).symm.continuous
  have h1 : ((e0 E (n + 1)).symm ⁻¹' U) ∈ 𝓝 (1 : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨J, Jo, Jc, JU⟩ := LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles _ h1
  refine ⟨J.comap (e0 E (n + 1)).toMulEquiv.toMonoidHom, Jo.preimage (e0 E (n + 1)).continuous, ?_, fun x hx => ?_⟩
  · have : ((J.comap (e0 E (n + 1)).toMulEquiv.toMonoidHom : Subgroup _) : Set (UnitaryBaseChange.FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) = (e0 E (n + 1)).symm '' (J : Set _) := by
      ext x
      constructor
      · intro hx
        exact ⟨(e0 E (n + 1)) x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        show (e0 E (n + 1)) ((e0 E (n + 1)).symm y) ∈ J
        simpa using hy
    rw [this]
    exact Jc.image hc
  · have := JU (show (e0 E (n + 1)) x ∈ (J : Set _) from hx)
    simpa using this
theorem lc_of {Pi : Cusp E (Fin (n + 1))} {X : URep (A0 E n).ArchimedeanGLProduct} (o : IsArchComponent d.g X (d.Zs Pi)) {j : (A0 E n).I}
    {Y : URep (GL (Fin (n + 1)) ℂ)} (y : BoundedIntertwiners Y (ur X) (UnitaryBaseChange.singleTerm₂ j) ≠ ⊥) :
    ∃ T ∈ BoundedIntertwiners Y d.g.π ((jC (wI (A0 E n) j)).comp (UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E n) j)), T ≠ 0 ∧ ∀ u, T u ∈ d.Zs Pi := by
  obtain ⟨T₀, h₀, T0, hz⟩ := o
  obtain ⟨T₁, h₁, T1⟩ := (Submodule.ne_bot_iff _).1 y
  have inj : Function.Injective T₀ := by
    rcases X.irr (LinearMap.ker T₀.toLinearMap) (ContinuousLinearMap.isClosed_ker T₀) (fun g x hx => by
      have hx' : T₀ x = 0 := hx
      show T₀ (X.ρ g x) = 0
      rw [h₀ g x, hx', map_zero]) with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exact absurd (ContinuousLinearMap.ext fun u => (show T₀ u = 0 from (e ▸ Submodule.mem_top : u ∈ LinearMap.ker T₀.toLinearMap))) T0
  have hS : T₀ ∘L T₁ ∈ BoundedIntertwiners Y d.g.π ((show _ →* GA E (Fin (n + 1)) from d.g.j1).comp (UnitaryBaseChange.singleTerm₂ j)) := fun g u => by
    show T₀ (T₁ (Y.ρ g u)) = _
    rw [h₁ g u]
    exact h₀ _ _
  refine ⟨_, tw1 d j hS, fun e => T1 (ContinuousLinearMap.ext fun u => inj ?_), fun u => hz _⟩
  have e1 : T₀ (T₁ (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ u))) = 0 := DFunLike.congr_fun e (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ u)
  have e2 : Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j) (Y.ρ ((1 : (A0 E n).I → GL (Fin (n + 1)) ℂ) j)⁻¹ u) = u := by
    rw [← (ur Y).mul]; simp
  rw [e2] at e1
  rw [e1]
  exact (map_zero T₀).symm
theorem clSame : ClSame d := fun hB ARC H2 W5 Pi Pi' a t t' wt wt' X o => by
  have I : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have := d.lgH
  have := d.lgF
  have B := hB E (n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  have hZ' : d.g.π.IrrSub (d.Zs Pi') := (B.2.2.1 _).2 ⟨Pi', t', rfl⟩
  obtain ⟨X', o'⟩ := UnitaryBaseChange.FlathDecompositionLemmas.exX d.g (lGrp_standardMatrixAlgebra_finiteAdelic) hZ'
  choose Q z z0 q p1 p2 using fam d hB I Pi t X o
  choose Q' z' z0' q' p1' p2' using fam d hB I Pi' t' X' o'
  have u : ∀ j, UEq (Q j) (Q' j) := fun j => by
    have h := lc_of d o (q j)
    have h' := lc_of d o' (q' j)
    have κ : UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E n) j (N := n + 1) = MonoidHom.id _ ∨ UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E n) j (N := n + 1) = Matrix.GeneralLinearGroup.map (starRingEnd ℂ) := by
      unfold UnitaryBaseChange.MatrixLatticeDatum.sw
      split_ifs
      · exact .inl rfl
      · exact .inr rfl
    exact W5 ARC H2 E (n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos inferInstance (Q j) (Q' j) Pi Pi'
      (wI (A0 E n) j) (UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E n) j) a t t' (B.2.1 Pi t) (B.2.1 Pi' t') κ wt wt' h h'
  have e := unitaryEquiv_of_forall_factor_hom_ne_bot (MonoidHom.id (A0 E n).ArchimedeanGLProduct) Function.surjective_id Q X X' (fun j => q j) fun j => hom_ne_bot_of_unitaryEquiv (u j) (q' j)
  exact isArchComponent_congr_ueq e o'
end UnitaryTraceFormula.MatrixAlgebraLatticeDatum
end
end
