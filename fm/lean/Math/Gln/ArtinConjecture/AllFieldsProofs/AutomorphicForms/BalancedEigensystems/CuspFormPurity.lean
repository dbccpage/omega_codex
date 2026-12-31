import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.Statements
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.BalancedIsobaricExponent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.CochainParameters
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ A0 LatticeDatumChoices₃ loI)
open AutomorphicCohomology (GfN)
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.CuspFormPurity₂

section gen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem balancedWeight_congr {S : Finset (Pl E)} {c c' : Pl E → ℕ → ℂ} {w : ℝ}
    (h : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, c v j = c' v j) (b : ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w N c) : ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w N c' := by
  intro a ω ha hr hRA ev
  refine b a ω ha hr hRA ?_
  have offS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [ev, offS] with v hv hvS
  obtain ⟨hs, A, hA, hc, hB⟩ := hv
  exact ⟨hs, A, hA, fun j hj => (h v hvS j hj).trans (hc j hj), hB⟩

variable [IsTotallyComplex E]

theorem sat_of (hN : 0 < N) {L : Level ℂ (GLa E N)} {S : Finset (Pl E)} {T : Type}
    [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (hL : ArtinGalois.RCt.IsLevelOutsideGL L S)
    (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j)) {Pi : Cusp E (Fin N)}
    (hloc : ArtinGalois.RCt.LocEig a θ Pi) : ∀ v ∉ S, AutomorphicTensorProduct.SphI {AutomorphicTensorProduct.cf Pi hN} v ∧
      ∀ k ∈ Finset.Icc 1 N, θ (s v k) = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf Pi hN} v) := by
  intro v hv
  obtain ⟨y, y0, hfix, heig⟩ := hloc v
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (Pi.loc v).π k y = y := by
    intro k hk
    have m1 : localToAdelicGL v k ∈ L.K := by
      rw [hK]; exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J (by rw [hJ v hv]; exact hk)
    have m2 : localToAdelicGL v k ∈ prodGL J' := AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J' (by rw [hJ' v hv]; exact hk)
    rw [hfix k m1, hχ ⟨_, m1⟩ m2]
    simp
  have good : (Pi.loc v).Good := (LocalHarmonicAnalysis.locAll.1 E N Pi v).1.1
  have sph : (Pi.loc v).Sph := ⟨y, y0, hy⟩
  refine ⟨?_, fun k hk => ?_⟩
  · intro π hπ
    rw [Multiset.mem_singleton] at hπ
    subst hπ
    exact sph
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k)).Finite := (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E v N (UnitaryTraceFormula.tk v N k)).1
  have e1 := heig (s v k) (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k))
    (by rw [← AutomorphicCohomology.DoubleCosetOrbitIsotypic.dbl_map _ _ _ hf]; exact hs v hv k hk)
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf] at e1
  have Lc := (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E N v hN (Pi.loc v) good).2.2.2.2.2.2.2 sph
  have e2 := Lc.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) k (Finset.mem_Icc.1 hk).2
  have e3 : AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf Pi hN} v = AutomorphicTensorProduct.sat (Pi.loc v) := by simp [AutomorphicTensorProduct.satI]
  rw [e3]
  exact smul_left_injective ℂ y0 (e1.symm.trans e2)

theorem exp_of (hN : 0 < N) {S : Finset (Pl E)} {c : Pl E → ℕ → ℂ} {w : ℝ} {Pi' : Cusp E (Fin N)} (hu : Pi'.Unitary)
    (t : ℝ) (ra : (Pi'.twAbs (t : ℂ)).IsRegularAlgebraic)
    (hc : ∀ v ∉ S, AutomorphicTensorProduct.SphI {AutomorphicTensorProduct.cf (Pi'.twAbs (t : ℂ)) hN} v ∧
      ∀ k ∈ Finset.Icc 1 N, c v k = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf (Pi'.twAbs (t : ℂ)) hN} v))
    (bal : ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w N c) : (w - N + 1) / 2 = -t := by
  have hx : ((Pi'.twAbs (t : ℂ)).twAbs (((w - N + 1) / 2 : ℝ) : ℂ)).Unitary := by
    refine ArtinAllFieldsLemmas.BalancedIsobaricExponent.exp_eq TotallyRealModularity.ConjugateSelfDualTwist.gl (B := {AutomorphicTensorProduct.cf (Pi'.twAbs (t : ℂ)) hN}) (by simp [AutomorphicTensorProduct.rank]) hc bal
      (AutomorphicTensorProduct.cf (Pi'.twAbs (t : ℂ)) hN) (Multiset.mem_singleton_self _) ?_
    show ((Pi'.twAbs (t : ℂ)).twAbs (((N : ℂ) - N) / 2)).IsRegularAlgebraic
    rw [sub_self, zero_div, AutomorphicRepresentationsGL.twAbs_zero]
    exact ra
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨v, ⟨s0, s1⟩, s2⟩ := (((BaseChangeAndInduction.SupportCharacterSeparation.sph_ae TotallyRealModularity.ConjugateSelfDualTwist.gl Pi' hN).and (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae TotallyRealModularity.ConjugateSelfDualTwist.gl (Pi'.twAbs (t : ℂ)) hN)).and
    (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae TotallyRealModularity.ConjugateSelfDualTwist.gl ((Pi'.twAbs (t : ℂ)).twAbs (((w - N + 1) / 2 : ℝ) : ℂ)) hN)).exists
  have n2 := ArtinAllFieldsLemmas.BalancedIsobaricExponent.norm_prod TotallyRealModularity.ConjugateSelfDualTwist.gl _ hN hx s2
  rw [ArtinAllFieldsLemmas.BalancedIsobaricExponent.prod_abs TotallyRealModularity.ConjugateSelfDualTwist.gl _ hN _ s1 s2, ArtinAllFieldsLemmas.BalancedIsobaricExponent.prod_abs TotallyRealModularity.ConjugateSelfDualTwist.gl _ hN _ s0 s1, norm_mul,
    norm_mul, ArtinAllFieldsLemmas.BalancedIsobaricExponent.norm_prod TotallyRealModularity.ConjugateSelfDualTwist.gl _ hN hu s0, ArtinAllFieldsLemmas.BalancedIsobaricExponent.norm_residueCard_cpow,
    ArtinAllFieldsLemmas.BalancedIsobaricExponent.norm_residueCard_cpow, one_mul, ← Real.rpow_add (SymplecticTransfer.residueCard_pos₃ v)] at n2
  have e := congrArg Real.log n2
  rw [Real.log_rpow (SymplecticTransfer.residueCard_pos₃ v), Real.log_one] at e
  rcases mul_eq_zero.1 e with e' | e'
  · simp at e'
    refine mul_left_cancel₀ (Nat.cast_pos.2 hN : (0 : ℝ) < N).ne' ?_
    linarith
  · exact absurd e' (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ v)).ne'

theorem ent_hom (l : ArtinGalois.RCt.WeightWithModels E N) (W : GLq E N →* Matrix l.δ l.δ ℂ)
    (hWe : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) :
    Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) (1 : GLq E N)) = 1 ∧
      ∀ x y : GLq E N, Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) (x * y)) =
        Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) x) *
          Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) y) := by
  refine ⟨?_, fun x y => ?_⟩
  · rw [← hWe, map_one]
  · rw [← hWe, ← hWe, ← hWe, map_mul]

end gen

section arch
attribute [local instance] loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

theorem pure_of (hP : AutomorphicCohomology.CuspFormPurity) (u : GeneralLinearDatum₂ l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs)
    (τ : E →+* ℂ) (j : Fin (n + 1)) :
    ((l.a τ j + l.a (ComplexEmbedding.conjugate τ) j.rev : ℤ) : ℝ) = l.ex := by
  obtain ⟨X, o⟩ := UnitaryBaseChange.FlathDecompositionLemmas.exX u.d.g u.groupStructure₃ (u.spectralCorrespondence₂.irr _ _ cor).1
  let i : (A0 E n).I := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
  obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.spectralCorrespondence₂.occ _ _ cor X o i
  obtain ⟨-, -, bd⟩ := u.spectralCorrespondence₂.inf _ _ cor X o i Y oY u₀ u0 φ hφ
  obtain ⟨v1, v2⟩ := ArtinGaloisProofs.HarmonicModuleWeight.vals u cor y0 hy o i oY u0 hφ
  obtain ⟨h1, -⟩ := hP (n + 1) Y u₀ φ _ _ (l.ex / 2) u0 (l.anti _) (l.anti _) hφ bd v1 v2 (Nat.succ_pos n)
  have h2 : 2 * (l.ex / 2) = l.ex := by ring
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · have e0 : AutomorphicRepresentationsGL.coE i = τ := e
    have := h1 j
    rw [e0, h2] at this
    push_cast
    exact this
  · have e0 : AutomorphicRepresentationsGL.coE i = ComplexEmbedding.conjugate τ := e
    have e1 : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) = τ := by rw [e0]; exact star_star τ
    have := h1 j.rev
    rw [e1, Fin.rev_rev, h2, e0] at this
    push_cast
    linarith

end arch

end ArtinAllFieldsLemmas.CuspFormPurity₂
end
