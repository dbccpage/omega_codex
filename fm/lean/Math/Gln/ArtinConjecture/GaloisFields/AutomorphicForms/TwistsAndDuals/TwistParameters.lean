import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.DualForm
import Gln.Functoriality.Statements.ArchimedeanExactness.SymmetricPowerRecursion
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.HeckeCharacterTwist
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityUnderTwist

theorem parC_twist₂ {K : Type} [Field K] [NumberField K] [Fact AutomorphicRepresentationsGL.CharCusp] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n))
    (θ : AutomorphicRepresentationsGL.Hecke K) (w : AutomorphicRepresentationsGL.CP K) :
    (π.tw θ).parC w = AdmissibleField.In.tenC (π.parC w) (θ.cusp.parC w) := by
  have hc : Continuous ((Units.coeHom ℂ).comp (θ.co w)) := by
    have : Continuous (θ.co w) := θ.cont.comp (f := fun z : ℂˣ => ((1, Pi.mulSingle (M := fun _ => ℂˣ) w z), 1))
      ((continuous_const.prodMk (continuous_pi fun i => by
        by_cases h : i = w
        · subst h; simpa using continuous_id'
        · simpa [h] using continuous_const)).prodMk continuous_const)
    exact Units.continuous_val.comp this
  obtain ⟨l, u, hlu⟩ := ArchimedeanWeilGroup.ComplexUnitsCharacters.exists_eq_complexChar_of_continuous _ hc
  rw [AutomorphicRepresentationsGL.Hecke.complexParam_cusp_eq LocalCoefficients.locInf θ w l u hlu,
    ((LocalCoefficients.locInf K n π).2 w).2.2.1 θ l u (fun y => by rw [AutomorphicRepresentationsGL.hecke_det_complexInclusion]; exact hlu y)]
  simp only [AdmissibleField.In.tenC, Multiset.map_singleton, Multiset.bind_singleton]
  exact Multiset.map_congr rfl fun a _ => rfl
theorem famPar_tw (L2 : ArtinGalois.LocalGlobalInputs.Lent2) [Fact AutomorphicRepresentationsGL.CharCusp] {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K]
    [NumberField K] (σ : k ≃+* K) {n : ℕ} (π' : AutomorphicRepresentationsGL.Cusp k (Fin n)) (θ : AutomorphicRepresentationsGL.Hecke k) (ψ : AutomorphicRepresentation.Fam K n)
    (ψc : AutomorphicRepresentation.Fam K 1) (ψx : AutomorphicRepresentation.Fam K n) (hP : AutomorphicRepComparison.FamPar σ ψ (AutomorphicRepComparison.famC π')) (hPc : AutomorphicRepComparison.FamPar σ ψc (AutomorphicRepComparison.famC θ.cusp))
    (hfin : ∀ v, (ψ.fin v).IsTensorProductWD (ψc.fin v) (ψx.fin v))
    (hinf : ∀ τ, Nonempty ((ψx.inf τ).Equiv ((ψ.inf τ).tprod (ψc.inf τ)))) :
    AutomorphicRepComparison.FamPar σ ψx (AutomorphicRepComparison.famC (π'.tw θ)) := by
  have epar : ∀ u : RamanujanSelberg.Pl k, (π'.tw θ).par (WeilDeligneTheory.ptV k u) =
      SymmetricPowerDeduction.Loc.tenP (π'.par (WeilDeligneTheory.ptV k u)) (θ.cusp.par (WeilDeligneTheory.ptV k u)) := fun u => by
    have e1 : (π'.tw θ).par (WeilDeligneTheory.ptV k u) = SymmetricPowerDeduction.Loc.tenP (π'.par (WeilDeligneTheory.ptV k u)) (WeilDeligneTheory.parameterOfQuasicharacter _ (θ.loc (WeilDeligneTheory.ptV k u).v)) :=
      (LocalCoefficients.Det.parOps L2.auxiliaryHypotheses₃.sch n (WeilDeligneTheory.ptV k u) π').2.1 θ
    have e2 : θ.cusp.par (WeilDeligneTheory.ptV k u) = WeilDeligneTheory.parameterOfQuasicharacter _ (θ.loc (WeilDeligneTheory.ptV k u).v) :=
      TotallyRealFunctoriality.CentralCharacterParameters.char_par' L2.auxiliaryHypotheses₃.sch (WeilDeligneTheory.ptV k u) θ
    rw [e1, e2]
  refine ⟨fun v => ?_, fun τ => ?_⟩
  · show WeilDeligneDictionary.FinPar σ v (ψx.fin v) ((π'.tw θ).par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)))
    rw [epar]
    obtain ⟨φU, hU⟩ := ((L2.auxiliaryHypotheses₃.df.ex k K σ v n).2 (ψx.fin v)).1
    have e := ((L2.auxiliaryHypotheses₃.df.lc k K σ v).2.1 n 1 n (ψ.fin v) (ψc.fin v) (ψx.fin v) _ _ φU (hP.1 v) (hPc.1 v) hU).1.2 (hfin v)
    rw [e] at hU; exact hU
  · have hr : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
      rw [InfinitePlace.isReal_mk_iff, isReal_comp]
    have hten : AdmissibleField.In.IsTensorFamily₂ (AutomorphicRepComparison.famC π') (AutomorphicRepComparison.famC θ.cusp) (AutomorphicRepComparison.famC (π'.tw θ)) :=
      ⟨fun u => epar u, fun w => ArchimedeanWeilGroup.SymmetricPowerRecursion.tw_parR' π' θ w, fun w => parC_twist₂ π' θ w⟩
    have hEx := L2.auxiliaryHypotheses₃.di.ex k K τ (τ.comp σ.toRingHom) n (AutomorphicRepComparison.famC (π'.tw θ)) hr
    obtain ⟨b0, hb0⟩ := hEx.1 (ArchimedeanWeilGroup.FormalSumsOnModel.card_at L2.auxiliaryHypotheses₃.di _ _)
    obtain ⟨E1⟩ := (L2.auxiliaryHypotheses₃.di.lc k K σ τ).2.1 n 1 n (ψ.inf τ) (ψc.inf τ) b0 _ _ _ (hP.2 τ) (hPc.2 τ) hb0 hten
    obtain ⟨E2⟩ := hinf τ
    exact ((hEx.2 b0 hb0).1 (ψx.inf τ)).2 ⟨E1.trans E2.symm⟩

theorem ps_mul_single (a : Multiset ℂ) (c : ℂ) (m : ℕ) :
    ArtinGalois.Pair.ps a m * ArtinGalois.Pair.ps {c} m = ArtinGalois.Pair.ps (a.map (· * c)) m := by
  simp only [ArtinGalois.Pair.ps, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_map, Function.comp_def, mul_pow]
  rw [Multiset.sum_map_mul_right]

theorem tw_core (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 0 < n) {φf φg : RamanujanSelberg.G F n → ℂ} {φx : RamanujanSelberg.G F 1 → ℂ}
    (cf : RamanujanSelberg.IsCuspForm φf) (cg : RamanujanSelberg.IsCuspForm φg) (cx : RamanujanSelberg.IsCuspForm φx)
    (π : AutomorphicRepresentation.Rep F n) (ψ : AutomorphicRepresentation.Fam F n) (πc : AutomorphicRepresentation.Rep F 1) (ψc : AutomorphicRepresentation.Fam F 1) (ψx : AutomorphicRepresentation.Fam F n)
    (hRep : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v φf a ∧ π.HasSatakeParameters v a) (hcu : π.Cuspidal) (hun : π.Unitary)
    (hrec : π.Rec r ψ) (hCasimirCommutes : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v φx a ∧ πc.HasSatakeParameters v a) (hcuc : πc.Cuspidal)
    (hunc : πc.Unitary) (hrecc : πc.Rec r ψc)
    (hfin : ∀ v, (ψ.fin v).IsTensorProductWD (ψc.fin v) (ψx.fin v))
    (hinf : ∀ τ, Nonempty ((ψx.inf τ).Equiv ((ψ.inf τ).tprod (ψc.inf τ))))
    (hg : ∀ᶠ v in cofinite, ∃ b, RamanujanSelberg.Sat v φg b)
    (hAE : ∀ᶠ v in cofinite, ∀ m, 0 < m →
      ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φg v) m = ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φf v) m * ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φx v) m) :
    ∃ ρ : AutomorphicRepresentation.Rep F n, ρ.Cuspidal ∧ ρ.Unitary ∧ (∀ᶠ v in cofinite, ∃ b, RamanujanSelberg.Sat v φg b ∧ ρ.HasSatakeParameters v b) ∧ ρ.Rec r ψx := by
  haveI : Fact AutomorphicRepresentationsGL.CharCusp := ⟨AutomorphicRepresentationsGL.gl1.1⟩
  obtain ⟨k, hk, ⟨σ⟩⟩ := L2.models.1 F
  obtain ⟨π', hLk⟩ := (L2.liftC a ε r hL k F σ n).1 π hcu
  obtain ⟨πc', hLc⟩ := (L2.liftC a ε r hL k F σ 1).1 πc hcuc
  obtain ⟨θ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke πc'
  have hu' : π'.Unitary := hLk.uni.1 hun
  have hUH : BaseChangeAndInduction.UH θ := (AutomorphicRepresentationsGL.Hecke.unitary_iff θ).1 (hLc.uni.1 hunc)
  haveI : Infinite (RamanujanSelberg.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v0⟩ : Nonempty (RamanujanSelberg.Pl k) := inferInstance
  have hut : (π'.tw θ).Unitary := ((L2.inn.glob k n π' v0 hn).2.2.2.2.2.2.2.1 θ).2 hUH hu'
  obtain ⟨ρ, hLt⟩ := (L2.liftC a ε r hL k F σ n).2 hn (π'.tw θ)
  refine ⟨ρ, hLt.cusp, hLt.uni.2 hut, ?_,
    (hLt.rc ψx).2 (famPar_tw L2 σ π' θ ψ ψc ψx ((hLk.rc ψ).1 hrec) ((hLc.rc ψc).1 hrecc) hfin hinf)⟩
  have hunr : ∀ᶠ v in cofinite, θ.Unr (AutomorphicRepresentationsGL.plE σ v) :=
    (AutomorphicRepresentationsGL.plE σ).injective.tendsto_cofinite.eventually (CyclicBaseChange.E.S.ArchimedeanIntegralMajorant.unr_ae θ)
  filter_upwards [hRep, hCasimirCommutes, hg, hAE, hunr] with v ha hc hb hps hθu
  obtain ⟨a0, hfa, hπa⟩ := ha
  obtain ⟨c0, hxc, hπc⟩ := hc
  obtain ⟨b, hgb⟩ := hb
  obtain ⟨hsph, hsat⟩ := (hLk.sat v a0).1 hπa
  obtain ⟨hsphc, hsatc⟩ := (hLc.sat v c0).1 hπc
  have hst := SolubleTowers.S1.sph_tw θ hθu hsph
  have e1 := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw L2.inn.glob π' hn θ hsph hst
  have e2 := CyclicBaseChange.A.UnitaryCuspFormDual.sat_char L2.inn.glob θ _ hsphc
  have hc0 : c0 = {((θ.loc (AutomorphicRepresentationsGL.plE σ v) (SymplecticTransfer.unif (AutomorphicRepresentationsGL.plE σ v)) : ℂˣ) : ℂ)} := by
    rw [← hsatc]; exact e2
  refine ⟨b, hgb, (hLt.sat v b).2 ⟨hst, ?_⟩⟩
  show AutomorphicTensorProduct.sat ((π'.tw θ).loc _) = b
  rw [e1, show AutomorphicTensorProduct.sat (π'.loc _) = a0 from hsat]
  set cθ : ℂ := ((θ.loc (AutomorphicRepresentationsGL.plE σ v) (SymplecticTransfer.unif (AutomorphicRepresentationsGL.plE σ v)) : ℂˣ) : ℂ)
  have h0a : (0 : ℂ) ∉ a0.map (· * cθ) := fun h => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
    have hz0 : z = 0 := (mul_eq_zero.1 e).resolve_right (Units.ne_zero _)
    exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cf.ne hfa (hz0 ▸ hz)
  refine (ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cg.ne hgb) h0a fun m hm => ?_).symm
  have := hps m hm
  rw [sat_of cg hgb, sat_of cf hfa, sat_of cx hxc, hc0] at this
  rw [this, ps_mul_single]

end ArtinGaloisProofs.CompatibilityUnderTwist
