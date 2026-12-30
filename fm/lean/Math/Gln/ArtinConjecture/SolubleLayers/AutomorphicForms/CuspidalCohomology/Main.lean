import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.GeneralisedEigenspace
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.HarmonicIrreducible
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open LocallySymmetricDeRham (IsIsotypicVector OpenLev latticeImage)
open ArtinGalois.RCt (IsWt IsLevelOutsideGL IsSphericalHeckeOperatorGL)
open AutomorphicCohomology (coefficientCohomology cohomologyBottomDegree)
open ArtinGaloisProofs.t5_a2i
open scoped ArtinGalois.ArchimedeanStandardDatum UnitaryBaseChange Classical Matrix.Norms.Operator
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

set_option maxHeartbeats 800000 in
theorem exists_fin {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (pos : 0 < N) {wt} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GLq E N) V} (hρ : IsWt wt ρ) {P : AutomorphicRepresentationsGL.Cusp E (Fin N)} (hP : P.Wt wt) :
    ∃ H, IsFin P H ∧ ∀ L S, IsLevelOutsideGL L S → ∀ (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T) (s : Pl E → ℕ → T),
      (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, IsSphericalHeckeOperatorGL a v j (s v j)) →
      (∀ k < cohomologyBottomDegree E N, ∀ x : coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k, IsEig P s x → x = 0) ∧ ∃ F : H.Y → coefficientCohomology a ρ (rationalToAdelicGL₅ E N) (cohomologyBottomDegree E N), IsCl P H s a F := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 pos
  have tmp := wt_red ArtinGalois.RCt.hWD_holds hρ
  obtain ⟨l, W, uni, rfl, hWa, hWe, e, he⟩ := tmp
  have tmp := ArtinGalois.ArchimedeanStandardDatum.gNEx_holds E n
  obtain ⟨_, _, ex⟩ := tmp
  obtain ⟨u⟩ := ex l uni
  have tmp := ArtinGalois.ArchimedeanStandardDatum.archN_holds AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds E n l u P hP
  obtain ⟨Zs, -, cor, -⟩ := tmp
  have irr := irr_harm u hP cor
  let ν := AutomorphicCohomology.TwistCharacterVanishing.nuH E (n + 1) (-l.ex / 2)
  have o : IsOpen (ν.ker : Set (GLa E (n + 1))) := Subgroup.isOpen_of_mem_nhds _ (g := 1) <| mem_nhds_iff.2
    ⟨{x | ∀ u, SimpleTraceFormula.cp u x ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (n + 1))}, fun g m => nu_prod _ (fun _ => le_rfl) (Subgroup.mem_iInf.2 m), ArtinGaloisProofs.cohn.isOpen_integralAdelicSubgroup u.d.hS, by simp⟩
  refine ⟨⟨_, twRep irr (UnitaryTraceFormula.e0 E (n + 1)) ν⟩, ⟨twRep_irr irr _ ν, twRep_smooth irr _ ν u.harm.hm o, twRep_adm irr _ ν u.harm.hm o, fun w => ?_⟩,
    fun L S hL T _ _ a s hs => ?_⟩
  · have tmp := ArtinGaloisProofs.HarmonicModuleConstituents.hasLocalIntertwiners_of_le_part u cor irr (fun y m p _ => m.1 p) w
    obtain ⟨j, j0, m, hj⟩ := tmp
    have tmp := tw_iso (P.twAbs (l.ex / 2)) w (-l.ex / 2)
    rw [tw_back P l.ex] at tmp
    obtain ⟨f, -, hf⟩ := tmp
    exact twRep_loc irr (UnitaryTraceFormula.e0 E (n + 1)) ν j0 m hj hf (ArtinGaloisProofs.HarmonicModuleConstituents.equiv_placeInclusion_eq_localGL w)
  have tmp := (ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n l u L S hL).2.2.2 T a
  obtain ⟨a', hc, coh⟩ := tmp
  have tmp := coh ∅ u.Γ W hWe fun x => by simp [AutomorphicCohomology.standardParabolic]
  obtain ⟨-, ⟨e0⟩, e1⟩ := tmp
  have tr (k) := (coh_top AutomorphicCohomology.cohIso_holds a W k).some.trans (AutomorphicCohomology.TranslationOperatorMap.coh_tr AutomorphicCohomology.cohIso_holds a ρ (AutomorphicCohomology.matRep W) (rationalToAdelicGL₅ E (n + 1)) e he k).some.symm
  have B := exists_bij u hL hc hs hWa hWe cor
  have tmp := circle (P := P) (s := s) (q := cohomologyBottomDegree E (n + 1)) (AutomorphicCohomology.latticeCoefficientCohomology u.w u.Γ a') (coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1))) (e0.trans (tr 0))
    (fun k => (e1 k).some.trans ((tr (k + 1)).prodCongr (tr k))) fun k lt x hx => by
      obtain ⟨f, f0, bij, -⟩ := B k
      obtain ⟨y, -, rfl⟩ := bij.surjOn hx
      refine (congrArg f (Subtype.ext (by_contra fun ne => ne ((u.i.map_eq_zero_iff u.harm.inj).1 (funext fun p => by_contra fun h => h (y.2.2 p ?_)))))).trans f0
      exact (lt.trans_le ((ArtinGalois.ArchimedeanStandardDatum.wtN_holds AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds E n l u Zs _ y.1 cor ne y.2.1).2 p h).1).ne'
  obtain ⟨low, φ, bij⟩ := tmp
  have tmp := B (cohomologyBottomDegree E (n + 1))
  obtain ⟨f, -, bf, hf⟩ := tmp
  have iso := twRep_iso irr (UnitaryTraceFormula.e0 E (n + 1)) ν (nu_lev hL _)
  exact ⟨low, φ ∘ f, bij.comp ((congrArg (Set.BijOn f · _) (Set.ext iso)).mpr bf),
    fun c y z I J => (congrArg φ ((hf y z ((iso y).1 I)).1 ((iso z).1 J) c)).trans ((φ.map_add _ _).trans (congrArg (· + _) (φ.map_smul _ _))),
    fun t y I => (congrArg φ ((hf y _ ((iso y).1 I)).2 t (twRep_alg irr (UnitaryTraceFormula.e0 E (n + 1)) ν (map_op hc t) y))).trans (φ.map_smul _ _)⟩

end ArtinSoluble.X.CuspidalCohomology
