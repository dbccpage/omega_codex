import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part02
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.F.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh in
theorem _root_.BundledImplications.F.SolvableDescentFontaineMazur.cyclic_descent₂ : CyclicDescentTotallyReal := (BundledImplications.F.P1.fontaineMazur_cyclicDescentOf hGA1.p1 hCoh) (BundledImplications.F.P1.f_SO_M_ac hGA1.p1) (BundledImplications.K.main_theorem_of_hypothesis hGA1.toA2) (BundledImplications.F.P1.auxiliaryImplication₂ hGA1.p1).aiW (BundledImplications.F.P1.auxiliaryImplication₂ hGA1.p1).bcW (BundledImplications.F.P1.fontaineMazur_secondAuxImplication hGA1.p1) (CyclicBaseChange.bcF (BundledImplications.F.P1.auxiliaryImplication₂ hGA1.p1).core.gl) trEq' (BundledImplications.F.P1.fontaineMazur_auxImplication hGA1.p1)
include hGA1 hCoh in
theorem _root_.BundledImplications.F.SolvableDescentFontaineMazur.solvable_descent₂ (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) : SolubleDescentTotallyReal := solDOf g (BundledImplications.F.SolvableDescentFontaineMazur.cyclic_descent₂ hGA1 hCoh) cc
include hGA1 hCoh in
theorem _root_.BundledImplications.F.SolvableDescentFontaineMazur.fm2 (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ :=
  fontaineMazurUnramifiedImplication_holds (potentialModularityImplication_holds ((BundledImplications.F.P1.residualPotentialModularityReal hGA1.p1) M A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds) ((BundledImplications.F.P1.fontaineMazur_thirdAuxImplication hGA1.p1) g) ((BundledImplications.F.SolvableDescentFontaineMazur.solvable_descent₂ hGA1 hCoh) g) inertia_preserves_SL2_holds adequate_conj_SL2_holds
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.F.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.F.SolvableDescentFontaineMazur.fontaineMazur_of_lifting₃ (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ := (BundledImplications.F.SolvableDescentFontaineMazur.fm2 hGA1 hCoh) (BundledImplications.F.P1.fontaineMazur_modularField hGA1.p1 hCoh hSBg) (BundledImplications.F.P1.fontaineMazur_galoisGL hGA1.p1 hSBg) curveA L
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.F.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.F.SolvableDescentFontaineMazur.fontaineMazur_ordinary_unramified : FontaineMazurRankTwo₂ := (BundledImplications.F.SolvableDescentFontaineMazur.fontaineMazur_of_lifting₃ hGA1 hCoh hSBg) (BundledImplications.F.P1.fontaineMazur_liftOne hGA1.p1 hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.F.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (du md)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open LatticeRepresentationDictionary
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.F.FontaineMazurOrdinaryConclusion.fontaineMazurOrdinary_of_shape_restated (h1 : TotallyRealModularity.FontaineMazurRankTwo₂) (h2 : TotallyRealModularity.ShapeO) (h3 : TotallyRealModularity.OrdBox) : T.OrdinaryFontaineMazurDescent := by
  obtain ⟨C1, f1⟩ := h1
  obtain ⟨C2, f2⟩ := h3
  obtain ⟨C3, f3⟩ := TotallyRealModularity.adequate_conj_SL2_holds
  refine ⟨max (max C1 C2) (max C3 5), fun l _ k k' _ ι s hC tk tk' ss sp rp dt od fl => ?_⟩
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  have l2 : l ≠ 2 := by omega
  have := tk'.2
  haveI : NumberField k' := { to_finiteDimensional := tk'.1 }
  have fd' := tk'.1
  have kk : k ≤ k' := ss.1
  have an := Gal_anti kk
  have hs := hom_of rp.hom
  have rk := rep rp.hom rp.cont
  have rk' : IsRep (Gal k') (du s) := ⟨rk.1.mono an, rk.2.mono an⟩
  obtain ⟨B, hB⟩ := rp.fin
  have dd : ∀ g ∈ Gal k', eps l g * (gen (du s) g).val.det = 1 := fun g hg => det_res dt hg
  have res : TotallyRealModularity.IsBigResidualCyclotomicDet k' (md s) := ⟨fz (rp.hom.mono an) (rp.cont.mono an), fun g hg => det_modReduction_eq_cyclotomic dt hg, fun t ht => by
    obtain ⟨g, hg, e⟩ := fl t ht
    exact ⟨g, hg.1, e⟩⟩
  have du' : TotallyRealModularity.DualRed (Gal k') (du s) (md s) := dual_red
  have od' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TotallyRealModularity.IsOrdinaryDistinguished k' P (md s) := fun P hP hl => ord_d kk sp od hP hl
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k' P (du s) := fun P hP hl =>
    f2 l k' P (du s) c2 fd' hP hl (sp P hP hl) (TotallyRealModularity.Se.rep_loc rk') (fun g hg => dd g hg.2) (tri kk sp od hP hl)
  have un' : ∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram k' P (du s) :=
    ⟨B, fun P hP o g hg => unr (hB P hP o) g ⟨hg.1, an hg.2⟩⟩
  have tg : TotallyRealModularity.CrystallineLiftDatum k' (du s) (md s) := ⟨rk', un', dd, box, res, du'⟩
  obtain ⟨π, w, B', hB'⟩ := f1 l k' ι (du s) (md s) tk' c1 (TotallyRealModularity.Pg.unramIn_of_SplC sp) tg
    (TotallyRealModularity.potOf h2 l k' (md s) l2 fd' sp res od')
  exact TotallyRealModularity.PrimeCyclicDescent.sol_aux (BundledImplications.F.P1.fontaineMazur_galoisGL hGA1.p1 hSBg) (BundledImplications.F.SolvableDescentFontaineMazur.cyclic_descent₂ hGA1 hCoh) ι tk' (f3 l k' (du s) (md s) c3 res du').2 ⟨π, w.1, B', hB'⟩ _ k rfl tk ss rk
    ⟨B, fun P hP o => unr (hB P hP o)⟩
end AbelianSurfaceModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.F.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity.L
include hGA1 in
theorem _root_.BundledImplications.F.FontaineMazurOrdinaryConclusion.L.final_of (h : ∀ p, T.OrdinaryFontaineMazurAtPrime p) : Final := ef (BundledImplications.F.P1.modularityClauseThree hGA1.p1) (fun p => (BundledImplications.F.P1.modularityClauseFour hGA1.p1) p (h p)) glue ent good finb
end AbelianSurfaceModularity.L
end
section
variable (hGA1 : _root_.BundledImplications.F.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (du md ez SplC)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open LatticeRepresentationDictionary
namespace SphericalAtUnramifiedPrime
end SphericalAtUnramifiedPrime
open SphericalAtUnramifiedPrime
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.F.FontaineMazurOrdinaryConclusion.fontaineMazur_ordinary_exact_of (hG : TotallyRealModularity.AbelianSurfaceAuxiliary.PotentialModularityLiftAtP) (hD : TotallyRealModularity.AbelianSurfaceAuxiliary.Down) (hP : TotallyRealModularity.AbelianSurfaceAuxiliary.Par) (hK : TotallyRealModularity.AbelianSurfaceAuxiliary.Ker) (p : ℕ) : T.OrdinaryFontaineMazurAtPrime p := by
  obtain ⟨C0, f0⟩ := (BundledImplications.F.FontaineMazurOrdinaryConclusion.fontaineMazurOrdinary_of_shape_restated hGA1 hCoh hSBg) (BundledImplications.F.SolvableDescentFontaineMazur.fontaineMazur_ordinary_unramified hGA1 hCoh hSBg) TotallyRealModularity.shapeO TotallyRealModularity.FontaineLaffaille.ordBox
  obtain ⟨C1, f1⟩ := (BundledImplications.F.SolvableDescentFontaineMazur.fontaineMazur_ordinary_unramified hGA1 hCoh hSBg)
  obtain ⟨C2, f2⟩ := TotallyRealModularity.FontaineLaffaille.ordBox
  obtain ⟨C3, f3⟩ := hG
  refine ⟨max (max (max C0 C1) (max C2 C3)) 5, fun l _ k k' _ ι s hC tk tk' ss sp rp dt od fl un => ?_⟩
  have c0 : C0 < l := by omega
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  have l2 : l ≠ 2 := by omega
  by_cases hp : p.Prime ∧ l ≠ p
  swap
  · obtain ⟨π, w, B, h⟩ := f0 l k k' ι s c0 tk tk' ss sp rp dt od fl
    exact ⟨π, w, B, fun Q hQ o => h Q hQ (o.resolve_right fun v => hp ⟨v.1, v.2.1⟩)⟩
  have hs := hom_of rp.hom
  obtain ⟨k₀, le0, ss0, e0⟩ := hK l k k' s tk' ss.1 hs dt
  have t0 : TR k₀ := TotallyRealModularity.SmoothingRotationAverages.tr_le le0 tk'
  have := t0.2
  have : NumberField k₀ := { to_finiteDimensional := t0.1 }
  have an0 := Gal_anti le0
  have kk := ss0.1
  have an := Gal_anti kk
  have sp0 : SplC l k₀ := fun Q hQ hl => (sp Q hQ hl).trans an0
  have dt0 : ∀ g ∈ Gal k₀, (s g).val.det = ez l g := fun g hg => ((e0 g).1 hg).2
  have fl0 : EllipticTateModule.Full k₀ s := fun t ht => by
    obtain ⟨g, hg, e⟩ := fl t ht
    exact ⟨g, ⟨an0 hg.1, hg.2⟩, e⟩
  have rk := rep rp.hom rp.cont
  have rk0 : IsRep (Gal k₀) (du s) := ⟨rk.1.mono an, rk.2.mono an⟩
  obtain ⟨B, hB⟩ := rp.fin
  have dd : ∀ g ∈ Gal k₀, eps l g * (gen (du s) g).val.det = 1 := fun g hg => det_res dt0 hg
  have res : TotallyRealModularity.IsBigResidualCyclotomicDet k₀ (md s) := ⟨fz (rp.hom.mono an) (rp.cont.mono an), fun g hg => det_modReduction_eq_cyclotomic dt0 hg, fun t ht => by
    obtain ⟨g, hg, e⟩ := fl0 t ht
    exact ⟨g, hg.1, e⟩⟩
  have od' : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → TotallyRealModularity.IsOrdinaryDistinguished k₀ Q (md s) := fun Q hQ hl => ord_d kk sp0 od hQ hl
  have box : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → TameTaylorWilesSystems.Box 2 1 k₀ Q (du s) := fun Q hQ hl =>
    f2 l k₀ Q (du s) c2 t0.1 hQ hl (sp0 Q hQ hl) (TotallyRealModularity.Se.rep_loc rk0) (fun g hg => dd g hg.2) (tri kk sp0 od hQ hl)
  have tg : TotallyRealModularity.CrystallineLiftDatum k₀ (du s) (md s) := ⟨rk0, ⟨B, fun Q hQ o g hg => unr (hB Q hQ o) g ⟨hg.1, an hg.2⟩⟩, dd, box, res,
    dual_red⟩
  have pot := TotallyRealModularity.potOf TotallyRealModularity.shapeO l k₀ (md s) l2 t0.1 sp0 res od'
  have u0 : TotallyRealModularity.AbelianSurfaceAuxiliary.HoldsAtPlacesOver p fun Q => Unram k₀ Q (du s) := fun Q hQ hq g hg =>
    dualRep_eq_one_iff.2 (un Q hQ ⟨hp.1, hp.2, hq⟩ g ⟨hg.1, an hg.2⟩)
  obtain ⟨π₀, w0, B0, h0⟩ := f1 l k₀ ι (du s) (md s) t0 c1 (TotallyRealModularity.Pg.unramIn_of_SplC sp0) tg pot
  obtain ⟨K, E₀, _, π', gK, tK, iq, ru, sE, irr, w', at', sph'⟩ :=
    f3 l p k₀ ι (du s) (md s) hp.1 hp.2 t0 c3 (TotallyRealModularity.Pg.unramIn_of_SplC sp0) tg pot u0
  have s0 := hD l p k₀ K E₀ ι (du s) π₀ π' t0 tK gK iq ru sE rk0 irr w0.1 w' ⟨B0, h0⟩ at' sph'
  obtain ⟨π, w, B1, h1⟩ := f0 l k k₀ ι s c0 tk t0 ss0 sp0 rp dt0 od fl0
  have ru0 : TotallyRealModularity.AbelianSurfaceAuxiliary.IsRelativelyUnramifiedAt p k k₀ := fun Q hQ hq g hg => (e0 g).2 ⟨hg.2, by
    rw [un Q hQ ⟨hp.1, hp.2, hq⟩ g hg, TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one hQ (not_mem (Fact.out) hp.1 hp.2 hQ hq) hg.1]; simp⟩
  have irr0 : Irr (Gal (k₀ ⊔ E₀)) (AutomorphyLiftingStatement.red (du s)) := TotallyRealModularity.Pg.irr_mono irr (Gal_anti (sup_le_sup_right gK.1 _))
  have s1 := hD l p k k₀ E₀ ι (du s) π π₀ tk t0 (gal_over ss0) iq ru0 sE rk irr0 w w0.1 ⟨B1, h1⟩
    ⟨B0, fun Q hQ o _ => h0 Q hQ o⟩ s0
  have pr := hP l k ι (du s) π tk rk (TotallyRealModularity.Pg.irr_mono irr0 (Gal_sup_le_left.trans an)) w ⟨B1, h1⟩
  exact ⟨π, w, B1, fun Q hQ o => o.elim (h1 Q hQ) fun v =>
    ⟨s1 Q hQ v.2.2, pr Q hQ (not_mem (Fact.out) hp.1 hp.2 hQ v.2.2) (s1 Q hQ v.2.2)⟩⟩
end AbelianSurfaceModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.F.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity
open TotallyRealModularity.AbelianSurfaceAuxiliary
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.F.FontaineMazurOrdinaryConclusion.final : Final := (BundledImplications.F.FontaineMazurOrdinaryConclusion.L.final_of hGA1) ((BundledImplications.F.FontaineMazurOrdinaryConclusion.fontaineMazur_ordinary_exact_of hGA1 hCoh hSBg) ((BundledImplications.F.P1.solvableDescent_potentialModularityTwo hGA1.p1 hSBg) ((BundledImplications.F.P1.solvableDescent_potentialModularity hGA1.p1 hCoh hSBg) curveP solubleTowerTwoPrimes_holds)) (BundledImplications.F.P1.solvableDescent_down hGA1.p1) (BundledImplications.F.P1.solvableDescent_auxImplication hGA1.p1 hSBg) ker)
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.F.FontaineMazurOrdinaryConclusion.finalB : AbelianSurfaceEndomorphismCase.Statement := endomorphismCase_statement_of_final (BundledImplications.F.FontaineMazurOrdinaryConclusion.final hGA1 hCoh hSBg)
end AbelianSurfaceModularity
end
