import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part17
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity
open IsobaricTensorProduct
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.mt : T.TensorProductModularity := by
  intro l n n' n'' _ ι w w' k _ r r' r'' hk h h' h'' hW hT ⟨S', u', k', B', m'⟩ ⟨S'', u'', k'', B'', m''⟩
  choose T hr hu hs using fun p : Fin S'.r × Fin S''.r => (FurtherClosedImplications.ModularInductionTensor.IsobaricTensorProduct.tens hGA1) hk (S'.f p.1) (S''.f p.2) (temp hW u'' m'' p.2)
  have hn : n = n' * n'' := by
    have := congrArg ι (hT 1 (one_mem _))
    rw [hom_one h, hom_one h', hom_one h''] at this
    simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin, map_natCast, map_mul] at this
    exact_mod_cast this
  refine ⟨uni T, fun _ => rfl, ?_, B' ∪ B'', fun P hP o φ hφ => ?_⟩
  · rw [uni_rank, hn, ← k', ← k'']
    simp only [hr]
    rw [Fintype.sum_prod_type]
    simp only [RamanujanSelberg.RealIsobaricSum.rank]
    rw [Finset.sum_mul_sum]
  · obtain ⟨a', s', e'⟩ := m' P hP (fun p m => o p (Finset.mem_union_left _ m)) φ hφ
    obtain ⟨a'', s'', e''⟩ := m'' P hP (fun p m => o p (Finset.mem_union_right _ m)) φ hφ
    obtain ⟨b', hb', rfl⟩ := (sat_iff u' _ _).1 s'
    obtain ⟨b'', hb'', rfl⟩ := (sat_iff u'' _ _).1 s''
    refine ⟨productMultiset (∑ i, b' i) (∑ j, b'' j), ?_, ?_⟩
    · rw [productMultiset_sum_sum]
      exact uni_sat hu _ _ fun p => hs p _ _ _ (hb' p.1) (hb'' p.2)
    · have c := productMultiset_map_mul (∑ i, b' i) (∑ j, b'' j) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w')
      rw [e', e'', ← pow_add, roots_charpoly_map_complex, roots_charpoly_map_complex] at c
      rw [← c, roots_charpoly_map_complex]
      refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
      rw [sum_pow_ten_eq_mul, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, tr_cm ι h hφ.1, tr_cm ι h' hφ.1, tr_cm ι h'' hφ.1,
        hT _ (pow_mem hφ.1 m), map_mul]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.ma : T.SolubleArtinModularity := by
  intro l n _ ι k _ r hk hn hz hI hs
  obtain ⟨F, _, _, _, _, t⟩ := tw hk
  obtain ⟨-, -, hA⟩ := (ClosedImplications.SO.towers hGA1) F k t
  obtain ⟨⟨f, fn, fs, -⟩, -⟩ := hA n (rh ι hz.1) (continuous_complexRep_of_openKernel ι hz) (isIrreducible_rep_rh ι hz.1 hn hI) (isSolvable_range_rh ι hz.1 hs)
  obtain ⟨h, N, fN, hN⟩ := hz
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.unram N fN
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, fn], B, fun P hP o φ hφ => ?_⟩
  have eσ : (gE k ((gE k).symm ⟨φ, hφ.1⟩) : G) = φ := by rw [MulEquiv.apply_symm_apply]
  have ov : (TotallyRealModularity.pl k P hP).asIdeal = P.under (𝓞 k) := (PolarisedDeformation.pt k P hP).ov
  have hp : (pP k P).IsPrime := Ideal.comap_isPrime _ _ (H := hP.isPrime)
  have hsat := fs (TotallyRealModularity.pl k P hP) (pP k P) ((gE k).symm ⟨φ, hφ.1⟩) hp ((under_primeTransport k P).trans ov.symm)
    (fun s hs => ?_) (fun x => ?_)
  · refine ⟨(rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots, (sat_iff (fun _ => rfl) _ _).2
      ⟨fun _ => (rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots, fun _ => hsat,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => (rh ι h ((gE k).symm ⟨φ, hφ.1⟩)).val.charpoly.roots).symm⟩, ?_⟩
    rw [roots_charpoly_map_complex, rh_val_eq_cm_gE, eσ]
    simp
  · have hi : (gE k s : G) ∈ Ine P := AddSubgroup.mem_inertia.2 fun x => by
      have := hs (th k x)
      rw [← th_smul, ← map_sub, map_mem_primeTransport_iff] at this
      exact this
    have h1 := hN _ ⟨(gE k s).2, hB P hP o hi⟩
    show Matrix.GeneralLinearGroup.map ι.toRingHom (r (gE k s : G)) = 1
    rw [h1, map_one]
  · obtain ⟨y, rfl⟩ := (th k).surjective x
    have e : Ideal.absNorm (TotallyRealModularity.pl k P hP).asIdeal = normOfPlaceUnder k P := by
      rw [ov, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
    rw [e, ← th_smul, ← map_pow, ← map_sub, map_mem_primeTransport_iff, eσ]
    exact hφ.2 y
end AbelianSurfaceModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity.L
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.L.pa : T.PotentiallyAbelianCase := AbelianSurfaceModularity.pa jh (clf wt unramifiedAtLFiniteOrder_holds) psi unramifiedAtLFiniteOrder_holds m1 (FurtherClosedImplications.ModularInductionTensor.modularSumInduction_holds₂ hGA1) (FurtherClosedImplications.ModularInductionTensor.mt hGA1) (FurtherClosedImplications.ModularInductionTensor.ma hGA1) sol (rational_projective_traces_of_weights unramifiedAtLFiniteOrder_holds wt)
end AbelianSurfaceModularity.L
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (du md)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open LatticeRepresentationDictionary
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.fontaineMazurOrdinary_of_shape (h1 : TotallyRealModularity.FontaineMazurRankTwo₂) (h2 : TotallyRealModularity.ShapeO) (h3 : TotallyRealModularity.OrdBox) : T.OrdinaryFontaineMazurDescent := by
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
  exact TotallyRealModularity.PrimeCyclicDescent.sol_aux (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) (FurtherClosedImplications.ModularityImplications.cycD hGA1 hCoh) ι tk' (f3 l k' (du s) (md s) c3 res du').2 ⟨π, w.1, B', hB'⟩ _ k rfl tk ss rk
    ⟨B, fun P hP o => unr (hB P hP o)⟩
end AbelianSurfaceModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity.L
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.L.gl2 (O : TotallyRealModularity.OrdBox) : T.GL2 := AbelianSurfaceModularity.gl2 big ((FurtherClosedImplications.ModularInductionTensor.fontaineMazurOrdinary_of_shape hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.fontaineMazur_ordinary_unramified hGA1 hCoh hSBg) TotallyRealModularity.shapeO O) mw unramifiedAtLFiniteOrder_holds pac
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.L.i4 (O : TotallyRealModularity.OrdBox) : T.I4 := AbelianSurfaceModularity.i4 ok2 (traceFreePartSquare_of_pieces (noCharacterOverRealField_of wt unramifiedAtLFiniteOrder_holds ord) endomorphismActionPieces_holds ordinaryDistinguishedPrimes_holds) cl
  (beta endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) ((FurtherClosedImplications.ModularInductionTensor.L.gl2 hGA1 hCoh hSBg) O) ordinaryDistinguishedPrimes_holds ord (FurtherClosedImplications.ModularInductionTensor.L.pa hGA1) jh (FurtherClosedImplications.ModularInductionTensor.modularSumInduction_holds₂ hGA1))
  (gamma endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) ((FurtherClosedImplications.ModularInductionTensor.L.gl2 hGA1 hCoh hSBg) O) ordinaryDistinguishedPrimes_holds ord (FurtherClosedImplications.ModularInductionTensor.L.pa hGA1) (FurtherClosedImplications.ModularInductionTensor.mt hGA1) (SystemCharacterData.eta endomorphismActionPieces_holds h90) (SystemCharacterData.ind m1 (FurtherClosedImplications.ModularInductionTensor.modularSumInduction_holds₂ hGA1)) SystemCharacterData.coefficientIntegralityPurity_holds₂) ordinaryDistinguishedPrimes_holds ord (FurtherClosedImplications.ModularInductionTensor.L.pa hGA1)
end AbelianSurfaceModularity.L
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.i4T : T.I4 := (FurtherClosedImplications.ModularInductionTensor.L.i4 hGA1 hCoh hSBg) TotallyRealModularity.FontaineLaffaille.ordBox
end AbelianSurfaceModularity
end
