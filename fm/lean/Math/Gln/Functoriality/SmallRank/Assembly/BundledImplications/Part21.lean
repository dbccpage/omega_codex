import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part08
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part20
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom du md)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open IsobaricTensorProduct TensorInfinitesimalCharacters LatticeRepresentationDictionary
include hGA1 in
theorem _root_.BundledImplications.L.ModularityInductionImplications.bundled_second_unconditional_statement : T.MTc := by
  intro p l n n' n'' _ ι w w' k _ r r' r'' hk h h' h'' hW hT hU ⟨S', u', k', ⟨t', ht'⟩, B', m'⟩ ⟨S'', u'', k'', ⟨t'', ht''⟩, B'', m''⟩
  choose T hr hu hs hi using fun q : Fin S'.r × Fin S''.r =>
    (BundledImplications.L.ModularityInductionImplications.TensorInfinitesimalCharacters.tens' hGA1) hk (S'.f q.1) (S''.f q.2) (temp hW u'' (fun P hP o => m'' P hP (Or.inl o)) q.2)
  have hn : n = n' * n'' := by
    have := congrArg ι (hT 1 (one_mem _))
    rw [hom_one h, hom_one h', hom_one h''] at this
    simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin, map_natCast, map_mul] at this
    exact_mod_cast this
  refine ⟨uni T, fun _ => rfl, ?_, ⟨fun τ => multisetOfSums (t' τ) (t'' τ), fun τ => ⟨?_, ?_, fun z hz => ?_⟩⟩, B' ∪ B'', fun P hP o φ hφ => ?_⟩
  · rw [uni_rank, hn, ← k', ← k'']
    simp only [hr]
    rw [Fintype.sum_prod_type]
    simp only [RamanujanSelberg.RealIsobaricSum.rank]
    rw [Finset.sum_mul_sum]
  · obtain ⟨b', hb', e'⟩ := (inf_iff u' _ _).1 (ht' τ).1
    obtain ⟨b'', hb'', e''⟩ := (inf_iff u'' _ _).1 (ht'' τ).1
    beta_reduce
    rw [e', e'', tenA_sum_sum_eq_sum_prod]
    exact uni_inf hu _ _ fun q => hi q _ _ _ (hb' q.1) (hb'' q.2)
  · beta_reduce
    rw [(ht' τ).2.1, (ht'' τ).2.1, tenA_map_neg_map_neg]
  · obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨a, ha, rfl⟩ := (ht' τ).2.2 x hx
    obtain ⟨a', ha', rfl⟩ := (ht'' τ).2.2 y hy
    exact ⟨a + a', by omega, by push_cast; ring⟩
  · have o' : (Off B' P ∨ LiesOverPrimeNe l p P ∧ Uni k P r') ∧ (Off B'' P ∨ LiesOverPrimeNe l p P ∧ Uni k P r'') := by
      rcases o with o | ⟨v, u⟩
      · exact ⟨Or.inl fun p m => o p (Finset.mem_union_left _ m), Or.inl fun p m => o p (Finset.mem_union_right _ m)⟩
      · exact ⟨Or.inr ⟨v, (hU P hP v u).1⟩, Or.inr ⟨v, (hU P hP v u).2⟩⟩
    obtain ⟨a', s', e'⟩ := m' P hP o'.1 φ hφ
    obtain ⟨a'', s'', e''⟩ := m'' P hP o'.2 φ hφ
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
theorem _root_.BundledImplications.L.ModularityInductionImplications.mac : T.MAc := by
  intro p l n _ ι k _ r hk hn hz hI hs
  obtain ⟨F, _, _, _, _, t⟩ := tw hk
  obtain ⟨-, -, hA⟩ := (BundledImplications.L.SO.towers hGA1) F k t
  obtain ⟨⟨f, fn, fs, fi⟩, -⟩ := hA n (rh ι hz.1) (continuous_complexRep_of_openKernel ι hz) (isIrreducible_rep_rh ι hz.1 hn hI) (isSolvable_range_rh ι hz.1 hs)
  have hz' := hz
  obtain ⟨h, N, fN, hN⟩ := hz
  obtain ⟨B, hB⟩ := SolubleTowers.FrobeniusMatching.unram N fN
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, fn], ⟨fun _ => Multiset.replicate n 0, fun τ =>
    ⟨(inf_iff (fun _ => rfl) _ _).2 ⟨fun _ => Multiset.replicate n 0, fun _ => fi τ,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => Multiset.replicate n 0).symm⟩, by simp, fun z hz => ⟨0, le_rfl, ?_⟩⟩⟩,
    B, fun P hP o φ hφ => ?_⟩
  · rw [Multiset.eq_of_mem_replicate hz]; simp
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
    have h1 : r (gE k s : G) = 1 := by
      rcases o with o | ⟨-, u⟩
      · exact hN _ ⟨(gE k s).2, hB P hP o hi⟩
      · exact one_of_uni hz' (gE k s).2 (u _ ⟨hi, (gE k s).2⟩)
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
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity.L
include hGA1 in
theorem _root_.BundledImplications.L.ModularityInductionImplications.L.pacc : T.PAc := AbelianSurfaceModularity.pacc jh (clf wt unramifiedAtLFiniteOrder_holds) cmTypeCharacterExact_holds unramifiedAtLFiniteOrder_holds m1c (BundledImplications.L.ModularityInductionImplications.modularSumInductionExact_holds hGA1) (BundledImplications.L.ModularityInductionImplications.bundled_second_unconditional_statement hGA1) (BundledImplications.L.ModularityInductionImplications.mac hGA1) sol (rational_projective_traces_of_weights unramifiedAtLFiniteOrder_holds wt) inducedUnipotentInertia_holds
include hGA1 in
theorem _root_.BundledImplications.L.ModularityInductionImplications.L.i3c : T.I3c := AbelianSurfaceModularity.i3c ok2 ordinaryDistinguishedPrimes_holds ord pac (BundledImplications.L.ModularityInductionImplications.L.pacc hGA1)
include hGA1 in
theorem _root_.BundledImplications.L.ModularityInductionImplications.L.i4c (p : ℕ) (h : T.OrdinaryFontaineMazurAtPrime p) : T.I4c p :=
  have g := exactModularityRankTwoSystem_of_hypotheses big h exact_tensor_product_third_claim unramifiedAtLFiniteOrder_holds pac
  AbelianSurfaceModularity.i4c p ok2 (traceFreePartSquare_of_pieces (noCharacterOverRealField_of wt unramifiedAtLFiniteOrder_holds ord) endomorphismActionPieces_holds ordinaryDistinguishedPrimes_holds) cl (betaCaseModularExact_of p endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) g ordinaryDistinguishedPrimes_holds ord (BundledImplications.L.ModularityInductionImplications.L.pacc hGA1) (BundledImplications.L.ModularityInductionImplications.modularSumInductionExact_holds hGA1))
    (gammaCaseExact_of p endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) g ordinaryDistinguishedPrimes_holds ord (BundledImplications.L.ModularityInductionImplications.L.pacc hGA1) (BundledImplications.L.ModularityInductionImplications.bundled_second_unconditional_statement hGA1) (gammaCaseCharacterExact_of endomorphismActionPieces_holds h90 invariantCharIsDirichletOnInertia_holds) (quadraticInductionModularExact_of m1c (BundledImplications.L.ModularityInductionImplications.modularSumInductionExact_holds hGA1)) SystemCharacterData.coefficientIntegralityPurity_holds₂) ordinaryDistinguishedPrimes_holds ord (BundledImplications.L.ModularityInductionImplications.L.pacc hGA1)
end AbelianSurfaceModularity.L
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf Tate du md)
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.PotentialModularityFields₂ TotallyRealModularity.SolubleFieldChebotarev TotallyRealModularity.Pg
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledPotentialModularityCases.residualPotentialModularityAtP_of₂ (hC : CurveP) (hT : SolubleTowerTwoPrimes) : ResidualPotentialModularityAtP := by
  obtain ⟨C, hC⟩ := hC
  have mf := (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg)
  have iw := (BundledImplications.L.BundledModularity.iwahoriLevelBaseChange_of₂ hGA1) (BundledImplications.L.BundledAutomorphicImplications.tb0 hGA1)
  refine ⟨max C 5, fun l _ p F N₀ ι r B₀ pp lp' tF hl uF res ppe ur lB pB fN₀ => ?_⟩
  have lp : l.Prime := Fact.out
  have l5 : 5 ≤ l := (le_max_right _ _).trans hl.le
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨k, A, gk, tk, uk, rk, oA, iA, gl, gp⟩ := hC l p F r ((le_max_left _ _).trans_lt hl) pp lp' tF uF res.fz res.det
    ppe ur
  have : NumberField k := { to_finiteDimensional := tk.1 }
  have := tk.2
  obtain ⟨π₀, w₀, h₀⟩ := form (l := l) mf gm oA
  obtain ⟨N₁, fN₁, bc⟩ := iw k π₀ w₀
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨B₁, hB₁⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  obtain ⟨B₂, hB₂⟩ := (EllipticTateModule.L.goodReductionBasics₂ k A oA).1
  let ok : Ideal Zb → Prop := fun P => Off B₀ P ∧ Unram F P r ∧ ∃ a, GoodAt k A P a
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ ∀ x ∈ Gal F, ok (x • P)}
  have fU : ∀ P ∈ U, ¬ Off (B₀ ∪ (B₁ ∪ B₂)) P := fun P hP o => hP.2.2 fun x _ => by
    obtain ⟨o0, o1⟩ := ModularityQuadraticParameters.off_union ((off_smul x).2 o)
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o1
    have m := max_smul hP.1 x
    exact ⟨o0, fun g hg => kr g ⟨hg.2, hB₁ _ m o1 hg.1⟩, hB₂ _ m o2⟩
  have iU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U := fun P hP g hg =>
    ⟨max_smul hP.1 g, fun h => hP.2.1 ((nat_smul_mem _ _).1 h), fun h => hP.2.2 fun x hx => by
      simpa [← mul_smul] using h (x * g⁻¹) (mul_mem hx (inv_mem hg))⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → ok P := fun P m h h' => by
    simpa using not_not.1 (fun c => h ⟨m, h', c⟩) 1 (one_mem _)
  have nP : ∀ P ∈ U, (p : Zb) ∉ P := fun P hP h => hP.2.2 fun x _ => by
    have m := max_smul hP.1 x
    have h' : (p : Zb) ∈ x • P := (nat_smul_mem _ _).2 h
    exact ⟨by_contra fun o => not_both (l := p) m pB o h', ur _ m h', gp _ m h'⟩
  obtain ⟨K, E₀, gK, kK, bs, uK, sp, sP, dP, lU⟩ := hT l p F k ((N₀ ⊔ N₁) ⊔ (cyc (l ^ 2) ⊔ Nr)) U (B₀ ∪ (B₁ ∪ B₂)) lp pp
    (by omega) tk gk uk (fd_sup (fd_sup fN₀ fN₁) (fd_sup (fd_cyc (pow_pos lp.pos 2)) fNr))
    (fun P h => ⟨h.1, h.2.1, nP P h, fU P h⟩) iU
  have nK : NumberField K := { to_finiteDimensional := bs.1.1 }
  have := bs.1.2
  obtain ⟨π, w, wb, hπ⟩ := bc K kK
  have lN : ∀ P ∈ U, ∀ M : Fld, M ≤ (N₀ ⊔ N₁) ⊔ (cyc (l ^ 2) ⊔ Nr) → loc K P ≤ Gal M := fun P h M le =>
    ((lU P h).trans inf_le_left).trans (Gal_anti le)
  refine ⟨K, E₀, nK, U, π, ⟨gK, bs, uK, sp, ⟨fun P h => h.1, fun P h => h.2.1, ⟨_, fU⟩,
    fun P h g hg => iU P h g (Gal_anti gK.1 hg), fun P h => (lU P h).trans inf_le_right,
    fun P h => lN P h _ (le_sup_left.trans le_sup_right)⟩, ⟨w, fun P m h => (hπ P m).1 (h₀ P m ?_).1,
    fun P h => (hπ P h.1).2 ((inf_le_inf_right _ (Ine_le_Dec P)).trans (lN P h _ (le_sup_right.trans le_sup_left)))⟩,
    fun R hR => ?_, fun P h g hg => kr g ⟨Gal_anti gK.1 hg.2, lN P h _ (le_sup_right.trans le_sup_right) hg⟩,
    fun P m h h' g hg => (out P m h h').2.1 g ⟨hg.1, Gal_anti gK.1 hg.2⟩⟩,
    fun P m o => ⟨m, not_both m lB o, fun h => o (by simpa using (h 1 (one_mem _)).1)⟩,
    fun P h => lN P h _ (le_sup_left.trans le_sup_left),
    fun P m h g hg => dP P m h ⟨Ine_le_Dec P hg.1, rk P m h hg⟩, sP, fun P _ h hU => nP P hU h⟩
  · by_cases h' : (l : Zb) ∈ P
    · exact gl P m h'
    · exact (out P m h h').2.2
  · obtain ⟨e, ρ, hT'⟩ := ((EllipticTateModule.L.existenceProperty k A oA).2.2.2.2 l).1
    obtain ⟨Z, hZ⟩ := iA e ρ hT'
    obtain ⟨B₄, hB₄⟩ := up kK wb ι (((EllipticTateModule.L.existenceProperty k A oA).2.2.2.2 l).2 e ρ hT').2.1
    refine ⟨insert l (B₂ ∪ B₄), fun P m o => ?_⟩
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o
    obtain ⟨o2, o3⟩ := ModularityQuadraticParameters.off_union o2
    obtain ⟨a, b⟩ := h₀ P m (hB₂ P m o2)
    refine ⟨(hπ P m).1 a, fun φ hφ => ⟨(du ρ φ⁻¹).val.charpoly, ?_,
      charpoly_dual_map_residue ⟨Z, fun g hg => hZ g (Gal_anti kK hg)⟩ hR (inv_mem hφ.1)⟩⟩
    rw [← hB₄ P m o3 (b e ρ ι hT' o1) φ hφ, ← Matrix.charpoly_map]
    rfl
include hGA1 hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledPotentialModularityCases.potentialModularityLiftAtP_of_residual₃ (h : ResidualPotentialModularityAtP) : PotentialModularityLiftAtP := by
  obtain ⟨C₁, hR⟩ := h
  obtain ⟨C₂, hL⟩ := (BundledImplications.L.BundledModularity.lift1 hGA1 hSBg)
  obtain ⟨C₃, hBig⟩ := adequate_conj_SL2_holds
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  intro l _ p F ι R r pp lp' tF hC uF t ppe ur
  obtain ⟨B, hB⟩ := t.fin
  have hB' : ∀ P : Ideal Zb, P.IsMaximal → Off (B.erase p) P → Unram F P R := fun P hP o => by
    by_cases h : (p : Zb) ∈ P
    · exact ur P hP h
    · refine hB P hP fun q hq qp => ?_
      rcases eq_or_ne q p with rfl | ne
      · exact h
      · exact o q (Finset.mem_erase.2 ⟨ne, hq⟩) qp
  have ur' : HoldsAtPlacesOver p fun P => Unram F P r := fun P m h g hg => dual_one t.dual hg.2 (ur P m h g hg)
  obtain ⟨N, fN, near⟩ := near_of t.rep
  obtain ⟨K, E₀, _, U, π', hM, hU1, hU2, rK, sP, nU⟩ := hR l p F N ι r ((B.erase p).erase l) pp lp' tF (by omega) uF t.res
    ppe ur' (by simp) (by simp) fN
  have hFK := hM.gal.1
  have bs := hM.bs
  have imaginaryQuadratic₂ := imagQuadratic_of_base bs
  have fE := imaginaryQuadratic₂.fd
  have gL : GalOver F (K ⊔ E₀) := go_sup hM.gal fun g _ h hh => conj_mem_galois_imaginaryQuadratic imaginaryQuadratic₂ g hh
  have uL := unramIn_sup hM.unr (unramIn_of_SplC hM.spl)
  obtain ⟨rL, -, c, hc, e1, e2⟩ := inertia_preserves_SL2_holds l F (K ⊔ E₀) r (by omega) inferInstance gL uL t.res
  have dL := dual_mono t.dual (Gal_anti gL.1)
  obtain ⟨bg, ir⟩ := hBig l (K ⊔ E₀) R r (by omega) rL dL
  have tg : ModularityLiftingTarget K E₀ U R := tgK RankTwoModularityLifting.uni (by omega) hFK t hB' hU1 near hU2 hM.lv hM.triv bg
    ⟨c, hc, eps_neg e1, red_tr dL hc e2⟩
  obtain ⟨π, lev, fr⟩ := hL l K E₀ ι U π' R bs (by omega) hM.unr hM.spl hM.lv tg hM.lev
    (hM.cg R (dual_mono t.dual (Gal_anti hFK)))
  obtain ⟨B₁, hB₁⟩ := hM.lv.fin
  refine ⟨K, E₀, inferInstance, π, hM.gal, bs.1, imaginaryQuadratic₂, rK, sP, ir, lev.1.1, ⟨insert l B₁, fun P hP off hd => ?_⟩,
    fun P m h => lev.2.1 P m (nU P m h)⟩
  have nU' : P ∉ U := fun h => hB₁ P h fun q hq => off q (Finset.mem_insert_of_mem hq)
  have nl : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) Fact.out
  exact ⟨lev.2.1 P hP nU', fr P hP nU' nl hd⟩
end TotallyRealModularity.AbelianSurfaceAuxiliary
end
end
