import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part05
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part18
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part19
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AbelianSurfaceModularity.L
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.L.pacc : T.PAc := AbelianSurfaceModularity.pacc jh (clf wt unramifiedAtLFiniteOrder_holds) cmTypeCharacterExact_holds unramifiedAtLFiniteOrder_holds m1c (FurtherClosedImplications.ModularInductionTensor.modularSumInductionExact_holds hGA1) (FurtherClosedImplications.ModularInductionTensor.second_closed_statement hGA1) (FurtherClosedImplications.ModularInductionTensor.mac hGA1) sol (rational_projective_traces_of_weights unramifiedAtLFiniteOrder_holds wt) inducedUnipotentInertia_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.L.i3c : T.I3c := AbelianSurfaceModularity.i3c ok2 ordinaryDistinguishedPrimes_holds ord pac (FurtherClosedImplications.ModularInductionTensor.L.pacc hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.L.i4c (p : ℕ) (h : T.OrdinaryFontaineMazurAtPrime p) : T.I4c p :=
  have g := exactModularityRankTwoSystem_of_hypotheses big h exact_tensor_product_third_claim unramifiedAtLFiniteOrder_holds pac
  AbelianSurfaceModularity.i4c p ok2 (traceFreePartSquare_of_pieces (noCharacterOverRealField_of wt unramifiedAtLFiniteOrder_holds ord) endomorphismActionPieces_holds ordinaryDistinguishedPrimes_holds) cl (betaCaseModularExact_of p endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) g ordinaryDistinguishedPrimes_holds ord (FurtherClosedImplications.ModularInductionTensor.L.pacc hGA1) (FurtherClosedImplications.ModularInductionTensor.modularSumInductionExact_holds hGA1))
    (gammaCaseExact_of p endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) g ordinaryDistinguishedPrimes_holds ord (FurtherClosedImplications.ModularInductionTensor.L.pacc hGA1) (FurtherClosedImplications.ModularInductionTensor.second_closed_statement hGA1) (gammaCaseCharacterExact_of endomorphismActionPieces_holds h90 invariantCharIsDirichletOnInertia_holds) (quadraticInductionModularExact_of m1c (FurtherClosedImplications.ModularInductionTensor.modularSumInductionExact_holds hGA1)) SystemCharacterData.coefficientIntegralityPurity_holds₂) ordinaryDistinguishedPrimes_holds ord (FurtherClosedImplications.ModularInductionTensor.L.pacc hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.L.final_of (h : ∀ p, T.OrdinaryFontaineMazurAtPrime p) : Final := ef (FurtherClosedImplications.ModularInductionTensor.L.i3c hGA1) (fun p => (FurtherClosedImplications.ModularInductionTensor.L.i4c hGA1) p (h p)) glue ent good finb
end AbelianSurfaceModularity.L
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.FurtherClosedImplications.ModularityImplications.PotentialModularityCases.residualPotentialModularityAtP_of (hC : CurveP) (hT : SolubleTowerTwoPrimes) : ResidualPotentialModularityAtP := by
  obtain ⟨C, hC⟩ := hC
  have mf := (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg)
  have iw := (FurtherClosedImplications.ModularityImplications.iwahoriLevelBaseChange_of hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)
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
theorem _root_.FurtherClosedImplications.ModularityImplications.PotentialModularityCases.potentialModularityLiftAtP_of_residual₂ (h : ResidualPotentialModularityAtP) : PotentialModularityLiftAtP := by
  obtain ⟨C₁, hR⟩ := h
  obtain ⟨C₂, hL⟩ := (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg)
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
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob cf)
open EllipticTateModule (SplC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.PotentialModularityCases.down : Down := by
  intro l _ p F K E₀ _ _ ι R π π' tF tK gK imaginaryQuadratic₂ ru sp rep ir w₂ w' ⟨B, hπ⟩ ⟨B₁, hA⟩ sK P hP hp
  have := tF.2
  have := tK.2
  have fE := imaginaryQuadratic₂.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fd_sup tK.1 imaginaryQuadratic₂.fd }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK imaginaryQuadratic₂).2
  have gL : GalOver F (K ⊔ E₀) := TwoFieldGluing.galOver_sup_imaginaryQuadratic gK imaginaryQuadratic₂
  have hFK := gK.1
  let s : Pl F → Multiset ℂ := fun v => AutomorphicTensorProduct.sat (π.loc v)
  have frF : ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (s (pl F P hP))) := fun P hP o => (hπ P hP o).2
  obtain ⟨σ, W, ex⟩ := PotentialModularityFields₂.exW (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) hFK (le_sup_left : K ≤ K ⊔ E₀) w' ι rep ir frF (B := B ∪ B₁)
    fun P hP o d => by
      obtain ⟨a, f⟩ := hA P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) (d.trans (Gal_anti le_sup_right))
      exact TwoFieldGluing.sphericalWithParameterAt_of_frobH hFK hP (inf_le_left.trans (d.trans (Gal_anti le_sup_left))) a f (frF P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o))
  obtain ⟨A, uA, -, tA, wA, -, sA⟩ := (ClosedImplications.FirstModularityImplications.bcX hGA1) F (K ⊔ E₀) gL.1 π w₂
  have eA : ({cf σ two_pos} : Isob (K ⊔ E₀ : Fld)) = A := by
    refine trEq' _ _ _ (PairingOfInductions.unit_s W.1) uA W.2.1 tA ?_
    obtain ⟨B₂, hB₂⟩ := W.2.2.2
    refine ⟨B ∪ B₂, fun P hP o d => ?_⟩
    have e₁ := (hB₂ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) d).2
    have e₂ := (sA P hP (hπ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)).1 (inf_le_left.trans d)).2
    have e₃ : sI {cf σ two_pos} P hP = sI A P hP := (Bx.satI_singleton₂ σ two_pos _).trans (e₁.trans e₂.symm)
    exact congrArg Multiset.sum e₃
  subst eA
  refine (FurtherClosedImplications.ModularityImplications.SphericalDescent₂.sph_down hGA1) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.FirstModularityImplications.adj hGA1) gL w₂.1 W.1 wA hP
    (fun g hg => mem_Gal_sup.2 ⟨ru P hP hp hg, sp P hP hp (Ine_le_Dec P hg.1)⟩) fun Q hQ e => ?_
  have hpQ : (p : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q p).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P p).2 hp)
  exact (ex Q hQ (sK Q hQ hpQ) fun g hg => mem_Gal_sup.2 ⟨hg.2, sp Q hQ hpQ hg.1⟩).1
namespace SphericalDescentParameters
end SphericalDescentParameters
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.PotentialModularityCases.par : Par := by
  intro l _ F _ ι R π tF rep ir w ⟨B, hπ⟩ P hP hl hS
  have := tF.2
  have := tF.1
  obtain ⟨R', rep', ss', fr'⟩ := (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) F π l ι w
  have sq : ∀ P hP, (l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι F P R' (hp2 π P hP) := fun P hP hl ⟨_, s⟩ => fr' P hP hl s
  have f₁ : AutomorphicRepresentationsGL.HasFr F ι (gen R) (PrimeCyclicDescent.tf π) := ⟨B, fun P hP o => by
    have f := (hπ P hP o).2
    exact ⟨PrimeCyclicDescent.unr_gen f.1, fun φ h => by rw [PrimeCyclicDescent.polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have f₂ : AutomorphicRepresentationsGL.HasFr F ι (gen R') (PrimeCyclicDescent.tf π) := ⟨insert l B, fun P hP o => by
    have f := sq P hP (o l (by simp) Fact.out) (hπ P hP (PotentialModularityFields₂.off_mono (Finset.subset_insert _ _) o)).1
    exact ⟨PrimeCyclicDescent.unr_gen f.1, fun φ h => by rw [PrimeCyclicDescent.polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have Y := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) 2 l F ι (gen R) (gen R') (PrimeCyclicDescent.tf π) inferInstance
    (AutomorphicRepresentationsGL.isRep_genericFibre rep) (AutomorphicRepresentationsGL.isRep_genericFibre rep') (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen ir)) ss' f₁ f₂
  have f := sq P hP hl hS
  refine ⟨fun g hg => ?_, fun φ h => ?_⟩
  · have e₂ := SphericalDescentParameters.one_of_iso Y hg.2 (PrimeCyclicDescent.unr_gen f.1 g hg)
    have h₃ : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (R g) =
        Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) 1 := by rw [map_one]; exact e₂
    exact Units.ext (Matrix.ext fun i j => SphericalDescentParameters.inj (congrArg (fun x : GL (Fin 2) (Ql l) => x.val i j) h₃))
  · exact (congrArg (Polynomial.map ι.toRingHom) (SphericalDescentParameters.charpoly_eq_of_iso₂ Y (inv_mem h.1))).symm.trans (f.2 φ h)
end TotallyRealModularity.AbelianSurfaceAuxiliary
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.FurtherClosedImplications.ModularInductionTensor.fontaineMazur_ordinary_exact_of (hG : TotallyRealModularity.AbelianSurfaceAuxiliary.PotentialModularityLiftAtP) (hD : TotallyRealModularity.AbelianSurfaceAuxiliary.Down) (hP : TotallyRealModularity.AbelianSurfaceAuxiliary.Par) (hK : TotallyRealModularity.AbelianSurfaceAuxiliary.Ker) (p : ℕ) : T.OrdinaryFontaineMazurAtPrime p := by
  obtain ⟨C0, f0⟩ := (FurtherClosedImplications.ModularInductionTensor.fontaineMazurOrdinary_of_shape hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.fontaineMazur_ordinary_unramified hGA1 hCoh hSBg) TotallyRealModularity.shapeO TotallyRealModularity.FontaineLaffaille.ordBox
  obtain ⟨C1, f1⟩ := (FurtherClosedImplications.ModularityImplications.fontaineMazur_ordinary_unramified hGA1 hCoh hSBg)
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
