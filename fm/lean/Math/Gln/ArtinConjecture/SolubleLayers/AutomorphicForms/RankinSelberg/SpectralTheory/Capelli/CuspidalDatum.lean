import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.DoubleCosetSum
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ConductorAndParameter
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.FixedVectors
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.LocalInduction
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
open NumberField ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
namespace ArtinSoluble.X.A12.CapelliOperator
namespace CuspidalDatum
open Filter
variable {k : DworkFamily.St.Fld} [NumberField k] {n : ℕ}

theorem m_pos (l : UnitaryConverseTheorem.Lev n) (i) : 0 < l.m i := (l.β.surj i).elim fun a h => (l.e i ⟨a, h⟩).pos

open ArtinGaloisProofs.a12_satake WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph in
theorem satakeEigenvalue_heckeGenerator [NeZero n] (v : RamanujanSelberg.Pl k) {t : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) {j} (hj : j ≤ n) :
    sphericalHeckeEigenvalue₂ v t (UnitaryTraceFormula.tk v n j) = UnitaryTraceFormula.ev v n j (Finset.univ.val.map t) := by
  obtain ⟨J, hJ⟩ := ex_reps (v := v) (SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j)))
  obtain ⟨k1, k2, -, h1, h2, e, -⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := n) (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif j hj
  have d : UnitaryTraceFormula.tk v n j = RamanujanSelberg.blockScalarDiagonal j (SymplecticTransfer.unif v) := Units.ext (congrArg Matrix.diagonal (funext fun i => by by_cases h : i.1 < j <;> simp [h]))
  have o : sphericalHeckeEigenvalue₂ v t (UnitaryTraceFormula.tk v n j) = sphericalHeckeEigenvalue₂ v t (SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j))) := by
    rw [d, e, sphericalHeckeEigenvalue₂, QuotientGroup.mk_mul_of_mem _ h2]
    exact finsum_mem_congr (MulAction.orbit_smul (⟨k1, h1⟩ : RamanujanSelberg.KO v n) (QuotientGroup.mk (s := RamanujanSelberg.KO v n) _)) fun _ _ => rfl
  have := (isHeckeEigenfunction_sphericalFunction (v := v) ht).2 j hj J hJ 1
  simp only [one_mul] at this
  rw [o, heckeEigenvalue_eq_sum_sphericalFunction v t _ hJ, this, UnitaryTraceFormula.ev, Finset.esymm_map_val, iwasawaSphericalFunction_of_integral (one_mem _), mul_one, ArtinGaloisProofs.a12_satake.cc, UnitaryTraceFormula.LocalRepresentationTraces.delta (hk := hj)]

theorem exists_cusp {f : RamanujanSelberg.Form k} (s : Sph f.φ) : ∃ P : AutomorphicRepresentationsGL.Cusp k (Fin f.n), (∀ τ, formInfinitesimalCharacter f τ = P.inf τ) ∧
    ∀ v a, (∃ ψ ∈ SatakeSpan f.φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat v ψ a) → AutomorphicTensorProduct.sat (P.loc v) = a := by
  obtain ⟨P, u, l⟩ := RamanujanSelberg.down k f
  have loc (v) := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ P v l).1
  obtain ⟨⟨m, pos, φ, c⟩, rfl : m = f.n, sat, i⟩ := RamanujanSelberg.up k ⟨⟨_, P⟩, f.pos, u⟩
  refine ⟨P, fun τ => ConductorInfCharCompat.infinitesimalCharacter_eq s ⟨φ, Submodule.subset_span ⟨s, c, .of_forall fun v a e => (loc v a e).2 ▸ sat v (loc v a e).1⟩, c.ne, i τ⟩,
    fun v a ⟨ψ, m, n, i⟩ => ?_⟩
  obtain ⟨g, g0⟩ := Function.ne_iff.1 f.cusp.ne
  obtain ⟨Q, -, q⟩ := RamanujanSelberg.down k ⟨f.n, f.pos, ψ, (ArtinGaloisProofs.F8B_cen.cen_main f.cusp s m n).1.1⟩
  have loc' (v) := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ Q v q).1
  obtain rfl : P = Q := ConductorInfCharCompat.eq_of_eventually_satake_eq₂ f.pos ((s.and (ArtinGaloisProofs.F8B_cen.good_of_mem f.cusp s g0 m).sat).mono fun v ⟨⟨a, e⟩, k⟩ =>
    (loc v a e).2.trans (loc' v a (k a e)).2.symm)
  exact (loc' v a i).2

theorem sat_eq (hn : 0 < n) {Sg : Finset (RamanujanSelberg.Pl k)} {t : RamanujanSelberg.Pl k → Fin n → ℂ} {v} (hv : v ∉ Sg) (ht : ∀ i, t v i ≠ 0)
    {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (l.m i))} {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ} {Φ : AutomorphicRepresentationsGL.GA k (Fin n) → R.B.E}
    (hI : TwistedTraceFormula.S.IsInducedRepresentationElement l z R Φ) (hE : ∀ ℓ : R.B.E →L[ℂ] ℂ, EigU Sg t fun a => ℓ (Φ a)) :
    (Finset.univ.val.bind fun i => AutomorphicTensorProduct.sat (((ρ i).twAbs (z i)).loc v)) = Finset.univ.val.map (t v) := by
  have fix (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) (m : SimpleTraceFormula.cp v h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (o : ∀ u, u ≠ v → SimpleTraceFormula.cp u h = 1) (a) : Φ (a * (1, h)) = Φ a := by
    have s := TwistedTraceFormula.HeckeCommutation.inc_spec v (SimpleTraceFormula.cp v h)
    rw [show h = UnitaryTraceFormula.inc v (SimpleTraceFormula.cp v h) from AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
      obtain rfl | ne := eq_or_ne u v
      exacts [s.1.symm, (o u ne).trans (s.2 u ne).symm], UnitaryTraceFormula.InducedLocalComponent.one_inc_eq_finitePlace_embedding]
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ => (hE ℓ v hv).1 _ (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.ge m) a
  have sph := TwistedTraceFormula.S.sphericalOfConstantTerm_holds k n l ρ z R Φ v hI fix
  have sat := TwistedTraceFormula.S.satakeOfConstantTerm_holds k n l ρ z R Φ v (fun j => sphericalHeckeEigenvalue₂ v (t v) (UnitaryTraceFormula.tk v n j)) hI fix fun j _ ℓ a => by
    have e := (hE ℓ v hv).2 (UnitaryTraceFormula.tk v n j) a
    change ∑ᶠ c ∈ MulAction.orbit (RamanujanSelberg.KO v n) (QuotientGroup.mk (s := RamanujanSelberg.KO v n) (UnitaryTraceFormula.tk v n j)), (_ : ℂ) = _ at e
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at e
    refine Eq.trans (finsum_mem_congr (Set.ext fun c => ?_) fun c _ => congrArg (fun a => ℓ (Φ a)) ?_) e
    · exact ⟨fun ⟨u, m, e⟩ => ⟨⟨u, m⟩, e.symm⟩, fun ⟨u, e⟩ => ⟨u, u.2, e.symm⟩⟩
    · rw [← UnitaryTraceFormula.InducedLocalComponent.one_inc_eq_finitePlace_embedding]; exact Prod.ext (mul_one _).symm rfl
  simp only [fun i => TwistedTraceFormula.S.twSat k _ (ρ i) (z i) v (CuspidalDatum.m_pos l i) (sph i)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  by_contra ne
  obtain ⟨j, h⟩ := UnitaryTraceFormula.TwistedDistributionEigensystem.sep_ev (n := n) (w := v) ((Multiset.card_bind _ _).trans ((Finset.sum_congr rfl fun i _ =>
    (Multiset.card_map _ _).trans (BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob _ (CuspidalDatum.m_pos l i) (sph i))).trans (by simpa using UnitaryTraceFormula.InducedLocalComponent.sum_m l fun _ => True))) (by simp) ne
  exact h ((sat _ (Finset.mem_Icc.2 ⟨j.1.succ_pos, j.2⟩)).symm.trans (satakeEigenvalue_heckeGenerator v ht j.2))
end CuspidalDatum

theorem datum (I : ArtinGalois.BaseChangeLemmaOfInputs.In) (FO : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (T : ArtinGalois.AutomorphicAnalyticInputs.Tree) (SG : SatakeG)
    (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] {r : ℕ} (hr : 0 < r) {Sg : Finset (RamanujanSelberg.Pl k)} {x : Dat k} {S : RamanujanSelberg.RealIsobaricSum k}
    (hX : IsDatumOfIsobaricSum Sg r S x) {t : RamanujanSelberg.Pl k → Fin r → ℂ} (ht : ∀ v i, t v i ≠ 0) (hx : ∀ v ∉ Sg, ∀ m, x v m = ∑ i, (t v i)⁻¹ ^ m)
    {l : UnitaryConverseTheorem.Lev r} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (l.m i))} {z : Fin l.β.r → ℂ} {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ} {Φ : AutomorphicRepresentationsGL.GA k (Fin r) → R.B.E}
    (hI : TwistedTraceFormula.S.IsInducedRepresentationElement l z R Φ) (hE : ∀ ℓ : R.B.E →L[ℂ] ℂ, EigU Sg t fun a => ℓ (Φ a)) (τ : k →+* ℂ) :
    (Finset.univ.val.bind fun i => ((ρ i).inf τ).map (· + z i)) =
      Finset.univ.val.bind fun i => (formInfinitesimalCharacter (S.f i) τ).map fun a => -a := by
  choose P inf sat using fun i => CuspidalDatum.exists_cusp (hX.1.2 i)
  suffices e : (Finset.univ.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (CuspidalDatum.m_pos l i)) = Finset.univ.val.map fun i => AutomorphicTensorProduct.cf (P i).dual (S.f i).pos by
    have := congrArg (Multiset.bind · fun π : AutomorphicTensorProduct.CF k => π.f.inf τ) e
    simp only [Multiset.bind_map] at this
    simp only [inf, ← CyclicBaseChange.A.UnitaryCuspFormDual.inf_dual, ← fun i => TwistedTraceFormula.S.twInf k _ (ρ i) (z i) τ (CuspidalDatum.m_pos l i)]
    exact this
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds CyclicBaseChange.Top.inn k _ _ ?_
  filter_upwards [Sg.eventually_cofinite_notMem, Filter.eventually_all.2 fun i => NonSolubleDescent.SatakeConjugation.sat_dual' CyclicBaseChange.Top.inn (P i) (S.f i).pos] with v hv du
  obtain ⟨a, ⟨b, hb, e⟩, h⟩ := hX.2.2.2 v hv
  have ea : a = Finset.univ.val.map fun i => (t v i)⁻¹ := ClassFieldsTheory.D.ps_inj fun m => (h m).symm.trans ((hx v hv m).trans (by rw [Multiset.map_map]; rfl))
  have u (i) : S.x i = 0 := by first | exact hX.1.1 i | exact congrFun hX.1.1 i
  simp only [u, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id'] at e
  simp only [AutomorphicTensorProduct.satI, Multiset.bind_map]
  refine (CuspidalDatum.sat_eq hr hv (ht v) hI hE).trans (Eq.trans ?_ (Multiset.bind_congr fun i _ => ((du i).trans (congrArg _ (sat i v _ (hb i)))).symm))
  rw [← Multiset.map_bind, show Finset.univ.val.bind b = a from e.symm, ea, Multiset.map_map]
  simp only [Function.comp_def, inv_inv]
end ArtinSoluble.X.A12.CapelliOperator
