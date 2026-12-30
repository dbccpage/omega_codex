import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CochainTensorDecomposition
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SystemsAreIsobaric
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.OccurrenceInCohomology.Comparison
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter
open scoped Classical
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology (TS)
noncomputable section
namespace ArtinGaloisProofs.IsotypicCochainTensor

theorem mapDomain_sum {M N R ι : Type} [Semiring R] (f : M → N) (s : Finset ι) (x : ι → MonoidAlgebra R M) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, x i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add, ih]

theorem eq_esymm' {a b : Multiset ℂ} {n : ℕ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ k ∈ Finset.Icc 1 n, a.esymm k = b.esymm k) : a = b := ArtinGaloisProofs.l1a.eq_esymm ha hb h

theorem heckeElement_eq_diagonal_uniformizer₂ {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (n k : ℕ) :
    UnitaryTraceFormula.tk w n k = RamanujanSelberg.blockScalarDiagonal k (SymplecticTransfer.unif w) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, RamanujanSelberg.blockScalarDiagonal]
  by_cases h : a = b
  · subst h; by_cases h' : a.val < k <;> simp [h']
  · simp [h]

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.HarmonicCochainModel in
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI in
theorem pi_sat {B : Base} (D : Datum B) {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) (w : RamanujanSelberg.Pl D.K) (hw : w ∉ M.S0)
    (hc : (A w).card = M.n + 1) : RamanujanSelberg.satR M.Pi w = A w := by
  obtain ⟨y, hy0, hyK, hyT⟩ := M.eig w
  obtain ⟨J, hJ, hK, hJw⟩ := M.hLev.prod
  obtain ⟨J', -, hJ'w, hχ⟩ := M.hLev.ker
  have hfix : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (M.n + 1)), (M.Pi.loc w).π z y = y := fun z hz => by
    have hm : localToAdelicGL w z ∈ M.L.K := hK ▸ AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J (hJw w hw ▸ hz)
    rw [hyK z hm, hχ ⟨_, hm⟩ (AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J' (hJ'w w hw ▸ hz))]
    simp
  obtain ⟨hgood, hisl, hsph, huniq⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds D.K (M.n + 1) M.Pi w
  obtain ⟨α, hα⟩ := hsph.1 ⟨y, hy0, hfix⟩
  rw [huniq α hα]
  refine eq_esymm' (by simp [AutomorphicRepresentationsGL.ms]) hc fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  obtain ⟨hKO, -, -, hh⟩ := RamanujanSelberg.hkL D.K (M.n + 1) w
  obtain ⟨hfin, hsum⟩ := hh (SymplecticTransfer.unif w) (ArtinGaloisProofs.l1a.unif_isUniformizer D w) k hk2
  have e := hsum (M.Pi.loc w) α y hα (hKO ▸ hfix)
  rw! [hKO, ← heckeElement_eq_diagonal_uniformizer₂] at e hfin
  let p : {v // v ∉ M.S0} × Fin (M.n + 1) := (⟨w, hw⟩, ⟨k - 1, by omega⟩)
  have hs := M.sph p
  have hkk : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  unfold AutomorphicCohomology.ActsAsSphericalHeckeOperator at hs
  simp only [p, hkk] at hs
  have e' := hyT (MvPolynomial.X p) (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (M.n + 1))) (UnitaryTraceFormula.tk w (M.n + 1) k)) (by
    rw [ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hfin, mapDomain_sum]
    rw [ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hfin] at hs
    simp only [MonoidAlgebra.mapDomain_single, MonoidHom.id_apply]
    exact hs)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at e
  rw [ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, LinearMap.sum_apply] at e'
  simp only [Representation.asAlgebraHom_single, one_smul, MonoidHom.id_apply] at e'
  have e2 := e.symm.trans e'
  have h3 := smul_left_injective ℂ hy0 e2
  simp only [thA, MvPolynomial.aeval_X, ArtinGalois.CohomologicalHeckeSystems.ev, p, hkk, M.hN] at h3
  exact mul_left_cancel₀ (pow_ne_zero _ (by
    have : 0 < RamanujanSelberg.q w := by
      unfold RamanujanSelberg.q
      exact_mod_cast Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast (Real.sqrt_pos.2 this).ne')) h3

open ArtinGalois.HarmonicCochainModel in
theorem transport {K : Type} [Field K] [NumberField K] {n m : ℕ} (h : n = m + 1) (f : RamanujanSelberg.Form K) (hn : f.n = n)
    (A : RamanujanSelberg.Pl K → Multiset ℂ) (hA : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w f.φ (A w)) (π : AutomorphicRepresentationsGL.Cusp K (Fin (m + 1)))
    (hπ : ∀ᶠ w in cofinite, RamanujanSelberg.satR π w = A w) {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n)
    (hσ : ArtinGalois.Aut.Loc w (hn ▸ f.φ) σ) :
    ∃ E : σ.V ≃ₗ[ℂ] (π.loc w).Y, ∀ g a, E (σ.π g a) = (π.loc w).π (cG h _ g) (E a) := by
  obtain ⟨p, hp, φ, hφ⟩ := f
  change p = n at hn
  subst hn
  subst h
  obtain ⟨π', -, hL⟩ := RamanujanSelberg.down K ⟨m + 1, hp, φ, hφ⟩
  obtain ⟨E, hE⟩ := ArtinGaloisProofs.FlathLocalFixedLines.loc_link hp hσ hL
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hA, hπ] with u h1 h2
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K (m + 1) φ π' u hL).1 _ h1).2, h2]
  obtain ⟨E', hE'⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds K (m + 1) π' π hp hsat w).1
  refine ⟨E.trans E', fun g a => ?_⟩
  have hc : cG (rfl : m + 1 = m + 1) (w.adicCompletion K) g = g := Units.ext (by ext; simp [cG])
  rw [hc]
  exact (congrArg E' (hE g a)).trans (hE' _ _)

end ArtinGaloisProofs.IsotypicCochainTensor
