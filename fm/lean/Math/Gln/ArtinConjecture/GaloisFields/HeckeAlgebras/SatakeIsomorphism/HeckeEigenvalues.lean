import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.SphericalUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.ParahoricCells
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_satake
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

def cc (v : Pl F) (t : Fin n → ℂ) (r : ℕ) : ℂ :=
  (δnh v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n r)) : ℂ) * ∑ S ∈ powersetCard r univ, ∏ i ∈ S, t i

theorem cc_ne {t : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) : cc v t n ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast (δnh_pos _).ne') ?_
  rw [show powersetCard n (univ : Finset (Fin n)) = {univ} by simpa using powersetCard_self (univ : Finset (Fin n)),
    sum_singleton]
  exact prod_ne_zero_iff.2 fun i _ => ht i

theorem isHeckeEigenfunction_sphericalFunction [NeZero n] {t : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) : IsHeckeEigenfunction₂ (cc v t) (iwasawaSphericalFunction (v := v) t) := by
  obtain ⟨z, rfl⟩ := UnitarySimilitudeShimura.HeckeOperatorPowers.ex_z (v := v) ht
  refine ⟨fun g k hk => (isPhi_iwasawaSphericalFunction _).right k hk g, fun r hr J hJ y => ?_⟩
  have hm : AutomorphicRepresentationsGL.HeckeM (SimpleTraceFormula.Iw.RP v z) (SimpleTraceFormula.Iw.al v z) :=
    ⟨SimpleTraceFormula.Iw.sph_RP, z, ⟨SimpleTraceFormula.Iw.PS v z, le_rfl, SimpleTraceFormula.Iw.principalSeries_rightInvariant, AutomorphicComparison.quo_self SimpleTraceFormula.Iw.principalSeries_rightInvariant⟩, fun _ => rfl⟩
  have e := congrArg (fun f : (SimpleTraceFormula.Iw.RP v z).Y => SimpleTraceFormula.Iw.ε (f.1 y))
    (UnitarySimilitudeShimura.HeckePolynomialTransfer.sat_rep hm hr hJ (UnitarySimilitudeShimura.HeckeOperatorPowers.sp v z) (fun k hk => UnitarySimilitudeShimura.HeckeOperatorPowers.sphericalVector_mem_fixed k hk))
  have e1 : ∀ x, SimpleTraceFormula.Iw.ε (((SimpleTraceFormula.Iw.RP v z).π x (UnitarySimilitudeShimura.HeckeOperatorPowers.sp v z)).1 y) = iwasawaSphericalFunction (SimpleTraceFormula.Iw.al v z) (y * x) :=
    fun x => UnitarySimilitudeShimura.HeckeOperatorPowers.sphericalVector_val (y * x)
  have h1 : ∀ (s : Finset (GL (Fin n) (Fv F v))) (f : GL (Fin n) (Fv F v) → (SimpleTraceFormula.Iw.RP v z).Y),
      SimpleTraceFormula.Iw.ε ((∑ x ∈ s, f x).1 y) = ∑ x ∈ s, SimpleTraceFormula.Iw.ε ((f x).1 y) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact map_zero SimpleTraceFormula.Iw.ε
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih, ← map_add]; rfl
  have h2 : ∀ (c : ℂ) (f : (SimpleTraceFormula.Iw.RP v z).Y), SimpleTraceFormula.Iw.ε ((c • f).1 y) = c * SimpleTraceFormula.Iw.ε (f.1 y) := fun c f => by
    rw [← smul_eq_mul, ← map_smul]; rfl
  rw [h1, h2, UnitarySimilitudeShimura.HeckeOperatorPowers.sphericalVector_val] at e
  simp only [e1] at e
  rw [e, cc]

theorem hecke_J {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ}
    (hφ : ∀ k ∈ RamanujanSelberg.KO w n, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding w k) = φ g) {g0 t k1 k2 : GL (Fin n) (w.adicCompletion K)}
    {J : Finset (GL (Fin n) (w.adicCompletion K))} (h1 : k1 ∈ RamanujanSelberg.KO w n) (h2 : k2 ∈ RamanujanSelberg.KO w n)
    (e : g0 = k1 * t * k2) (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w n) t J) (x : RamanujanSelberg.G K n) :
    RamanujanSelberg.hecke w g0 φ x = ∑ h ∈ J, φ (x * RamanujanSelberg.finitePlaceEmbedding w h) := by
  unfold RamanujanSelberg.hecke
  rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq h1 h2 e hJ, finsum_mem_coe_finset, Finset.sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ)]
  refine Finset.sum_congr rfl fun h _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w n) h
  rw [hk, map_mul, ← mul_assoc, hφ _ k.2]

theorem Ef_of_sat {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} {t : Fin n → ℂ}
    (hS : RamanujanSelberg.Sat w φ (univ.val.map t)) (x : RamanujanSelberg.G K n) :
    IsHeckeEigenfunction₂ (v := w) (cc w t) (fun y => φ (x * RamanujanSelberg.finitePlaceEmbedding w y)) := by
  have hφ := hS.2.1
  refine ⟨fun g k hk => ?_, fun r hr J hJ y => ?_⟩
  · show φ (x * RamanujanSelberg.finitePlaceEmbedding w (g * k)) = φ (x * RamanujanSelberg.finitePlaceEmbedding w g)
    rw [map_mul, ← mul_assoc, hφ k (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk)]
  · obtain ⟨k1, k2, -, h1, h2, e, -⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := n) (SymplecticTransfer.unif w) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif r hr
    have := hS.2.2 (SymplecticTransfer.unif w) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif r hr (x * RamanujanSelberg.finitePlaceEmbedding w y)
    rw [hecke_J hφ h1 h2 e (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ)] at this
    simp only [map_mul, ← mul_assoc]
    rw [this, cc, Finset.esymm_map_val, RamanujanSelberg.HeckeCosetSatake.delta r hr]
    push_cast; ring

theorem hecke_eq {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} {t : Fin n → ℂ}
    (hS : RamanujanSelberg.Sat w φ (univ.val.map t)) (ht : ∀ i, t i ≠ 0) (g : GL (Fin n) (w.adicCompletion K))
    {J : Finset (GL (Fin n) (w.adicCompletion K))} (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) g J) (x : RamanujanSelberg.G K n) :
    RamanujanSelberg.hecke w g φ x = φ x * ∑ h ∈ J, iwasawaSphericalFunction (v := w) t h := by
  have hφ := hS.2.1
  rw [hecke_J hφ (one_mem _) (one_mem _) (by group : g = 1 * g * 1) (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ)]
  have s1 : iwasawaSphericalFunction (v := w) t 1 = 1 := iwasawaSphericalFunction_of_integral (one_mem _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have s : ∀ h : GL (Fin 0) (w.adicCompletion K), h = 1 := fun h => Units.ext (Subsingleton.elim _ _)
    simp only [s, map_one, mul_one, s1, sum_const, nsmul_eq_mul]; ring
  · haveI : NeZero n := ⟨hn.ne'⟩
    have hA := Ef_of_sat hS x
    have hB := isHeckeEigenfunction_sphericalFunction (v := w) ht
    have u := uniq (cc_ne ht) hA hB g
    rw [fib' hA.1 hJ, fib' hB.1 hJ]
    simp only [map_one, mul_one, s1, one_mul] at u
    rw [u]; ring

end ArtinGaloisProofs.a12_satake
