import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.SmoothingBoundedKey
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodCombinatorics
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.OpenCell
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def thT (v : RamanujanSelberg.Pl k) : GL (Fin r) (v.adicCompletion k) ≃* GL (Fin r) (v.adicCompletion k) where
  toFun := SymplecticTransfer.invTranspose
  invFun := SymplecticTransfer.invTranspose
  left_inv := SymplecticTransfer.E5.invTranspose_invTranspose
  right_inv := SymplecticTransfer.E5.invTranspose_invTranspose
  map_mul' := SymplecticTransfer.E5.invTranspose_mul

theorem orbit_dbl {G : Type} [Group G] (K : Subgroup G) (z a b : G) (ha : a ∈ K) (hb : b ∈ K) :
    MulAction.orbit K ((a * z * b : G) : G ⧸ K) = MulAction.orbit K ((z : G) : G ⧸ K) := by
  apply MulAction.orbit_eq_iff.mpr
  refine ⟨⟨a, ha⟩, ?_⟩
  show a • ((z : G) : G ⧸ K) = ((a * z * b : G) : G ⧸ K)
  rw [MulAction.Quotient.smul_mk]
  exact (QuotientGroup.eq.mpr (by simpa [mul_assoc] using hb)).symm

theorem deg_inv (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    (MulAction.orbit (RamanujanSelberg.KO v r) ((g⁻¹ : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r)).ncard =
      (MulAction.orbit (RamanujanSelberg.KO v r) ((g : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r)).ncard := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  have hK : ∀ x, thT v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r) ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r) := fun x =>
    ⟨fun h => by
      have h2 := LocalHarmonicAnalysis.RankinSelbergGammaFactors.inverseTranspose_mem_integralGL (show SymplecticTransfer.invTranspose x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r) from h)
      rwa [SymplecticTransfer.E5.invTranspose_invTranspose] at h2,
     fun h => LocalHarmonicAnalysis.RankinSelbergGammaFactors.inverseTranspose_mem_integralGL h⟩
  rw [CyclicBaseChange.A.DistinguishedPeriods.card_hom (thT v) hK (rfl : thT v g = SymplecticTransfer.invTranspose g)]
  obtain ⟨a, ha, t, b, hb, rfl⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
  have e : SymplecticTransfer.invTranspose (a * SymplecticTransfer.dg t * b) = (SymplecticTransfer.invTranspose a * b) * (a * SymplecticTransfer.dg t * b)⁻¹ * (a * SymplecticTransfer.invTranspose b) := by
    rw [SymplecticTransfer.E5.invTranspose_mul, SymplecticTransfer.E5.invTranspose_mul, CyclicBaseChange.A.DistinguishedPeriods.invTranspose_diagonal]; group
  show _ = (MulAction.orbit _ ((SymplecticTransfer.invTranspose (a * SymplecticTransfer.dg t * b) : GL (Fin r) (AdelicSymplecticBasics.Fv k v)) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin r))).ncard
  rw [e, orbit_dbl _ _ _ _ (mul_mem (LocalHarmonicAnalysis.RankinSelbergGammaFactors.inverseTranspose_mem_integralGL ha) hb) (mul_mem ha (LocalHarmonicAnalysis.RankinSelbergGammaFactors.inverseTranspose_mem_integralGL hb))]

theorem out_dbl (v : RamanujanSelberg.Pl k) (z : GL (Fin r) (v.adicCompletion k)) (c : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)
    (hc : c ∈ MulAction.orbit (RamanujanSelberg.KO v r) ((z : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r)) :
    ∃ a ∈ RamanujanSelberg.KO v r, ∃ b ∈ RamanujanSelberg.KO v r, c.out = a * z * b := by
  obtain ⟨m, rfl⟩ := hc
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) (m.1 * z)
  refine ⟨m.1, m.2, κ.1, κ.2, ?_⟩
  have e : m • ((z : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r) =
      ((m.1 * z : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r) := rfl
  show Quotient.out (m • ((z : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r)) = _
  rw [e, hκ]

theorem int_l2 {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * star (g x)) μ := by
  have := hf.integrable_mul (q := 2) hg.star
  exact this

def Ifn (Z : Fix k r) (u u' : RamanujanSelberg.G k r → ℂ) (v : RamanujanSelberg.Pl k) (z : GL (Fin r) (v.adicCompletion k)) : ℂ :=
  ∫ x in Z.D, u x * star (u' (x * RamanujanSelberg.finitePlaceEmbedding v z)) ∂Z.μ

theorem fnAdj : ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements.FnAdj := by
  intro hSat hSp hK hA k _ _ _ r Z hr Sg v hv g u u' hu hu'
  let I := Ifn Z u u' v
  have hIr : ∀ z κ, κ ∈ RamanujanSelberg.KO v r → I (z * κ) = I z := by
    intro z κ hκ
    show ∫ x in Z.D, u x * star (u' (x * RamanujanSelberg.finitePlaceEmbedding v (z * κ))) ∂Z.μ = ∫ x in Z.D, u x * star (u' (x * RamanujanSelberg.finitePlaceEmbedding v z)) ∂Z.μ
    simp only [map_mul, ← mul_assoc, hu'.2.2.1 v hv κ hκ]
  have hIl : ∀ z κ, κ ∈ RamanujanSelberg.KO v r → I (κ * z) = I z := by
    intro z κ hκ
    show ∫ x in Z.D, u x * star (u' (x * RamanujanSelberg.finitePlaceEmbedding v (κ * z))) ∂Z.μ = ∫ x in Z.D, u x * star (u' (x * RamanujanSelberg.finitePlaceEmbedding v z)) ∂Z.μ
    have := int_mul_right Z (fun x => u x * star (u' (x * RamanujanSelberg.finitePlaceEmbedding v z)))
      (fun γ x => by simp only [mul_assoc, hu.2.1, hu'.2.1]) (RamanujanSelberg.finitePlaceEmbedding v κ)
    rw [← this]
    congr 1; funext x
    rw [hu.2.2.1 v hv κ hκ, map_mul, mul_assoc]
  have hId : ∀ a z b, a ∈ RamanujanSelberg.KO v r → b ∈ RamanujanSelberg.KO v r → I (a * z * b) = I z := fun a z b ha hb => by
    rw [hIr _ _ hb, hIl _ _ ha]
  have hLt : ∀ c ∈ (orbit_finite v g).toFinset,
      ∫ x in Z.D, u (x * RamanujanSelberg.finitePlaceEmbedding v c.out) * star (u' x) ∂Z.μ = I g⁻¹ := by
    intro c hc
    have h1 := int_mul_right Z (fun x => u (x * RamanujanSelberg.finitePlaceEmbedding v c.out) * star (u' x))
      (fun γ x => by simp only [mul_assoc, hu.2.1, hu'.2.1]) (RamanujanSelberg.finitePlaceEmbedding v c.out⁻¹)
    rw [← h1]
    obtain ⟨a, ha, b, hb, e⟩ := out_dbl v g c ((Set.Finite.mem_toFinset _).mp hc)
    have h2 : I c.out⁻¹ = I g⁻¹ := by
      rw [e, mul_inv_rev, mul_inv_rev, ← mul_assoc]
      exact hId _ _ _ (inv_mem hb) (inv_mem ha)
    rw [← h2]
    show _ = ∫ x in Z.D, u x * star (u' (x * RamanujanSelberg.finitePlaceEmbedding v c.out⁻¹)) ∂Z.μ
    congr 1; funext x
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hL : ∫ x in Z.D, RamanujanSelberg.hecke v g u x * star (u' x) ∂Z.μ = (orbit_finite v g).toFinset.card • I g⁻¹ := by
    rw [hecke_eq]
    simp only [Finset.sum_mul]
    rw [integral_finset_sum _ (fun c _ =>
      int_l2 (memLp_mul_right Z u hu.1 hu.2.1 hu.2.2.2 (RamanujanSelberg.finitePlaceEmbedding v c.out)) hu'.2.2.2)]
    have hterm : ∀ c ∈ (orbit_finite v g).toFinset,
        ∫ x in Z.D, u (x * RamanujanSelberg.finitePlaceEmbedding v c.out) * star (u' x) ∂Z.μ = I g⁻¹ := by
      intro c hc
      exact hLt c hc
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
  have hR : ∫ x in Z.D, u x * star (RamanujanSelberg.hecke v g⁻¹ u' x) ∂Z.μ =
      (orbit_finite v g⁻¹).toFinset.card • I g⁻¹ := by
    rw [hecke_eq]
    simp only [star_sum, Finset.mul_sum]
    rw [integral_finset_sum _ (fun c _ =>
      int_l2 hu.2.2.2 (memLp_mul_right Z u' hu'.1 hu'.2.1 hu'.2.2.2 (RamanujanSelberg.finitePlaceEmbedding v c.out)))]
    have hterm : ∀ d ∈ (orbit_finite v g⁻¹).toFinset,
        ∫ x in Z.D, u x * star (u' (x * RamanujanSelberg.finitePlaceEmbedding v d.out)) ∂Z.μ = I g⁻¹ := by
      intro d hd
      obtain ⟨a, ha, b, hb, e⟩ := out_dbl v g⁻¹ d ((Set.Finite.mem_toFinset _).mp hd)
      show I d.out = I g⁻¹
      rw [e]
      exact hId _ _ _ ha hb
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
  rw [hL, hR, ← Set.ncard_eq_toFinset_card _ (orbit_finite v g), ← Set.ncard_eq_toFinset_card _ (orbit_finite v g⁻¹),
    deg_inv]

theorem xCalc_of_link (hL : ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements.Link) : ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.HeckeCalculusInput :=
  xCalc_of_parts heckeBoundedOnSphericalL2_holds fnAdj fnR smoothingCommutesHecke_holds hL

end ArtinGaloisProofs.ClosedSpanOperatorsKey
