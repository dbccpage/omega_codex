import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedFamilyDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
noncomputable section
namespace ArtinSoluble.L.Fix
open Polynomial IsLocalRing
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem Cyc HeckeBaseChangeHom₃ PadicCoefficientRing₂ WeightAlgebra)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝓦 : FamilySystem p} [∀ i, B.Over (𝓦.D i).K.toSubgroup]

section
variable {D D' : ArtinSoluble.R.Setting p} {k : PadicCoefficientRing₂ p} {m m' : ℕ}
instance (Y : ArtinGalois.ReciprocityTheoremAssembly.Fam D k m) : PComplete p Y.TW := by
  refine .of_mem (maximalIdeal _) fun h => ?_
  obtain ⟨-, -, -, _, hi⟩ := Y.cover
  have := Y.loc
  have h1 : IsUnit (p : Y.T) := .of_map (algebraMap Y.T Y.TW) _ (by rwa [map_natCast])
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have h2 : IsUnit (p : WeightAlgebra k m) := .of_map (algebraMap _ Y.T) _ (by rwa [map_natCast])
  have h3 : IsUnit (p : k.O) := by simpa using h2.map MvPowerSeries.constantCoeff
  have h4 := eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (maximalIdeal k.O))
  exact h4.ge PadicInt.p_nonunit (by rwa [map_natCast])

instance instIsLocalHomTWRingHomBW {Y : ArtinGalois.ReciprocityTheoremAssembly.Fam D k m} {Y' : ArtinGalois.ReciprocityTheoremAssembly.Fam D' k m'} {s} (β : HeckeBaseChangeHom₃ Y' Y s) : IsLocalHom β.bW := β.locW

def LimitHeckePolynomial (Y : ArtinGalois.ReciprocityTheoremAssembly.Fam D k m) (w : Place p) : Y.TW[X] := (Y.H w).map (algebraMap _ _)
abbrev piK {f : ℕ} (C : Cyc D.F f) : D.GK →* Ups f := C.π.comp (Subgroup.inclusion D.K_le_F)
end

variable (𝓦) in
structure MoreLaws : Prop where
  refl : ∀ i, ∃ g ∈ (𝓦.D i).F, (complexConjugation p)⁻¹ * g ∈ (𝓦.D i).K ∧ (𝓦.D i).IsNontrivialInGamma (g ^ 2) ∧ eps p (g ^ 2) = 1
  conj_dual : ∀ i k γ (h : γ ∈ (𝓦.D i).F), γ ∉ (𝓦.D i).E.E → ∀ g g' : (𝓦.D i).GK, (g' : 𝔾 p) = γ * g * γ⁻¹ →
    (𝓦.ρ i k).poly g' = (𝓦.ρ i k).poly g⁻¹
  pow : ∀ {i' i} (h : 𝓦.le i' i) k j β, 𝓦.isBC h k j β → ∀ w ∉ (𝓦.D i).R, w.IsMoving →
    ∀ e, w.resDeg (𝓦.D i').K = e * w.resDeg (𝓦.D i).K → ArtinGalois.ReciprocityTheoremAssembly.PowRoots p e ((𝓦.X i k j).H w) (((𝓦.Y i' k).H w).map β.b)

variable (B 𝓦) in
structure Imports where
  Θ : ∀ i k (S : Lev (𝓦.D i).K), 𝔸 B (𝓦.Y i k).TW S
  normRel : ∀ i k, NormRel (𝓦.D i) (Θ i k) (LimitHeckePolynomial (𝓦.Y i k)) 1
  through : ∀ i k, Through (𝓦.D i) (Θ i k)
  kolyvaginClassOriginOfIsPivot : ∀ i k γ, IsPivot B (𝓦.D i) (𝓦.ρ i k) γ → KolyvaginClassOrigin (𝓦.D i) (Θ i k) (LimitHeckePolynomial (𝓦.Y i k)) ((𝓦.ρ i k).map (algebraMap _ _)) γ
  seed : ∀ {i' i} (h : 𝓦.le i' i) (hK : (𝓦.D i').K ≤ (𝓦.D i).K) k n (C : Cyc (𝓦.D i).F (p ^ n)), C.Cuts (𝓦.D i').F →
    (∀ v ∈ pPlaces p, C.Split v) →
    ∃ t : Twisted (𝓦.D i) hK (piK C) C.Z (Θ i' k) (LimitHeckePolynomial (𝓦.Y i' k)) (𝓦.bc h k).bW (LimitHeckePolynomial (𝓦.Y i k)),
      ∀ S : Lev (𝓦.D i).K, (𝓦.D i).IsGoodModulus S.S →
        Associated (atChar S (.id _) 1 (t.Θ S)) (Θ i k S * eul B (LimitHeckePolynomial (𝓦.Y i k)) S C.Z)
  desc : ∀ {i' i} (h : 𝓦.le i' i) (hK : (𝓦.D i').K ≤ (𝓦.D i).K) k n (C : Cyc (𝓦.D i).F (p ^ n)), C.Cuts (𝓦.D i').F →
    (∀ v ∈ pPlaces p, C.Split v) → ∀ j β, 𝓦.isBC h k j β → (𝓦.X i k j).lev ⊆ C.Z →
    ∃ t : Twisted (𝓦.D i) hK (piK C) C.Z (Θ i' k) (LimitHeckePolynomial (𝓦.Y i' k)) β.bW (LimitHeckePolynomial (𝓦.X i k j)),
      ∀ S : Lev (𝓦.D i).K, (𝓦.D i).IsGoodModulus S.S → ∀ z ∈ C.Z, ∀ φ : (𝓦.D i).GK, z.IsFrob (𝓦.D i).K φ →
      ∀ (η : Ups (p ^ n) →* (𝓦.cf k).Oˣ) E, 𝓦.eul i k j z (η.comp (piK C)) E →
        at' B S φ (E.map (algebraMap _ (𝓦.X i k j).TW)) ∣
          atChar S (.id _) ((Units.map ((algebraMap _ (𝓦.X i k j).TW).comp (𝓦.X i k j).coefficientToHeckeAlgebra).toMonoidHom).comp η) (t.Θ S)

end ArtinSoluble.L.Fix
