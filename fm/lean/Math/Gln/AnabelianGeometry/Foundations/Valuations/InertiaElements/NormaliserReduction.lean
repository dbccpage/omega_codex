import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.InertiaNormaliserStatements
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.PowerRelations

noncomputable section

namespace PadicSections
namespace G

def InertiaLocalStructure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K']
    [Algebra F K'], B.IsFunField F K' →
    ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (ta : HE.GK K'),
    r.Prime → r ≠ p → s ≠ ⊤ → HE.IsProLElement r ta → HE.InertAt ta s →
    ∃ (ta' ph : HE.GK K') (n : ℕ), HE.IsProLElement r ta' ∧ HE.InertAt ta' s ∧
      (∀ x, HE.InertAt x s → HE.IsProLElement r x → ∃ g, HE.InertAt g s ∧
        g * x * g⁻¹ ∈ closure (Subgroup.zpowers ta' : Set (HE.GK K'))) ∧
      ta ∈ closure (Subgroup.zpowers ta' : Set (HE.GK K')) ∧
      (∀ c ∈ HE.kSet (K := K') p, ta' c = c) ∧
      HE.Fr p ph s n ∧ ph * ta' * ph⁻¹ = ta' ^ (p ^ n)

def RatFuncNormalizerProperty : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) [Fact r.Prime], r ≠ p →
    PowerConjugateInInertia p (RatFunc (ZMod p)) r ∧ NormalizerFixesFixedPlaces (RatFunc (ZMod p)) r

theorem inertialPairOfNontrivialImage_of_normalizer (hN : RatFuncNormalizerProperty) (hL : InertiaLocalStructure) : InertialPairOfNontrivialImage := by
  intro p l _ hl hpl F K' _ _ _ _ _ hK th a hin r s ta hr hrp hs hpro hta hth
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨ta', ph, n, hP, hI, hSyl, hmem, hconst, hFr, hrel⟩ :=
    hL p F K' hK r s ta hr hrp hs hpro hta
  obtain ⟨hN1, hNo⟩ := hN p r hrp
  have hrelx : th ph * th ta' * (th ph)⁻¹ = th ta' ^ (p ^ n) := by
    rw [← map_inv, ← map_mul, ← map_mul, hrel, map_pow]
  have hcl : th ta ∈ closure (Subgroup.zpowers (th ta') : Set (HE.GK (RatFunc (ZMod p)))) := by
    have h1 := image_closure_subset_closure_image (f := th) hin.cont ⟨ta, hmem, rfl⟩
    rwa [← Subgroup.coe_map, MonoidHom.map_zpowers] at h1
  have hx1 : th ta' ≠ 1 := by
    haveI := krullTopology_t2 (K := RatFunc (ZMod p)) (L := HE.Cl (RatFunc (ZMod p)))
    intro h
    apply hth
    rw [h, Subgroup.zpowers_one_eq_bot, Subgroup.coe_bot, closure_singleton] at hcl
    exact hcl
  have hPx : HE.IsProLElement r (th ta') := by
    intro N hN'
    obtain ⟨k, hk⟩ := hP (N.comap th) (hN'.preimage hin.cont)
    refine ⟨k, ?_⟩
    rw [← map_pow]; exact hk
  have hbar : th ta' ∈ HE.barPart (K := RatFunc (ZMod p)) p ⊤ :=
    ⟨Subgroup.mem_top _, (hin.ker ta').mpr hconst⟩
  have hpr := isConjugateAdicPower_of_conj_eq_pow r (th ta') (th ph) (p ^ n) hrelx
  have hn1 : 1 ≤ n := hFr.1
  have hunit : IsUnit (((p ^ n : ℕ) : ℤ_[r])) := isUnit_padicInt_prime_pow r p n hr hrp
  have hroot : ∀ k : ℕ, 1 ≤ k → (((p ^ n : ℕ) : ℤ_[r])) ^ k ≠ 1 := padicInt_prime_pow_pow_ne_one r p n hn1
  obtain ⟨W, hWt, hWI⟩ := hN1 (th ta') (th ph) hbar hx1 hPx _ hunit hroot hpr
  have hkeep := hNo (th ta') hx1 hPx W hWt hWI.1 (th ph) _ hpr
  exact ⟨W, ⟨ta', ph, n, hP, hI, hSyl, hx1, hWI, hFr, hkeep⟩,
    inertAt_of_mem_closure_zpowers (th ta') (th ta) W hWI hcl⟩

end G
end PadicSections
