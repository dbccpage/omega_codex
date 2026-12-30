import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
variable {K Ω A : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [CommGroup A] [IsAlgClosure K Ω]

def agreesOnFrobeniusPowers (m : ℕ) (c : Ideal (𝓞 K) → A) (U : Subgroup (Ω ≃ₐ[K] Ω)) (ρ : U →* A) : Prop :=
  (∀ (g : U) q k, q.IsMaximal → (m : 𝓞 Ω) ∉ q → actsAsFrobeniusPow g.1 q k → ρ g = c (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ k) ∧
    ∀ g : U, (∀ z : Ω, z ^ m = 1 → g.1 z = z) → ρ g = 1

theorem agreesOnFrobeniusPowers_unique (hON : FrobeniusGeneration) {m : ℕ} (hm : m ≠ 0) {c : Ideal (𝓞 K) → A} {U U' : Subgroup (Ω ≃ₐ[K] Ω)} (N : Subgroup (Ω ≃ₐ[K] Ω))
    (hU : IsOpen (U : Set (Ω ≃ₐ[K] Ω))) (hU' : IsOpen (U' : Set (Ω ≃ₐ[K] Ω))) (hN : IsOpen (N : Set (Ω ≃ₐ[K] Ω)))
    (hN' : ∀ g ∈ N, ∀ z : Ω, z ^ m = 1 → g z = z) {ρ : U →* A} {ρ' : U' →* A} (h : agreesOnFrobeniusPowers m c U ρ) (h' : agreesOnFrobeniusPowers m c U' ρ')
    (g : Ω ≃ₐ[K] Ω) (hg : g ∈ U) (hg' : g ∈ U') : ρ ⟨g, hg⟩ = ρ' ⟨g, hg'⟩ := by
  let V : Subgroup (Ω ≃ₐ[K] Ω) :=
    ((ρ.comp (Subgroup.inclusion (inf_le_left : U ⊓ U' ≤ U))).eqLocus (ρ'.comp (Subgroup.inclusion inf_le_right))).map (U ⊓ U').subtype
  have hV : IsOpen (V : Set (Ω ≃ₐ[K] Ω)) := by
    refine Subgroup.isOpen_mono (H₁ := (U ⊓ U') ⊓ N) (fun g hg => ⟨⟨g, hg.1⟩, ?_, rfl⟩) ((hU.inter hU').inter hN)
    exact (h.2 ⟨g, hg.1.1⟩ (hN' g hg.2)).trans (h'.2 ⟨g, hg.1.2⟩ (hN' g hg.2)).symm
  have := le_of_actsAsFrobeniusPow_mem hON (U ⊓ U') V (hU.inter hU') hV m hm fun g hg q k hq hmq hP =>
    ⟨⟨g, hg⟩, (h.1 ⟨g, hg.1⟩ q k hq hmq hP).trans (h'.1 ⟨g, hg.2⟩ q k hq hmq hP).symm, rfl⟩
  obtain ⟨⟨g', hh⟩, e, rfl⟩ := this (⟨hg, hg'⟩ : g ∈ U ⊓ U')
  exact e

theorem exists_hom_ur_R (hKE : ArtinMapKernel) (hFE : FrobeniusElementProperties) [IsTotallyComplex K] [Finite A] {m : ℕ} (hm : m ≠ 0) (c : Ideal (𝓞 K) → A)
    (hc : ∀ a : 𝓞 K, om c (Ideal.span {a}) = 1) (U : Subgroup (Ω ≃ₐ[K] Ω)) (hU : IsOpen (U : Set (Ω ≃ₐ[K] Ω)))
    (h : ∀ g ∈ U, (∀ z : Ω, z ^ m = 1 → g z = z) → ∀ q k, q.IsMaximal → actsAsFrobeniusPow g q k → c (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ k = 1) :
    ∃ ρ : U →* A, agreesOnFrobeniusPowers m c U ρ := by
  obtain ⟨E, hE, rfl⟩ := exists_finiteDimensional_fixingSubgroup_eq U hU
  haveI : NumberField E := NumberField.of_module_finite K E
  haveI : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  haveI : IsTotallyComplex E := isTotallyComplex_of_algebra K E
  have hmem : ∀ g, rs E g ∈ E.fixingSubgroup := fun g => range_galoisRestrictScalars E ▸ ⟨g, rfl⟩
  have hmax : ∀ q : Ideal (𝓞 Ω), q.IsMaximal → (q.comap (algebraMap (𝓞 K) (𝓞 Ω))).IsMaximal := fun q _ =>
    CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  obtain ⟨ρ, h1, h2⟩ := hKE E Ω A m (fun q => om c (Ideal.relNorm (𝓞 K) q)) hm
    (fun ν hν _ => by
      rw [idealExtension_eq_of_map_mul (fun q => om c (Ideal.relNorm (𝓞 K) q)) (by simp only [Ideal.relNorm_top, idealExtension_top₂])
        (fun I J hI hJ => by
          simp only [map_mul]
          exact idealExtension_mul₂ c (by rwa [Ne, Ideal.relNorm_eq_bot_iff]) (by rwa [Ne, Ideal.relNorm_eq_bot_iff])) (by simpa using hν)]
      simp only [Ideal.relNorm_singleton, hc])
    (fun g q hq _ hg i hi => by
      obtain ⟨f, e1, e2, -⟩ := exists_residueDegree_actsAsFrobeniusPow E q hq
      simp only [e1, idealExtension_pow, om_of_isMaximal c (hmax q hq), ← pow_mul]
      refine h (rs E (g ^ i)) (hmem _) hi q _ hq ?_
      rw [map_pow]
      exact actsAsFrobeniusPow_pow ((e2 g).1 hg) i)
  have key : ∀ (g : Ω ≃ₐ[E] Ω) q k, q.IsMaximal → (m : 𝓞 Ω) ∉ q → actsAsFrobeniusPow (rs E g) q k → ρ g = c (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ k := by
    intro g q k hq hmq hg
    obtain ⟨f, e1, e2, e3⟩ := exists_residueDegree_actsAsFrobeniusPow E q hq
    obtain ⟨φ, hφ⟩ := (hFE E Ω).1 q hq
    obtain ⟨j, rfl⟩ := e3 _ (hmem g) k hg
    have a1 := (e2 φ).1 hφ
    have a2 := actsAsFrobeniusPow_mul (actsAsFrobeniusPow_mul_inv hg (actsAsFrobeniusPow_pow a1 j)) a1
    rw [add_zero, ← map_pow, ← map_inv, ← map_mul, ← map_mul, ← e2] at a2
    have b1 := h1 _ q hq hmq hφ
    have b2 := h1 _ q hq hmq a2
    rw [b1, map_mul, right_eq_mul, map_mul, map_inv, mul_inv_eq_one, map_pow, ← b1] at b2
    simp only [e1, idealExtension_pow, om_of_isMaximal c (hmax q hq), ← pow_mul] at b2
    exact b2
  refine ⟨ρ.comp E.fixingSubgroupEquiv.toMonoidHom, fun g q k hq hmq hg => key _ q k hq hmq hg, fun g hg => h2 _ hg⟩
end ProPGrothendieck.MeasureValuedCocycles
