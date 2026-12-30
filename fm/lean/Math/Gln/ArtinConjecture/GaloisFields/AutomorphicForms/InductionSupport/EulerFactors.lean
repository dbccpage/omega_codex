import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.LocalDivisionAlgebra
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.CharacterMultiplicities
open NumberField IsDedekindDomain Filter DworkFamily.St Polynomial
open AutomorphicTensorProduct (CF satI eulerPolynomial₂)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.l3b

theorem isobaricSatake_singleton₇ {k : Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (φ : RamanujanSelberg.G k n → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (hl : RamanujanSelberg.Link φ π) (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) (ha : RamanujanSelberg.Sat v φ a) : satI {AutomorphicTensorProduct.cf π hn} v = a := by
  have h1 := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n φ π v hl).1 a ha
  rw [satI, Multiset.singleton_bind]
  exact h1.2

theorem eulerPolynomial_sum₂ {α : Type} (s : Finset α) (f : α → Multiset ℂ) : eulerPolynomial₂ (∑ w ∈ s, f w) = ∏ w ∈ s, eulerPolynomial₂ (f w) := by
  induction s using Finset.induction with
  | empty => simp [AutomorphicTensorProduct.eulerPolynomial₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]; simp [AutomorphicTensorProduct.eulerPolynomial₂]

theorem euler {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {n : ℕ} (hn : 0 < n)
    (ψ : RamanujanSelberg.G k' 1 → ℂ) (hψ : RamanujanSelberg.IsCuspForm ψ) (sψ : ArtinGalois.Aut.Sph ψ)
    (φ : RamanujanSelberg.G k n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ)
    (hw : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra;
      ArtinGalois.Aut.WeakInd (ArtinGalois.Fam.mkF one_pos ψ hψ) ⟨1, fun _ => ArtinGalois.Fam.mkF hn φ hφ, fun _ => 0⟩)
    (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hl : RamanujanSelberg.Link φ π) (p : AutomorphicRepresentationsGL.Cusp k' (Fin 1)) (hl' : RamanujanSelberg.Link ψ p) :
    ∀ᶠ v in cofinite, ∏ w ∈ BaseChangeAndInduction.ov h v, expand ℂ (AutomorphicTensorProduct.fd h w) (eulerPolynomial₂ (satI {AutomorphicTensorProduct.cf p one_pos} w)) =
      eulerPolynomial₂ (satI {AutomorphicTensorProduct.cf π hn} v) := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have good : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ w : RamanujanSelberg.Pl k', w.under (𝓞 k) = v →
      w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ ∃ a, RamanujanSelberg.Sat w ψ a := by
    have hf : Set.Finite {w : RamanujanSelberg.Pl k' | ¬ (w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ ∃ a, RamanujanSelberg.Sat w ψ a)} :=
      eventually_cofinite.1 (RamanujanSelberg.CuspFormVectorClauses.e_ae.and sψ)
    filter_upwards [(hf.image fun w : RamanujanSelberg.Pl k' => w.under (𝓞 k)).compl_mem_cofinite] with v hv w hwv
    by_contra c
    exact hv ⟨w, c, hwv⟩
  filter_upwards [good, hw.2.2.2] with v hv hS
  have hb : ∀ w : RamanujanSelberg.Pl k', w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧
      RamanujanSelberg.Sat w ψ (satI {AutomorphicTensorProduct.cf p one_pos} w) := fun w hwv => by
    obtain ⟨h1, a, ha⟩ := hv w hwv
    exact ⟨h1, by rwa [isobaricSatake_singleton₇ one_pos ψ p hl' w a ha]⟩
  obtain ⟨b, hb', he⟩ := hS _ hb
  have hm : ∀ w : RamanujanSelberg.Pl k', w ∈ BaseChangeAndInduction.ov h v ↔ w.under (𝓞 k) = v := fun w => by
    rw [AutomorphicTensorProduct.mem_placesOver₅, AutomorphicTensorProduct.placeBelow_eq_iff₃, HeightOneSpectrum.ext_iff]; rfl
  have hset : {w : RamanujanSelberg.Pl k' | w.under (𝓞 k) = v} = ↑(BaseChangeAndInduction.ov h v) := by
    ext w; exact (hm w).symm
  rw [Fin.sum_univ_one] at he
  simp only [neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id'] at he
  rw [isobaricSatake_singleton₇ hn φ π hl v _ (hb' 0), ← he, finsum_cond_eq_sum_of_cond_iff _ (fun {w} _ => (hm w).symm), eulerPolynomial_sum₂]
  refine Finset.prod_congr rfl fun w hwv => ?_
  have hf : AutomorphicTensorProduct.fd h w = w.asIdeal.inertiaDeg (𝓞 k) := BaseChangeAndInduction.Q.fd_eq h w
  rw [hf, BaseChangeAndInduction.eulerPoly_bind_nthRoots (Ideal.inertiaDeg_pos _ _)]

end ArtinGaloisProofs.l3b
