import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CapSurjectivity
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.OnLists
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.ClosedForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CapProductSurjective
open ArtinGalois.Z ArtinGalois.Z4CPO ArtinSoluble

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma cap_supp (X : Setup K N) {n m : ℕ} (hm : n + m + 1 = Fintype.card X.ι)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hch : ∀ σ ∈ ch.support, ∀ i, (σ i).1 ∈ X.cone) (F : X.VertexCochain n) :
    ∀ p ∈ (X.cap hm ch F).support, ∀ i, p.2 i ∈ X.cone := by
  intro p hp i
  unfold Setup.cap at hp
  have h := Finsupp.support_sum hp
  simp only [Finset.mem_biUnion] at h
  obtain ⟨σ, hσ, hp'⟩ := h
  have h2 := Finsupp.support_single_subset hp'
  rw [Finset.mem_singleton] at h2
  subst h2
  exact hch σ hσ _

lemma chainIntegral_eq_pairing (X : Setup K N) {n : ℕ} (β : X.ValuedDifferentialForm n) (hβ : X.Closed0 false β) (z : X.SimplexChains n)
    (hz : ∀ p ∈ z.support, ∀ i, p.2 i ∈ X.cone) :
    X.simplexChainIntegral β z = z.sum fun p v => X.straightSimplexDeRhamMap β p.1 p.2 ⬝ᵥ v := by
  unfold Setup.simplexChainIntegral
  refine Finsupp.sum_congr fun p hp => ?_
  let L : (X.δ → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun w => w ⬝ᵥ z p, map_add' := fun a b => add_dotProduct a b _,
      map_smul' := fun c w => smul_dotProduct c w _ }
  show _ = L (∫ t in Setup.simp n, β (X.pt p.2 t) p.1 (fun i => p.2 i.succ - p.2 0))
  rw [← L.integral_comp_comm (ArtinGaloisProofs.StokesOnLists.integ hβ.smooth p.1 p.2 (hz p hp) _)]
  rfl

lemma dRv_eqv (X : Setup K N) {n : ℕ} (β : X.ValuedDifferentialForm n) (hβ : X.Closed0 false β) (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N)
    (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) (y : Fin (n + 1) → X.H) (hy : ∀ i, y i ∈ X.cone) :
    X.straightSimplexDeRhamMap β (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ X.straightSimplexDeRhamMap β a y := by
  have hS : ArtinGalois.StraightSimplexDeRham.IsSmoothInvariantForm X false β := ⟨hβ.smooth, hβ.eqv, hβ.lev, hβ.scale, hβ.basic⟩
  rw [mul_assoc, ArtinGaloisProofs.StokesOnLists.dRv_act hS g (a * u) y hy]
  congr 1
  unfold Setup.straightSimplexDeRhamMap
  refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas _) fun t ht => ?_
  simp only [hβ.lev u hu _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht)]

lemma chainIntegral_eq_of_homologous (X : Setup K N) {n : ℕ} (z w : X.SimplexChains n) (hz : ∀ p ∈ z.support, ∀ i, p.2 i ∈ X.cone)
    (hw : ∀ p ∈ w.support, ∀ i, p.2 i ∈ X.cone) (h : HomEq X z w) (β : X.ValuedDifferentialForm n) (hβ : X.Closed0 false β) :
    X.simplexChainIntegral β z = X.simplexChainIntegral β w := by
  rw [chainIntegral_eq_pairing X β hβ z hz, chainIntegral_eq_pairing X β hβ w hw]
  exact h (X.straightSimplexDeRhamMap β) (fun g a u hu y hy => dRv_eqv X β hβ g a u hu y hy)
    (fun a y hy => ArtinGalois.Z.deRhamCochainIsCocycle_holds K N X false n β hβ a y hy)
end

theorem capOnto_of_split (h1 : ArtinGalois.Z4CPO.CombinatorialPoincareDuality) (h2 : ArtinGalois.Z4CPO.WhitneyFormRelativeCocycle) : ArtinGalois.PoincarePairingNondegeneracy.CapOnto := by
  unfold ArtinGalois.PoincarePairingNondegeneracy.CapOnto
  intro K _ _ N X hm' hS z hz
  obtain ⟨c₀, hc₀, hW⟩ := h2 K N X hm' hS
  obtain ⟨o, c, ch, F, hc, hcc, hF, hR, hH⟩ := h1 K N X hm' hS z hz c₀ hc₀
  obtain ⟨η', hη', hv, hH'⟩ := hW o c ch F hc hcc hF hR
  refine ⟨o, c, ch, η', hF, hη', hv, fun β hβ => ?_⟩
  have hch : ∀ σ ∈ ch.support, ∀ i, (σ i).1 ∈ X.cone := fun σ hσ => (hF.1 σ hσ).1
  rw [chainIntegral_eq_of_homologous X z _ hz.1 (cap_supp X hm' ch hch F) hH β hβ]
  exact (chainIntegral_eq_of_homologous X _ _ (cap_supp X hm' ch hch _) (cap_supp X hm' ch hch F) hH' β hβ).symm

end ArtinGaloisProofs.CapProductSurjective

theorem ArtinGalois.Z4CPO.capOntoJ_holds : ArtinGalois.Z4CPO.CapOntoJ := ArtinGaloisProofs.CapProductSurjective.capOnto_of_split
