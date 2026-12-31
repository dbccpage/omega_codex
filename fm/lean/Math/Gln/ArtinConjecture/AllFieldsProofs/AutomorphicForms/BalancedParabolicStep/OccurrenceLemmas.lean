import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.PolynomialResolution
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.OccurrenceLemmas
open scoped Classical
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅)
open AutomorphicCohomology (CohIso coefficientCohomology coefficientModule matRep)

section alg
variable {T : Type} [CommRing T] [Algebra ℂ T] (θ : T →ₐ[ℂ] ℂ)

theorem dies_of_injective₂ {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] (f : M →ₗ[T] N)
    (hf : Function.Injective f) (h : LocalisationVanishes (RingHom.ker θ) N) : LocalisationVanishes (RingHom.ker θ) M := by
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨t, ht, fun x => hf (by rw [map_smul, hk, map_zero])⟩

theorem dies_pi₂ {J : Type} [Fintype J] (M : J → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
    (h : ∀ j, LocalisationVanishes (RingHom.ker θ) (M j)) : LocalisationVanishes (RingHom.ker θ) (∀ j, M j) := by
  choose t ht hk using h
  refine ⟨∏ j, t j, fun h0 => ?_, fun x => funext fun j => ?_⟩
  · have h1 := RingHom.mem_ker.1 h0
    rw [map_prod] at h1
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h1
    exact ht j (RingHom.mem_ker.2 hj)
  · rw [Pi.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, hk, smul_zero]; rfl

end alg

section coh
variable {T 𝒢 Γ δ : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] [Group Γ] [Fintype δ] [DecidableEq δ]

theorem matRep_apply (W : Γ →* Matrix δ δ ℂ) (g : Γ) (v : δ → ℂ) : matRep W g v = (W g).mulVec v := rfl

theorem dies_of_summands (hCoh : CohIso) {L : Level ℂ 𝒢} (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (ι : Γ →* 𝒢)
    (W : Γ →* Matrix δ δ ℂ) {r : ℕ} (ε : Fin r → Type) [∀ j, Fintype (ε j)] [∀ j, DecidableEq (ε j)]
    (V : ∀ j, Γ →* Matrix (ε j) (ε j) ℂ) (p : ∀ j, Matrix (ε j) δ ℂ) (s : ∀ j, Matrix δ (ε j) ℂ)
    (hsum : ∑ j, s j * p j = 1) (hp : ∀ j g, p j * W g = V j g * p j) (hs : ∀ j g, W g * s j = s j * V j g) (n : ℕ)
    (h : ∀ j, LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep (V j)) ι n)) :
    LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep W) ι n) := by
  have hP : ∀ j (g : Γ) (x : δ → ℂ), Matrix.mulVecLin (p j) (matRep W g x) = matRep (V j) g (Matrix.mulVecLin (p j) x) :=
    fun j g x => by simp only [Matrix.mulVecLin_apply, matRep_apply, Matrix.mulVec_mulVec, hp]
  have hS : ∀ j (g : Γ) (x : ε j → ℂ), Matrix.mulVecLin (s j) (matRep (V j) g x) = matRep W g (Matrix.mulVecLin (s j) x) :=
    fun j g x => by simp only [Matrix.mulVecLin_apply, matRep_apply, Matrix.mulVec_mulVec, hs]
  let P := fun j => AutomorphicCohomology.FunctionModuleExactness.fnHom a ι (matRep W) (matRep (V j)) (Matrix.mulVecLin (p j)) (hP j)
  let Q := fun j => AutomorphicCohomology.FunctionModuleExactness.fnHom a ι (matRep (V j)) (matRep W) (Matrix.mulVecLin (s j)) (hS j)
  obtain ⟨f, hf⟩ := hCoh.2.1 T Γ (Fin r) (coefficientModule a (matRep W) ι) (fun j => coefficientModule a (matRep (V j)) ι) P Q (fun F => by
    refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → ℂ) fun g => ?_
    let ev : ArithmeticGroupCohomology.Fn a (δ → ℂ) →+ (δ → ℂ) := AddMonoidHom.mk' (fun G => G.val g) fun _ _ => rfl
    show ev (∑ j, (Q j).hom ((P j).hom F)) = F.val g
    rw [map_sum]
    show ∑ j, Matrix.mulVecLin (s j) (Matrix.mulVecLin (p j) (F.val g)) = F.val g
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]) n
  exact dies_of_injective₂ θ f hf (dies_pi₂ θ _ h)

theorem dies_of_restrict_top (hCoh : CohIso) {L : Level ℂ 𝒢} (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (W : Γ →* Matrix δ δ ℂ) (ι : Γ →* 𝒢)
    (H : Subgroup Γ) (hH : H = ⊤) (k : ℕ)
    (h : LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep (W.comp H.subtype)) (ι.comp H.subtype) k)) :
    LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep W) ι k) := by
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨t, ht, AutomorphicCohomology.ParabolicPrincipalLevel.coh_top hCoh a W ι H hH k t hk⟩

end coh

end ArtinAllFieldsLemmas.OccurrenceLemmas
