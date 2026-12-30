import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.TermEvaluation
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeGeneratorEvaluation
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

section gen
variable {Gp : Type} [Group Gp] {R : Type} [CommRing R] {P : Type} {b : ℕ}
  {U : Subgroup Gp} {gens : Set (Gp → R)}
  {ρ : (Gp → R) → MvPolynomial (P × Fin (2 * b + 1)) R → MvPolynomial (P × Fin (2 * b + 1)) R}

theorem main_gen (hadd : IsHeckeActionOnInvariants U gens ρ) (hz : ∀ (z : ℤ) f, InGeneratedHeckeAlgebra U gens f → ∀ y, IsBlockWeylInvariant y → ρ (z • f) y = z • ρ f y)
    (h1 : ∀ y, IsBlockWeylInvariant y → ρ (setIndicatorFun (U : Set Gp)) y = y)
    (e : BlockGeneratorIndex P b → Gp → R) (he : ∀ x, e x ∈ gens)
    (hg : ∀ x y, IsBlockWeylInvariant y → ρ (e x) y = map (Int.castRingHom R) (heckeGeneratorPolynomial x) * y)
    (T : Finset (P → Equiv.Perm (Fin (2 * b + 1))))
    (hT1 : ∀ σ : P → Equiv.Perm (Fin (2 * b + 1)), ∃ τ ∈ T, ∀ w, (τ w)⁻¹ * σ w ∈ BlockPermutationGroup (2 * b + 1) (b + 1))
    (hT2 : ∀ τ ∈ T, ∀ τ' ∈ T, (∀ w, (τ w)⁻¹ * τ' w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) → τ = τ')
    (u0 : Gp → R) (hu0 : u0 ∈ gens) (hU0 : ∀ y, IsBlockWeylInvariant y → ρ u0 y = ∑ τ ∈ T, rename (placewisePermutation τ) y)
    (hinj : ∀ f, InGeneratedHeckeAlgebra U gens f → (∀ y, IsBlockWeylInvariant y → ρ f y = 0) → f = 0)
    (K : ℕ) (F G : Fin K → List (GeneratorWordTerm P b)) (hK : VanishesOffBlockPerms F G) :
    ∑ k, cosetConvolution₂ U (evG U e (F k)) (cosetConvolution₂ U u0 (evG U e (G k))) = ∑ k, cosetConvolution₂ U (evG U e (F k)) (evG U e (G k)) := by
  have hFi : ∀ k, InGeneratedHeckeAlgebra U gens (evG U e (F k)) := fun k => inGeneratedHeckeAlgebra_evG e he _
  have hGi : ∀ k, InGeneratedHeckeAlgebra U gens (evG U e (G k)) := fun k => inGeneratedHeckeAlgebra_evG e he _
  have hu : InGeneratedHeckeAlgebra U gens u0 := InGeneratedHeckeAlgebra.gen hu0
  have hL : ∀ k, InGeneratedHeckeAlgebra U gens (cosetConvolution₂ U (evG U e (F k)) (cosetConvolution₂ U u0 (evG U e (G k)))) :=
    fun k => InGeneratedHeckeAlgebra.conv (hFi k) (InGeneratedHeckeAlgebra.conv hu (hGi k))
  have hR : ∀ k, InGeneratedHeckeAlgebra U gens (cosetConvolution₂ U (evG U e (F k)) (evG U e (G k))) := fun k => InGeneratedHeckeAlgebra.conv (hFi k) (hGi k)
  obtain ⟨τ0, hτ0T, hτ0⟩ := hT1 1
  have hτ0' : ∀ w, τ0 w ∈ BlockPermutationGroup (2 * b + 1) (b + 1) := fun w => by
    have := hτ0 w
    rw [Pi.one_apply, mul_one] at this
    exact (Subgroup.inv_mem_iff _).mp this
  have jumpPattern_of_ne : ∀ τ ∈ T.erase τ0, ∃ w, τ w ∉ BlockPermutationGroup (2 * b + 1) (b + 1) := by
    intro τ hτ
    obtain ⟨hne, hτT⟩ := Finset.mem_erase.mp hτ
    by_contra hc
    push Not at hc
    exact hne (hT2 τ0 hτ0T τ hτT (fun w => Subgroup.mul_mem _ (Subgroup.inv_mem _ (hτ0' w)) (hc w))).symm
  have key : ∀ y, IsBlockWeylInvariant y → ρ (∑ k, cosetConvolution₂ U (evG U e (F k)) (cosetConvolution₂ U u0 (evG U e (G k)))) y =
      ρ (∑ k, cosetConvolution₂ U (evG U e (F k)) (evG U e (G k))) y := by
    intro y hy
    rw [rho_sum hadd _ _ hL y hy, rho_sum hadd _ _ hR y hy]
    have hGy : ∀ k, IsBlockWeylInvariant (ρ (evG U e (G k)) y) := fun k => (hadd _ _ (hGi k) (hGi k) y hy).1
    have step : ∀ k, ρ (cosetConvolution₂ U (evG U e (F k)) (cosetConvolution₂ U u0 (evG U e (G k)))) y =
        map (Int.castRingHom R) (evT (F k)) *
          ∑ τ ∈ T, rename (placewisePermutation τ) (map (Int.castRingHom R) (evT (G k)) * y) := by
      intro k
      rw [(hadd _ _ (hFi k) (InGeneratedHeckeAlgebra.conv hu (hGi k)) y hy).2.2, (hadd _ _ hu (hGi k) y hy).2.2,
        rho_evG_eq_map_evT_mul hadd hz h1 e he hg _ _ ((hadd _ _ hu hu _ (hGy k)).1), hU0 _ (hGy k),
        rho_evG_eq_map_evT_mul hadd hz h1 e he hg _ y hy]
    have step2 : ∀ k, ρ (cosetConvolution₂ U (evG U e (F k)) (evG U e (G k))) y =
        map (Int.castRingHom R) (evT (F k)) * (map (Int.castRingHom R) (evT (G k)) * y) := by
      intro k
      rw [(hadd _ _ (hFi k) (hGi k) y hy).2.2, rho_evG_eq_map_evT_mul hadd hz h1 e he hg _ _ (hGy k),
        rho_evG_eq_map_evT_mul hadd hz h1 e he hg _ y hy]
    simp only [step, step2]
    have hinv : ∀ k, rename (placewisePermutation τ0) (map (Int.castRingHom R) (evT (G k)) * y) =
        map (Int.castRingHom R) (evT (G k)) * y := by
      intro k
      have := hGy k
      rw [rho_evG_eq_map_evT_mul hadd hz h1 e he hg _ y hy] at this
      exact this τ0 hτ0'
    simp only [← Finset.add_sum_erase T _ hτ0T, hinv, mul_add, Finset.sum_add_distrib]
    rw [add_eq_left]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    obtain ⟨w, hw⟩ := jumpPattern_of_ne τ hτ
    have hk := hK τ ⟨w, hw⟩
    have h3 : ∑ k, map (Int.castRingHom R) (evT (F k)) *
        rename (placewisePermutation τ) (map (Int.castRingHom R) (evT (G k)) * y) =
        map (Int.castRingHom R) (∑ k, evT (F k) * rename (placewisePermutation τ) (evT (G k))) * rename (placewisePermutation τ) y := by
      simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc, MvPolynomial.map_rename]
    rw [h3, hk, map_zero, zero_mul]
  have hin : InGeneratedHeckeAlgebra U gens ((∑ k, cosetConvolution₂ U (evG U e (F k)) (cosetConvolution₂ U u0 (evG U e (G k)))) +
      (-1 : ℤ) • ∑ k, cosetConvolution₂ U (evG U e (F k)) (evG U e (G k))) :=
    InGeneratedHeckeAlgebra.add (inGeneratedHeckeAlgebra_sum _ _ hL) (InGeneratedHeckeAlgebra.zsmul _ (inGeneratedHeckeAlgebra_sum _ _ hR))
  have h0 := hinj _ hin (fun y hy => by
    rw [(hadd _ _ (inGeneratedHeckeAlgebra_sum _ _ hL) (InGeneratedHeckeAlgebra.zsmul (-1) (inGeneratedHeckeAlgebra_sum _ _ hR)) y hy).2.1,
      hz _ _ (inGeneratedHeckeAlgebra_sum _ _ hR) y hy, key y hy, neg_one_zsmul, add_neg_cancel])
  rw [neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0
end gen

section glob
variable {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (cc : ℕ)

theorem heckeGeneratorPolynomial_mem (hL : LocPosEx) (x : BlockGeneratorIndex (AuxiliaryLevelPlace D n) B.b) : heckeGeneratorIndicator D c n 𝔞 cc x ∈ convolutionAlgebraGenerators D c n 𝔞 cc := by
  obtain ⟨w, j | j⟩ := x
  · have hj := j.isLt
    have hk : j.val + 1 ≤ D.N := by
      show j.val + 1 ≤ B.p
      rw [B.hp]; omega
    exact Or.inl ⟨w, j.val + 1, tPos D w.1 (j.val + 1), Classical.epsilon_spec (hL B D n w _ hk), rfl⟩
  · have hj := j.isLt
    have hk : B.b + 1 + (j.val + 1) ≤ D.N := by
      show B.b + 1 + (j.val + 1) ≤ B.p
      rw [B.hp]; omega
    exact Or.inl ⟨w, _, tPos D w.1 (B.b + 1 + (j.val + 1)), Classical.epsilon_spec (hL B D n w _ hk), rfl⟩
end glob

theorem core (hL : LocPosEx) (hD : HeckeFaithfulPolynomialAction) : ConvolutionIdentityAtQOne := by
  unfold ConvolutionIdentityAtQOne
  intro B D c W0 n 𝔞 h1 h2
  obtain ⟨c1, hc⟩ := hD B D c W0 n 𝔞 h1 h2
  refine ⟨c1, fun cc hcc πU hπ ψU ψP ψM ψΥ h3 h4 h5 h6 i => ?_⟩
  obtain ⟨ρ, T, hT1, hT2, hadd, hz, h1', hg, hU0, hinj⟩ := hc cc hcc πU hπ ψU ψP ψM ψΥ h3 h4 h5 h6 i
  intro K F G hK
  exact main_gen (U := LevelSubgroup D n cc) (gens := convolutionAlgebraGenerators D c n 𝔞 cc) hadd hz h1' (heckeGeneratorIndicator D c n 𝔞 cc)
    (heckeGeneratorPolynomial_mem D c n 𝔞 cc hL) hg T hT1 hT2 _ (Or.inr rfl) hU0 hinj K F G hK
end ArtinGaloisProofs.HeckeGeneratorEvaluation
