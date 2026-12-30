import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.SymmetricOperators
import Gln.ArtinConjecture.GaloisFields.Families.FittingDecomposition.CohomologyParts
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FittingDecompositionAssembly
open ArtinGalois.Fam ArtinGaloisProofs.FittingPartsCommutingFamily

lemma commute_inverse {A : Type} [Ring A] {a b : A} (h : Commute a b) : Commute (Ring.inverse a) b := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [Ring.inverse_unit]
    exact h.units_inv_left
  · rw [Ring.inverse_non_unit _ ha]
    exact Commute.zero_left b

section core
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
variable (ψU : DistinguishedPlace₃ D → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ)

lemma symmetricHeckeCoeff_mem (w : AuxiliaryLevelPlace D n) (l : ℕ) : symmetricHeckeCoeff ψP ψM i w l ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i :=
  sym_le ψU ψP ψM i (Algebra.subset_adjoin ⟨(w, l), rfl⟩)

lemma normalizedSymmetricHeckeCoeff_comm (hH : ∀ a b, Commute (bas ψU ψP ψM i a) (bas ψU ψP ψM i b))
    {t} (ht : t ∈ NormalizedSymmetricOperatorAlgebra ψP ψM i) {a} (ha : a ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i) : Commute t a := by
  have hcomm : ∀ s ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i, ∀ t ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i, Commute s t := fun s hs t ht =>
    comm_adj (s := Set.range (bas ψU ψP ψM i)) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact hH a b) hs ht
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ht ?_).symm
  rintro _ ⟨⟨w, l⟩, rfl⟩
  have hz : hop (ψP w (B.b + 1)) i ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i :=
    bas_mem ψU ψP ψM i (Sum.inr (Sum.inl (w, ⟨B.b + 1, by omega⟩)))
  exact ((commute_inverse (hcomm _ hz a ha)).mul_left (hcomm _ (symmetricHeckeCoeff_mem ψU ψP ψM i w l) a ha)).symm

theorem core (ψΥ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc)
    [IsArtinian (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)]
    [IsNoetherian (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)]
    (hH : ∀ a b, Commute (bas ψU ψP ψM i a) (bas ψU ψP ψM i b))
    (hU : ∀ t ∈ NormalizedSymmetricOperatorAlgebra ψP ψM i, Commute t (hop ψΥ i))
    (hL : ∀ t ∈ BlockSymmetricOperatorAlgebra ψP ψM i, ∃ t' ∈ NormalizedSymmetricOperatorAlgebra ψP ψM i, ∀ y ∈ P3b ψU ψP ψM i, t y = t' y)
    (hI : ∃ (m : ℕ) (f g : Fin m → Module.End _ _), (∀ k, f k ∈ BlockSymmetricOperatorAlgebra ψP ψM i ∧ g k ∈ BlockSymmetricOperatorAlgebra ψP ψM i) ∧
      (∀ x, ∑ k, f k (hop ψΥ i (g k x)) = ∑ k, f k (g k x)) ∧
      ∀ y ∈ P3b ψU ψP ψM i, ∑ k, f k (g k y) = 0 → y = 0) :
    ∀ x ∈ P3b ψU ψP ψM i, hop ψΥ i x - x ∈
      NilpotentPartSum (LevelQuotientCochains D c W0 n 𝔞 cc) _ _ (U3 D c W0 n (bI D c n 𝔞) cc ψU ψP) (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM) i := by
  obtain ⟨m, f, g, hfg, hid, hinj⟩ := hI
  choose g' hg'S hg'eq using fun k => hL (g k) (hfg k).2
  have hcomm : ∀ s ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i, ∀ t ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i, Commute s t := fun s hs t ht =>
    comm_adj (s := Set.range (bas ψU ψP ψM i)) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact hH a b) hs ht
  let U := fun j => (HomologicalComplex.homologyMap (U3 D c W0 n (bI D c n 𝔞) cc ψU ψP j) i).hom
  let N := fun j => (HomologicalComplex.homologyMap (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM j) i).hom
  have flatTranslate_mem_dom : ∀ a, opS U N a ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i := by
    rintro (j | j)
    · exact u3_mem ψU ψP ψM i j
    · exact homologyMap_mem_operatorAlgebra ψU ψP ψM i j
  have hΦ : (∑ k, f k * g k) ∈ GeneratedOperatorAlgebra₂ ψU ψP ψM i :=
    Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (blk_le ψU ψP ψM i (hfg k).1) (blk_le ψU ψP ψM i (hfg k).2)
  have happ : ∀ y, (∑ k, f k * g k) y = ∑ k, f k (g k y) := fun y => by
    rw [LinearMap.sum_apply]; rfl
  intro x hx
  exact abs_eq4 U N (fun a b => hcomm _ (flatTranslate_mem_dom a) _ (flatTranslate_mem_dom b)) (hop ψΥ i) (∑ k, f k * g k) f g g'
    (fun k a => hcomm _ (blk_le ψU ψP ψM i (hfg k).1) _ (flatTranslate_mem_dom a))
    (fun k a => normalizedSymmetricHeckeCoeff_comm ψU ψP ψM i hH (hg'S k) (flatTranslate_mem_dom a))
    (fun a => hcomm _ hΦ _ (flatTranslate_mem_dom a))
    (fun y => by rw [happ]; exact hid y)
    (fun y _ => (happ y).symm)
    (fun k y hy => hg'eq k y hy)
    (fun k => hU _ (hg'S k))
    (fun y hy h0 => hinj y hy (by rw [← happ]; exact h0))
    x hx
end core

theorem fittingDecomposition_of_inputs : OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LevelCohomologyFiniteLength → ResCorCommutesNormalized → HeckeHom → LocBridge2 → IdPhi → IdempotentSandwichIdentity := by
  intro _ _ hF hU hH hL hI B D c W0 n 𝔞 hp hk
  obtain ⟨c1, h1⟩ := hF B D c W0 n 𝔞 hp hk
  obtain ⟨c2, h2⟩ := hU B D c W0 n 𝔞 hp hk
  obtain ⟨c3, h3⟩ := hH B D c W0 n 𝔞 hp hk
  obtain ⟨c4, h4⟩ := hL B D c W0 n 𝔞 hp hk
  obtain ⟨c5, h5⟩ := hI B D c W0 n 𝔞 hp hk
  refine ⟨max c1 (max c2 (max c3 (max c4 c5))), fun cc hcc πU hπ ψU ψP ψM ψΥ hu hP hM hΥ i x hx => ?_⟩
  obtain ⟨hA, hN⟩ := h1 cc (by omega) πU hπ ψU ψP ψM ψΥ hu hP hM hΥ i
  exact core ψU ψP ψM i ψΥ (h3 cc (by omega) πU hπ ψU ψP ψM ψΥ hu hP hM hΥ i)
    (h2 cc (by omega) πU hπ ψU ψP ψM ψΥ hu hP hM hΥ i).2 (h4 cc (by omega) πU hπ ψU ψP ψM ψΥ hu hP hM hΥ i)
    (h5 cc (by omega) πU hπ ψU ψP ψM ψΥ hu hP hM hΥ i) x hx
end ArtinGaloisProofs.FittingDecompositionAssembly

theorem ArtinGalois.Fam.fittingDecompositionAssembly_holds : ArtinGalois.Fam.ResCorIdentityOfNormalized := by
  unfold ArtinGalois.Fam.ResCorIdentityOfNormalized
  exact ArtinGaloisProofs.FittingDecompositionAssembly.fittingDecomposition_of_inputs
