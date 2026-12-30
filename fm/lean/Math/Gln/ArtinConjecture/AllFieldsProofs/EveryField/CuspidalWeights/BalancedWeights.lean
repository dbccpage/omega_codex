import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.Chebotarev
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.WildInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeightsAlgebra.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeightsAlgebra.CompleteNoetherianLocal
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalBalanced.SmallElements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalBalanced.Places
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.BaseField
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal ArtinAllFieldsProofs.WeightsCommutativeAlgebra

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev}

theorem classicalPoint_exists_balancedWeight (D : Num F) {A Λ O : Type} [CommRing A] [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ]
    [IsDomain Λ] [ArtinSoluble.CA.IsCNL A] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {n : ℕ} {P : GPt F n Λ} {e : Eig (n + 1) S Λ} (φ : A →+* Λ)
    [IsLocalHom φ] (inj : Function.Injective φ) (dp : S.IsDeep) (rep : IsRep S P) (of : e.BelongsTo₂ P)
    {𝔷 : Ideal A} [𝔷.IsPrime] (h0 : (p : A) ∉ 𝔷) (η : ∀ v i, e.η v i ∈ φ '' 𝔷) {k : F.Prime → Fin (n + 1) → ℤ}
    (sp : D.Spaced k) (gap : ∀ v, Wild v → ∀ i j, i < j → if up v then k v j + 2 ≤ k v i else k v i + 2 ≤ k v j)
    (wt : ∀ v, Wild v → ∀ g : F.G, g.1 ∈ v.place.I → ∀ i, P.δ v i g - algebraMap ℤ_[p] Λ ↑(F.ε g ^ k v i) ∈ φ '' 𝔷)
    (e₂ : Eig (n + 1) S O) (pv : IsClassicalPointOrigin φ 𝔷 e e₂) (sm₂ : e₂.Small) (η₂ : e₂.η = 0) (hw₂ : e₂.HasWt k) :
    ∃ (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p]), Function.Injective ie ∧ ∃ w : ℝ, ArtinAllFieldsProofs.EigensystemMatching.IsBalancedEigensystemOfWeight D ι ie w e₂ := by
  obtain ⟨χ, hZ, hA, hH, -, hC⟩ := pv
  have : ArtinSoluble.CA.IsCNL ℤ_[p] := isCompleteNoetherianLocal_padicInt p
  have : ArtinSoluble.CA.IsCNL O := ArtinAllFieldsProofs.WeightsCommutativeAlgebra.isCompleteNoetherianLocal_of_finite (A := ℤ_[p]) (B := O)
  have : IsAdicComplete (IsLocalRing.maximalIdeal O) O := ArtinSoluble.CA.IsCNL.isAdicComplete
  obtain ⟨X, hXχ, hX⟩ := Ext.exists_ext (J := IsLocalRing.maximalIdeal O) (Zero.stable_zSet (φ := φ) (𝔷 := 𝔷) (e := e)) hC
  have hX₂ : ∀ v, v ∉ S.primes → ∀ i h, X ⟨(e.hecke v).coeff i, h⟩ = (e₂.hecke v).coeff i := by
    intro v hv i h
    have hm : (e.hecke v).coeff i ∈ valRing e := Subring.subset_closure (Or.inl (Or.inr ⟨v, hv, i, rfl⟩))
    rw [hH v hv i hm]
    exact hXχ ⟨_, hm⟩
  obtain ⟨j, hjZ, hji⟩ := ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B.exists_j p O
  obtain ⟨e0⟩ := ArtinAllFieldsProofs.PadicComplexIsomorphism.exists_iota (p := p)
  obtain ⟨j', -⟩ := ArtinSoluble.Z.PadicHeckeCharacter.exists_compatible_embedding (p := p) e0.symm.toRingHom
  obtain ⟨B, -, -, -⟩ := ArtinAllFields.Zeta.ZetaKatzMeasure.exists_base E F.odd j'.symm
  obtain ⟨ιC, hb⟩ := FrobeniusValueWeight.balanced_weight_zero_of_character_weights rep of X j e₂ D B dp η hX hX₂
    (ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B.j_small j hjZ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    (InertiaRootWeights.weight_prod_roots_eq_zero_at_point D B rep of sp wt χ hZ hA X hXχ j hjZ)
  exact ⟨ιC, (algebraMap (PadicAlgCl p) ℂ_[p]).comp j, (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp hji, 0, hb⟩

end ArtinAllFieldsProofs.ClassicalPointWeights
