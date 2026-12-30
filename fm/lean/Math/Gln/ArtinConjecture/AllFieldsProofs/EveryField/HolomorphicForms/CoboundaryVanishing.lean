import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

theorem cycle_of_jets {σ : Type} [Fintype σ] [DecidableEq σ] (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι)
    {r : MatRep K.fixingSubgroup (Fin N) Λ} (cont : r.Cont Λ) (h : Chars 𝒯.G C → σ → Form K.fixingSubgroup (Fin N) C)
    (s : Finset (K.fixingSubgroup × Fin N)) (sup : ∀ χ i, (h χ i).support ⊆ s) (hol : ∀ i a, HolOn (𝒯.hyp t C m) fun χ => h χ i a)
    (kc : ∀ χ ∈ 𝒯.hyp t C m, ∀ i v, (h χ i).val (cob (𝒯 := 𝒯) (r.map ι) χ v) = 0)
    (c : σ → Form K.fixingSubgroup (Fin N) C⟦X⟧) (hc : ∀ i a, c i a = γ.jet fun χ => h χ i a) :
    ∀ i (v : Fin N → C⟦X⟧), ((c i).val fun g => ((locTw 𝒯.π r g).map (γ.tay pt)).mulVec v - v) = 0 := by
  intro i v
  have cs : (c i).support ⊆ s := fun a ha => by
    by_contra no
    refine Finsupp.mem_support_iff.1 ha ?_
    have e : (fun χ => h χ i a) = fun _ => (0 : C) := funext fun χ => Finsupp.notMem_support_iff.1 fun k => no (sup χ i k)
    rw [hc, e, γ.jet_const, map_zero]
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have entry (χ : Chars 𝒯.G C) (g) (a b : Fin N) : ev ι (locTw 𝒯.π r g a b) χ = tw (r.map ι) χ g a b := by
    rw [show locTw 𝒯.π r g a b = algebraMap Λ _ (r g a b) * Iwasawa.of Λ (𝒯.π g) from mul_comm _ _, ev_single]
    rfl
  have key (j : Fin N) : ∑ a ∈ s, c i a * (γ.tay pt (locTw 𝒯.π r a.1 a.2 j) - (1 : Matrix (Fin N) (Fin N) C⟦X⟧) a.2 j) = 0 := by
    let H (a : K.fixingSubgroup × Fin N) : 𝒯.hol t C m C := ⟨fun χ => h χ i a, hol i a⟩
    let E (a : K.fixingSubgroup × Fin N) : 𝒯.hol t C m C :=
      ⟨fun χ => ev ι (locTw 𝒯.π r a.1 a.2 j) χ, Torus.holOn_ev pt _⟩
    have tay_eq (a) : γ.tay pt (locTw 𝒯.π r a.1 a.2 j) = γ.jetHom C (E a) := rfl
    have : γ.jetHom C (∑ a ∈ s, H a * (E a - (1 : Matrix (Fin N) (Fin N) (𝒯.hol t C m C)) a.2 j)) = 0 := by
      refine (γ.jet_congr (g := fun _ => (0 : C)) fun χ hχ => ?_).trans ((γ.jet_const 0).trans (map_zero _))
      have k := kc χ hχ i (Pi.single j 1)
      rw [Form.val, Finsupp.sum, Finset.sum_subset (sup χ i) fun a _ ha => by rw [Finsupp.notMem_support_iff.1 ha, zero_mul]] at k
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      refine (Finset.sum_congr rfl fun a _ => ?_).trans k
      simp only [cob, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, Pi.mul_apply,
        H, E, entry]
      congr 2
      rw [Matrix.one_apply, Pi.single_apply]
      split <;> simp
    simp only [map_sum, map_mul, map_sub] at this
    refine (Finset.sum_congr rfl fun a _ => ?_).trans this
    rw [hc, tay_eq]
    congr 2
    rw [Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  rw [Form.val, Finsupp.sum, Finset.sum_subset cs fun a _ ha => by rw [Finsupp.notMem_support_iff.1 ha, zero_mul]]
  calc _ = ∑ j, v j * ∑ a ∈ s, c i a * (γ.tay pt (locTw 𝒯.π r a.1 a.2 j) - (1 : Matrix (Fin N) (Fin N) C⟦X⟧) a.2 j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.sub_apply, show v a.2 = ((1 : Matrix (Fin N) (Fin N) C⟦X⟧) *ᵥ v) a.2 by rw [Matrix.one_mulVec]]
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum, Matrix.map_apply]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by simp [key]

end ArtinAllFieldsProofs.CochainLinearForms
