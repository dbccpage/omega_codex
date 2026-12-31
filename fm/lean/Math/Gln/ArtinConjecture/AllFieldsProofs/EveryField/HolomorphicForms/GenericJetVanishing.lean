import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericDefs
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


omit [NeZero N] in
theorem genJet_kill (γ : Path 𝒯 t C m) {V : MatRep K.fixingSubgroup (Fin N) C} {Fr : Blk.Frame K} {w : Fin N → ℤ}
    {e : Chars 𝒯.G C → cmType K t × Fin N → K.fixingSubgroup → Fin N → C} (he : IsExps t m V Fr w e)
    {σ : Type} (h : Chars 𝒯.G C → σ → Form K.fixingSubgroup (Fin N) C) (s : Finset (K.fixingSubgroup × Fin N))
    (sup : ∀ χ i, (h χ i).support ⊆ s) (hol : ∀ i a, HolOn (𝒯.hyp t C m) fun χ => h χ i a)
    (ke : ∀ χ ∈ 𝒯.hyp t C m, ∀ i a, (h χ i).val (e χ a) = 0)
    (c : σ → Form K.fixingSubgroup (Fin N) C⟦X⟧) (hc : ∀ i a, c i a = γ.jet fun χ => h χ i a) (i : σ) (a : cmType K t × Fin N) :
    (c i).val (fun g j => γ.jet fun χ => e χ a g j) = 0 := by
  classical
  have hcs : (c i).support ⊆ s := by
    intro b hb
    by_contra hbs
    apply Finsupp.mem_support_iff.1 hb
    have h0 : (fun χ => h χ i b) = fun _ => (0 : C) := funext fun χ => by
      by_contra hne
      exact hbs (sup χ i (Finsupp.mem_support_iff.2 hne))
    rw [hc, h0, Path.jet_const]
    simp
  have hv : ∀ χ, (h χ i).val (e χ a) = ∑ b ∈ s, h χ i b * e χ a b.1 b.2 := fun χ => by
    unfold Form.val
    exact Finsupp.sum_of_support_subset _ (sup χ i) _ (fun _ _ => zero_mul _)
  have lhs : (c i).val (fun g j => γ.jet fun χ => e χ a g j) = ∑ b ∈ s, γ.jet (fun χ => h χ i b) * γ.jet (fun χ => e χ a b.1 b.2) := by
    unfold Form.val
    exact (Finsupp.sum_of_support_subset (c i) hcs (fun b r => r * γ.jet (fun χ => e χ a b.1 b.2)) (fun _ _ => zero_mul _)).trans (Finset.sum_congr rfl fun b _ => by rw [hc])
  let H : σ → K.fixingSubgroup × Fin N → 𝒯.hol t C m C := fun i b => ⟨fun χ => h χ i b, hol i b⟩
  let E : K.fixingSubgroup × Fin N → 𝒯.hol t C m C := fun b => ⟨fun χ => e χ a b.1 b.2, he.hol a b.1 b.2⟩
  have key : ∑ b ∈ s, γ.jet (fun χ => h χ i b) * γ.jet (fun χ => e χ a b.1 b.2) = γ.jetHom C (∑ b ∈ s, H i b * E b) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; rfl
  rw [lhs, key]
  have hval : ((∑ b ∈ s, H i b * E b : 𝒯.hol t C m C) : Chars 𝒯.G C → C) = fun χ => (h χ i).val (e χ a) := by
    funext χ
    rw [hv χ]
    simp [H, E]
  show γ.jet ((∑ b ∈ s, H i b * E b : 𝒯.hol t C m C) : Chars 𝒯.G C → C) = 0
  rw [hval]
  rw [Path.jet_congr γ (g := fun _ => (0 : C)) (fun χ hχ => ke χ hχ i a), Path.jet_const]
  simp

end ArtinAllFieldsProofs.CochainLinearForms
