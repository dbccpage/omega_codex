import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ComplexEmbeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField
open scoped Classical
namespace ArtinAllFieldsLemmas.HeckeCharacterCriticality
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G
variable {p : ℕ} [Fact p.Prime]

theorem fix_iff (B : Base p) (g : GQ) : (∀ x ∈ fieldE B, g x = x) ↔ g ∈ B.E := by
  have h := InfiniteGalois.fixingSubgroup_fixedField (k := ℚ) (K := Qb)
    ⟨B.E.toSubgroup, B.E.isClosed⟩
  rw [← IntermediateField.mem_fixingSubgroup_iff]
  exact iff_of_eq (congrArg (fun H => g ∈ H) h)

theorem mem_Phi_iff (B : Base p) [NumberField (fieldE B)] (K : IntermediateField ℚ Qb) [NumberField K]
    (h : fieldE B ≤ K) (g : GQ) :
    letI := algOf B h
    Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap K Qb)) ∈ ArtinAllFieldsProofs.Z.Φ (fieldE B) (embE B) K ↔ g ∈ B.E := by
  letI := algOf B h
  simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, Finset.mem_univ, true_and]
  refine Iff.trans ?_ (fix_iff B g)
  constructor
  · intro e x hx
    exact Qb.toC.injective (RingHom.congr_fun e ⟨x, hx⟩)
  · intro e
    refine RingHom.ext fun x => ?_
    exact congrArg Qb.toC (e x.1 x.2)

theorem critIff : CritIff (p := p) := by
  unfold CritIff
  intro B _ π' k h hk
  letI := algOf B h
  unfold Form.Critical
  have hw : ∀ g : GQ, π'.wt g = {k (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap π'.K Qb)))} :=
    fun g => hk _
  constructor
  · intro hc σ
    obtain ⟨g, hg⟩ := ArtinAllFieldsProofs.Z.G.embSurj_holds π'.K σ
    subst hg
    have hm := mem_Phi_iff B π'.K h g
    have hi := hc g _ (by rw [hw]; exact Finset.mem_singleton_self _)
    simp only [Base.type, Set.mem_setOf_eq, iff_true] at hi
    exact ⟨fun hs => hi.2 (hm.1 hs), fun hs => not_lt.1 fun hl => hs (hm.2 (hi.1 hl))⟩
  · intro hc g n hn
    rw [hw, Finset.mem_singleton] at hn
    subst hn
    have hm := mem_Phi_iff B π'.K h g
    obtain ⟨hc1, hc2⟩ := hc (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap π'.K Qb)))
    simp only [Base.type, Set.mem_setOf_eq, iff_true]
    refine ⟨fun hl => by_contra fun hg => ?_, fun hg => hc1 (hm.2 hg)⟩
    have := hc2 fun hs => hg (hm.1 hs)
    omega

end ArtinAllFieldsLemmas.HeckeCharacterCriticality

theorem ArtinAllFieldsProofs.Z.G.critIffAll_holds : ArtinAllFieldsProofs.Z.G.CritIffAll := by
  unfold ArtinAllFieldsProofs.Z.G.CritIffAll
  intro p _
  exact ArtinAllFieldsLemmas.HeckeCharacterCriticality.critIff

end
