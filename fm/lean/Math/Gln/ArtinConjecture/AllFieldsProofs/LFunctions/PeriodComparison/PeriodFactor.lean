import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField
open scoped Classical
namespace ArtinAllFieldsLemmas.PeriodFactorComparison
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def em (K : IntermediateField ℚ Qb) (g : GQ) : K →+* ℂ :=
  Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap K Qb))

theorem em_eq_iff (K : IntermediateField ℚ Qb) (a b : GQ) :
    em K a = em K b ↔ a⁻¹ * b ∈ K.fixingSubgroup := by
  constructor
  · intro h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hab : a x = b x := Qb.toC.injective (RingHom.congr_fun h ⟨x, hx⟩)
    show a.symm (b x) = x
    rw [← hab, AlgEquiv.symm_apply_apply]
  · intro h
    rw [IntermediateField.mem_fixingSubgroup_iff] at h
    refine RingHom.ext fun x => congrArg Qb.toC ?_
    have hx : a.symm (b x) = x := h x x.2
    exact (a.symm_apply_eq.1 hx).symm

theorem em_surj (K : IntermediateField ℚ Qb) [NumberField K] (σ : K →+* ℂ) : ∃ g : GQ, em K g = σ := by
  obtain ⟨g, hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) ArtinSoluble.Qb.toC
    (ComplexEmbedding.lift ArtinSoluble.Qb σ) (Subsingleton.elim _ _)
  exact ⟨g.symm, by rw [em, ← RingHom.comp_assoc, hg, ComplexEmbedding.lift_comp_algebraMap]⟩

def cosetEquiv (K : IntermediateField ℚ Qb) [NumberField K] : GQ ⧸ K.fixingSubgroup ≃ (K →+* ℂ) :=
  Equiv.ofBijective (fun σ => em K σ.out) <| by
    refine ⟨fun a b h => ?_, fun σ => ?_⟩
    · have h' := QuotientGroup.eq.2 ((em_eq_iff K _ _).1 h)
      rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h'
    · obtain ⟨g, rfl⟩ := em_surj K σ
      exact ⟨g, (em_eq_iff K _ _).2 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))⟩

theorem em_conj (K : IntermediateField ℚ Qb) [NumberField K] (g : GQ) :
    em K (Qb.conj * g) = ComplexEmbedding.conjugate (em K g) :=
  RingHom.ext fun _ => Qb.toComplex_conj _

theorem mem_E (B : Base p) (g : GQ) : g ∈ B.E ↔ ∀ x : ArtinAllFieldsProofs.Z.G.fieldE B, g x = x := by
  have c : IsClosed (B.E.toSubgroup : Set GQ) := OpenSubgroup.isClosed B.E
  have e : (ArtinAllFieldsProofs.Z.G.fieldE B).fixingSubgroup = B.E.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨B.E.toSubgroup, c⟩ : ClosedSubgroup GQ)
  constructor
  · intro h x
    exact x.2 ⟨g, h⟩
  · intro h
    show g ∈ B.E.toSubgroup
    rw [← e, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => h ⟨x, hx⟩

theorem mem_Phi (B : Base p) [NumberField (ArtinAllFieldsProofs.Z.G.fieldE B)] (K : IntermediateField ℚ Qb) [NumberField K]
    (h : ArtinAllFieldsProofs.Z.G.fieldE B ≤ K) (g : GQ) :
    letI := ArtinAllFieldsProofs.Z.G.algOf B h
    em K g ∈ ArtinAllFieldsProofs.Z.Φ (ArtinAllFieldsProofs.Z.G.fieldE B) (ArtinAllFieldsProofs.Z.G.embE B) K ↔ g ∈ B.type false := by
  let := ArtinAllFieldsProofs.Z.G.algOf B h
  show em K g ∈ ArtinAllFieldsProofs.Z.Φ (ArtinAllFieldsProofs.Z.G.fieldE B) (ArtinAllFieldsProofs.Z.G.embE B) K ↔ (g ∈ B.E ↔ false = false)
  rw [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, iff_true_right rfl, mem_E]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hh x
    exact Qb.toC.injective (RingHom.congr_fun hh x)
  · intro hh
    exact RingHom.ext fun x => congrArg Qb.toC (hh x)

end ArtinAllFieldsLemmas.PeriodFactorComparison

namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsLemmas.PeriodFactorComparison

theorem perEqAll_holds : ArtinAllFieldsProofs.Z.G.PerEqAll := by
  unfold ArtinAllFieldsProofs.Z.G.PerEqAll ArtinAllFieldsProofs.Z.G.PerEq
  intro p _ B _ π' k h hk
  let := algOf B h
  show Form.Per π' B.ι (B.type false) _ = _
  have : Fintype (GQ ⧸ π'.G) := Fintype.ofEquiv _ (cosetEquiv π'.K).symm
  unfold ArtinSoluble.Z.Form.Per ArtinAllFieldsProofs.Z.Per
  rw [finprod_eq_prod_of_fintype, Finset.prod_congr rfl (fun σ _ => finprod_eq_if), ← Finset.prod_filter]
  refine Finset.prod_equiv (cosetEquiv π'.K) (fun σ => ?_) (fun σ _ => ?_)
  · rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact (mem_Phi B π'.K h σ.out).symm
  · have w1 : π'.wt σ.out = {k (cosetEquiv π'.K σ)} := hk _
    have w2 : π'.wt (Qb.conj * σ.out) = {k (ComplexEmbedding.conjugate (cosetEquiv π'.K σ))} :=
      (hk (em π'.K (Qb.conj * σ.out))).trans (by rw [em_conj]; rfl)
    simp only [w1, w2, Finset.prod_singleton]
    rfl

end ArtinAllFieldsProofs.Z.G
