import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.WellDefinedness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.SchwartzMeanExistence

section group
variable {G : Type} [AddCommGroup G]

theorem out_eq {h : G → ℂ} {Λ : AddSubgroup G} (hΛ : ∀ x, ∀ y ∈ Λ, h (x + y) = h x) (x : G) :
    h (QuotientAddGroup.mk x : G ⧸ Λ).out = h x := by
  obtain ⟨⟨y, hy⟩, e⟩ := QuotientAddGroup.mk_out_eq_add Λ x
  rw [e]; exact hΛ x y hy

theorem sum_refine {h : G → ℂ} {M Λ : AddSubgroup G} (hle : M ≤ Λ) (hi : M.relIndex Λ ≠ 0)
    (hΛ : ∀ x, ∀ y ∈ Λ, h (x + y) = h x) (hfin : {q : G ⧸ Λ | h q.out ≠ 0}.Finite) :
    ∑ᶠ x : G ⧸ M, h x.out = (M.relIndex Λ : ℂ) * ∑ᶠ x : G ⧸ Λ, h x.out := by
  have : (M.addSubgroupOf Λ).FiniteIndex := ⟨hi⟩
  have : Finite (Λ ⧸ M.addSubgroupOf Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Λ ⧸ M.addSubgroupOf Λ) := Fintype.ofFinite _
  let e := AddSubgroup.quotientEquivProdOfLE hle
  have hM : ∀ x, ∀ y ∈ M, h (x + y) = h x := fun x y hy => hΛ x y (hle hy)
  have key : ∀ x : G ⧸ M, h x.out = h (e x).1.out := fun x => by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [out_eq hM]
    exact (out_eq hΛ g).symm
  rw [finsum_congr key, finsum_comp_equiv e (f := fun p => h p.1.out)]
  rw [finsum_curry (fun p : (G ⧸ Λ) × (Λ ⧸ M.addSubgroupOf Λ) => h p.1.out)
    ((hfin.prod Set.finite_univ).subset fun p hp => ⟨hp, Set.mem_univ _⟩)]
  rw [mul_finsum _ _]
  · refine finsum_congr fun a => ?_
    simp [finsum_eq_sum_of_fintype, AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card]

end group

section place
variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {h : w.adicCompletion K → ℂ}

theorem finite_support (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) {Λ : AddSubgroup (w.adicCompletion K)}
    (ho : IsOpen (Λ : Set (w.adicCompletion K))) (hΛ : ∀ x, ∀ y ∈ Λ, h (x + y) = h x) :
    {q : w.adicCompletion K ⧸ Λ | h q.out ≠ 0}.Finite := by
  have := QuotientAddGroup.discreteTopology ho
  refine ((hs.2.image continuous_quotient_mk').finite_of_discrete).subset fun q hq => ?_
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨g, subset_tsupport h (fun e => hq ((out_eq hΛ g).trans e)), rfl⟩

theorem index_ne_zero {Λ : AddSubgroup (w.adicCompletion K)}
    (ho : IsOpen (Λ : Set (w.adicCompletion K))) :
    Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup ≠ 0 := by
  have : CompactSpace (w.adicCompletionIntegers K).toAddSubgroup :=
    inferInstanceAs (CompactSpace (w.adicCompletionIntegers K : Set (w.adicCompletion K)))
  have : Finite ((w.adicCompletionIntegers K).toAddSubgroup ⧸
      Λ.addSubgroupOf (w.adicCompletionIntegers K).toAddSubgroup) :=
    AddSubgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
  exact AddSubgroup.index_ne_zero_of_finite

theorem sum_scaled (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) {M Λ : AddSubgroup (w.adicCompletion K)}
    (hm : IsOpen (M : Set (w.adicCompletion K))) (ho : IsOpen (Λ : Set (w.adicCompletion K)))
    (hle : M ≤ Λ) (hΛO : Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup)
    (hΛ : ∀ x, ∀ y ∈ Λ, h (x + y) = h x) :
    (∑ᶠ x : w.adicCompletion K ⧸ M, h x.out) / (M.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) =
      (∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out) / (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) := by
  have hi := AddSubgroup.relIndex_mul_relIndex M Λ _ hle hΛO
  have h0 := index_ne_zero hm
  rw [← hi] at h0 ⊢
  rw [sum_refine hle (left_ne_zero_of_mul h0) hΛ (finite_support hs ho hΛ), Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (left_ne_zero_of_mul h0))

theorem exists_mean (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) :
    ∃ c : ℂ, ∀ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) →
      Λ ≤ (w.adicCompletionIntegers K).toAddSubgroup → (∀ x, ∀ y ∈ Λ, h (x + y) = h x) →
      (Λ.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ) * c =
        ∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out := by
  by_cases he : ∃ Λ₀ : AddSubgroup (w.adicCompletion K), IsOpen (Λ₀ : Set (w.adicCompletion K)) ∧
      Λ₀ ≤ (w.adicCompletionIntegers K).toAddSubgroup ∧ ∀ x, ∀ y ∈ Λ₀, h (x + y) = h x
  · obtain ⟨Λ₀, o₀, l₀, p₀⟩ := he
    refine ⟨(∑ᶠ x : w.adicCompletion K ⧸ Λ₀, h x.out) /
      (Λ₀.relIndex (w.adicCompletionIntegers K).toAddSubgroup : ℂ), fun Λ o l q => ?_⟩
    have hm : IsOpen ((Λ ⊓ Λ₀ : AddSubgroup (w.adicCompletion K)) : Set (w.adicCompletion K)) := o.inter o₀
    rw [← sum_scaled hs hm o₀ inf_le_right l₀ p₀, sum_scaled hs hm o inf_le_left l q]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (index_ne_zero o))
  · exact ⟨0, fun Λ o l q => (he ⟨Λ, o, l, q⟩).elim⟩

end place

end ArtinAllFieldsLemmas.SchwartzMeanExistence

theorem ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headMeanExists_holds : ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadMeanExists := by
  intro K _ _ w h hs
  exact Classical.epsilon_spec (ArtinAllFieldsLemmas.SchwartzMeanExistence.exists_mean hs)
