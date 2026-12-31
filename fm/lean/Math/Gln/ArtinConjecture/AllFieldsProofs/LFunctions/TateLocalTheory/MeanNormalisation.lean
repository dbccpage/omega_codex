import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.SchwartzMeanNormalisation

theorem finsum_one {α : Type} (A : Set α) :
    ∑ᶠ x, A.indicator (fun _ => (1 : ℂ)) x = (Nat.card A : ℂ) := by
  rcases A.finite_or_infinite with hA | hA
  · rw [finsum_eq_sum_of_support_subset _ (s := hA.toFinset) (by
      intro x hx
      simp only [Set.Finite.coe_toFinset]
      exact Set.mem_of_indicator_ne_zero hx)]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun x hx =>
      Set.indicator_of_mem (hA.mem_toFinset.1 hx) _)]
    simp [Set.ncard_eq_toFinset_card A hA]
  · have h : (Function.support (A.indicator (fun _ => (1 : ℂ)))) = A := by
      ext x
      simp
    rw [finsum_of_infinite_support (by rw [h]; exact hA)]
    simp [hA.card_eq_zero]

theorem finsum_cosets {G : Type} [AddCommGroup G] (L O : AddSubgroup G) (h : L ≤ O) :
    ∑ᶠ x : G ⧸ L, (O : Set G).indicator 1 x.out = (L.relIndex O : ℂ) := by
  have e : ∀ x : G ⧸ L, x.out ∈ O ↔ x ∈ QuotientAddGroup.mk' L '' (O : Set G) := by
    intro x
    constructor
    · exact fun hx => ⟨x.out, hx, x.out_eq'⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add L y
      show Quotient.out (QuotientAddGroup.mk y : G ⧸ L) ∈ O
      rw [hl]
      exact O.add_mem hy (h l.2)
  have f : (fun x : G ⧸ L => (O : Set G).indicator (1 : G → ℂ) x.out) =
      (QuotientAddGroup.mk' L '' (O : Set G)).indicator fun _ => (1 : ℂ) := by
    funext x
    by_cases hx : x.out ∈ O
    · rw [Set.indicator_of_mem (show x.out ∈ (O : Set G) from hx), Set.indicator_of_mem ((e x).1 hx)]
      rfl
    · rw [Set.indicator_of_notMem (show x.out ∉ (O : Set G) from hx),
        Set.indicator_of_notMem (fun k => hx ((e x).2 k))]
  have k := AddSubgroup.relIndex_ker O (QuotientAddGroup.mk' L)
  rw [QuotientAddGroup.ker_mk'] at k
  rw [f, finsum_one, k]
  rfl

end ArtinAllFieldsLemmas.SchwartzMeanNormalisation

theorem ArtinAllFieldsProofs.Z.X.headMeanCheck_holds : ArtinAllFieldsProofs.Z.X.HeadMeanCheck := by
  unfold ArtinAllFieldsProofs.Z.X.HeadMeanCheck
  intro K _ _ w
  set O := (w.adicCompletionIntegers K).toAddSubgroup with hO
  have key : ∃ c : ℂ, ∀ L : AddSubgroup (w.adicCompletion K), IsOpen (L : Set (w.adicCompletion K)) →
      L ≤ O → (∀ x, ∀ y ∈ L, (O : Set (w.adicCompletion K)).indicator (1 : w.adicCompletion K → ℂ) (x + y) =
        (O : Set (w.adicCompletion K)).indicator 1 x) →
      (L.relIndex O : ℂ) * c =
        ∑ᶠ x : w.adicCompletion K ⧸ L, (O : Set (w.adicCompletion K)).indicator 1 x.out :=
    ⟨1, fun L _ hL _ => by rw [mul_one, ArtinAllFieldsLemmas.SchwartzMeanNormalisation.finsum_cosets L O hL]⟩
  have hop : IsOpen (O : Set (w.adicCompletion K)) := Valued.isOpen_integer (w.adicCompletion K)
  have inv : ∀ x, ∀ y ∈ O, (O : Set (w.adicCompletion K)).indicator (1 : w.adicCompletion K → ℂ) (x + y) =
      (O : Set (w.adicCompletion K)).indicator 1 x := by
    intro x y hy
    simp only [Set.indicator_apply, SetLike.mem_coe, O.add_mem_cancel_right hy, Pi.one_apply]
  have h := Classical.epsilon_spec key O hop le_rfl inv
  rw [ArtinAllFieldsLemmas.SchwartzMeanNormalisation.finsum_cosets O O le_rfl, AddSubgroup.relIndex_self, Nat.cast_one, one_mul] at h
  exact h
