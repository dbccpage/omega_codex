import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.Statements

namespace PadicSections
namespace G

open IntermediateField

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem exists_closureAut_extending_lift (hS : IsFiniteFunctionFieldSetting p ka E A) (φ : Lifts E A A) :
    ∃ T : GaloisClosureAutGroup E A, ∀ x : φ.carrier, T x = φ.emb x := by
  have hcl : IsAlgClosure E A := hS.2.2.2.2
  have : IsAlgClosed A := hcl.isAlgClosed
  have : Algebra.IsAlgebraic E A := hcl.isAlgebraic
  obtain ⟨τ, hτ⟩ := IntermediateField.exists_algHom_of_splits
    (fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic (R := E) s).isIntegral, IsAlgClosed.splits _⟩)
    φ.emb
  refine ⟨AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ), fun x => ?_⟩
  show τ x = φ.emb x
  rw [← hτ]
  rfl

def PlaceMatchingLifts (L : IntermediateField E A) (W W' : ValuationSubring A) : Set (Lifts E A A) :=
  {φ | L ≤ φ.carrier ∧ (∀ x : φ.carrier, (x : A) ∈ L → φ.emb x = x) ∧
    ∀ x : φ.carrier, ((x : A) ∈ W' ↔ φ.emb x ∈ W)}

theorem placesConjugateOverIntermediate_of_simpleExt (hF : PlacesConjugateSimpleExt p ka E A) : PlacesConjugateOverIntermediate p ka E A := by
  intro hS L W W' hW hW' hag
  classical
  have h0 : (⟨L, L.val⟩ : Lifts E A A) ∈ PlaceMatchingLifts L W W' :=
    ⟨le_rfl, fun x _ => rfl, fun x => (hag x x.2).symm⟩
  have hub : ∀ c ⊆ PlaceMatchingLifts L W W', IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ PlaceMatchingLifts L W W', ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    refine ⟨Lifts.union c hc, ⟨?_, ?_, ?_⟩, fun z hz => Lifts.le_union c hc hz⟩
    · exact (hcs hy).1.trans (Lifts.le_union c hc hy).1
    · intro x hxL
      obtain ⟨hle, heq⟩ := Lifts.le_union c hc hy
      have h1 := heq ⟨x, (hcs hy).1 hxL⟩
      have e : inclusion hle ⟨(x : A), (hcs hy).1 hxL⟩ = x := Subtype.ext rfl
      rw [e] at h1
      rw [h1]
      exact (hcs hy).2.1 _ hxL
    · intro x
      have hx : (x : A) ∈ ⨆ i : c, i.1.carrier := by
        rw [← Lifts.carrier_union c hc]; exact x.2
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      have dir : Directed (· ≤ ·) (fun i : c => i.1.carrier) :=
        hc.directedOn.directed_val.mono_comp _ fun _ _ h => h.1
      rw [← SetLike.mem_coe, coe_iSup_of_directed dir, Set.mem_iUnion] at hx
      obtain ⟨⟨z, hz⟩, hxz⟩ := hx
      obtain ⟨hle, heq⟩ := Lifts.le_union c hc hz
      have e : inclusion hle ⟨(x : A), hxz⟩ = x := Subtype.ext rfl
      have h1 := heq ⟨x, hxz⟩
      rw [e] at h1
      rw [h1]
      exact (hcs hz).2.2 ⟨x, hxz⟩
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ _ hub _ h0
  have hms : m ∈ PlaceMatchingLifts L W W' := hm.prop
  obtain ⟨T, hT⟩ := exists_closureAut_extending_lift hS m
  have hall : ∀ a : A, a ∈ m.carrier := by
    intro a
    by_contra ha
    have hW'' : W.comap (T : A →+* A) ≠ ⊤ := by
      intro ht; apply hW; rw [eq_top_iff]; intro z _
      obtain ⟨z', rfl⟩ := T.surjective z
      have : z' ∈ W.comap (T : A →+* A) := by rw [ht]; exact ValuationSubring.mem_top _
      exact (ValuationSubring.mem_comap).1 this
    have hagK : ∀ x ∈ m.carrier, x ∈ W.comap (T : A →+* A) ↔ x ∈ W' := by
      intro x hx
      rw [ValuationSubring.mem_comap]
      show T x ∈ W ↔ _
      rw [show T x = m.emb ⟨x, hx⟩ from hT ⟨x, hx⟩]
      exact (hms.2.2 ⟨x, hx⟩).symm
    obtain ⟨ρ, hρK, hρ⟩ := hF hS m.carrier a _ W' hW'' hW' hagK
    have hKK' : m.carrier ≤ IntermediateField.adjoin E ((m.carrier : Set A) ∪ {a}) :=
      fun x hx => IntermediateField.subset_adjoin E _ (Or.inl hx)
    let n : Lifts E A A := ⟨IntermediateField.adjoin E ((m.carrier : Set A) ∪ {a}),
      ((T : A →ₐ[E] A).comp (ρ : A →ₐ[E] A)).comp
        (IntermediateField.adjoin E ((m.carrier : Set A) ∪ {a})).val⟩
    have hTρ : ∀ (x : A) (hx : x ∈ m.carrier), T (ρ x) = m.emb ⟨x, hx⟩ := by
      intro x hx; rw [hρK x hx]; exact hT ⟨x, hx⟩
    have hmn : m ≤ n := ⟨hKK', fun x => hTρ x x.2⟩
    have hns : n ∈ PlaceMatchingLifts L W W' := by
      refine ⟨hms.1.trans hKK', fun x hxL => ?_, fun x => ?_⟩
      · show T (ρ (x : A)) = x
        rw [hTρ x (hms.1 hxL)]
        exact hms.2.1 ⟨x, hms.1 hxL⟩ hxL
      · show (x : A) ∈ W' ↔ T (ρ (x : A)) ∈ W
        rw [hρ x x.2, ValuationSubring.mem_comap]
        rfl
    have hnm : n ≤ m := hm.2 hns hmn
    exact ha (hnm.1 (IntermediateField.subset_adjoin E _ (Or.inr rfl)))
  refine ⟨T, fun x hx => ?_, ?_⟩
  · rw [hT ⟨x, hall x⟩]
    exact hms.2.1 ⟨x, hall x⟩ hx
  · ext x
    simp only [ValuationSubringImage, ValuationSubring.mem_comap]
    show T.symm x ∈ W' ↔ x ∈ W
    have h1 := hms.2.2 ⟨T.symm x, hall _⟩
    rw [← hT ⟨T.symm x, hall _⟩] at h1
    simpa only [AlgEquiv.apply_symm_apply] using h1

end G
end PadicSections
