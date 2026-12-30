import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExistence

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial KummerReductionSourceData

theorem constantBaseChange_places_over_place (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (v : ValuationSubring K)
    (hv : v ∈ PlacesOverSubfield (K := K) k) :
    {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}.Finite ∧
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}.ncard =
        B.HPlace.deg (⟨v, hv.2, hv.1⟩ : B.HPlace k K) := by
  classical
  obtain ⟨t, θ, P, hL, hPi, hdeg⟩ := exists_local_data_of_isFunField k K hK v hv
  have hF := isFunField_of_isConstantBaseChange k K Q F ι s hK h
  have hθ : ∀ V : B.HPlace (AlgebraicClosure k) F, V.1.comap ι = v → ι θ ∈ V.1 := fun V hV => by
    have : θ ∈ V.1.comap ι := hV ▸ hL.hθv
    exact this
  let T : Set (AlgebraicClosure k) := ↑(P.map (algebraMap k (AlgebraicClosure k))).roots.toFinset
  have h1 : ∀ V ∈ {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}, PlaceValue V (ι θ) ∈ T := by
    intro V hV
    simp only [T, Finset.mem_coe, Multiset.mem_toFinset]
    exact mem_roots_of_valuation_sub_lt_one k ι h.1 v θ V hV hL.hθv P hL.hPm hL.hP _ (fontaineMazurCompatibleSystem₂_value hF (hθ V hV))
  have h2 : Set.InjOn (fun V : B.HPlace (AlgebraicClosure k) F => PlaceValue V (ι θ))
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v} := by
    intro V hV W hW e
    have hrW := fontaineMazurCompatibleSystem₂_value hF (hθ W hW)
    simp only at e
    rw [← e] at hrW
    exact place_eq_of_comap_eq_of_valuation_sub_lt_one k K Q F ι s hK h v t θ P hL V W hV hW _ (fontaineMazurCompatibleSystem₂_value hF (hθ V hV)) hrW
  have hfin : {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}.Finite := by
    refine Set.Finite.of_finite_image ?_ h2
    exact (Finset.finite_toSet _).subset (by rintro _ ⟨V, hV, rfl⟩; exact h1 V hV)
  refine ⟨hfin, ?_⟩
  have hc : {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = v}.ncard = T.ncard := by
    refine Set.ncard_congr (fun V _ => PlaceValue V (ι θ)) h1 (fun V W hV hW e => h2 hV hW e) ?_
    intro r hr
    simp only [T, Finset.mem_coe, Multiset.mem_toFinset] at hr
    obtain ⟨V, hV, hrV⟩ := exists_place_over_of_root k K Q F ι s hK h v hv t θ P hL hPi r hr
    exact ⟨V, hV, placeValue_eq hrV⟩
  rw [hc, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup
    (Polynomial.nodup_roots (hL.hPs.map (f := algebraMap k (AlgebraicClosure k)))),
    IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map, hdeg]


theorem constantBaseChange_places_over_finite_set (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (S : Set (ValuationSubring K))
    (hSf : S.Finite) (hSP : S ⊆ PlacesOverSubfield (K := K) k) :
    {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι ∈ S}.Finite ∧
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι ∈ S}.ncard =
        ∑ᶠ (P : B.HPlace k K) (_ : P.1 ∈ S), P.deg := by
  classical
  let d : ValuationSubring K → ℕ := fun v =>
    if hv : v ∈ PlacesOverSubfield (K := K) k then B.HPlace.deg (⟨v, hv.2, hv.1⟩ : B.HPlace k K) else 0
  have key : ∀ T : Finset (ValuationSubring K), (↑T : Set (ValuationSubring K)) ⊆ PlacesOverSubfield (K := K) k →
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι ∈ (↑T : Set (ValuationSubring K))}.Finite ∧
      {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι ∈ (↑T : Set (ValuationSubring K))}.ncard =
        ∑ v ∈ T, d v := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hsub
      have haP : a ∈ PlacesOverSubfield (K := K) k := hsub (by simp)
      have hA := constantBaseChange_places_over_place k K Q F ι s hK h a haP
      obtain ⟨hf, hn⟩ := ih (fun x hx => hsub (by simp [hx]))
      have e : {V : B.HPlace (AlgebraicClosure k) F |
          V.1.comap ι ∈ (↑(insert a T) : Set (ValuationSubring K))} =
          {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = a} ∪
            {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι ∈ (↑T : Set (ValuationSubring K))} := by
        ext V; simp [Finset.coe_insert]
      have hdisj : Disjoint {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι = a}
          {V : B.HPlace (AlgebraicClosure k) F | V.1.comap ι ∈ (↑T : Set (ValuationSubring K))} := by
        rw [Set.disjoint_left]
        intro V hV hV'
        simp only [Set.mem_ofPred_eq, Finset.mem_coe] at hV hV'
        exact ha (hV ▸ hV')
      rw [e]
      refine ⟨hA.1.union hf, ?_⟩
      rw [Set.ncard_union_eq hdisj hA.1 hf, hA.2, hn, Finset.sum_insert ha]
      simp only [d, dif_pos haP]
  obtain ⟨T, rfl⟩ := hSf.exists_finset_coe
  obtain ⟨h1, h2⟩ := key T hSP
  refine ⟨h1, h2.trans ?_⟩
  rw [← finsum_mem_coe_finset]
  symm
  refine finsum_mem_eq_of_bijOn (s := {P : B.HPlace k K | P.1 ∈ (↑T : Set (ValuationSubring K))})
    (fun P => P.1) ⟨fun P hP => hP, fun P _ Q _ e => Subtype.ext e, fun v hv =>
      ⟨⟨v, (hSP hv).2, (hSP hv).1⟩, hv, rfl⟩⟩ ?_
  intro P hP
  have hPl : P.1 ∈ PlacesOverSubfield (K := K) k := hSP hP
  simp only [d, dif_pos hPl]
  rfl

end ConstantBaseChange
end G
end PadicSections
