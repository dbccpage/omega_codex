import Gln.AnabelianGeometry.Foundations.FieldTheory.TranscendenceDegree.Chain

noncomputable section
open scoped Classical
open scoped IntermediateField.algebraAdjoinAdjoin

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

def existsClosedIntermediateMissing : Prop := ∀ (κ₀ Ω : Type) [Field κ₀] [IsAlgClosed κ₀] [Field Ω] [IsAlgClosed Ω]
  [Algebra κ₀ Ω] (g : ℕ) (t : Fin (g + 1) → Ω) (s : Set Ω), AlgebraicIndependent κ₀ t →
  Algebra.IsAlgebraic (Algebra.adjoin κ₀ (Set.range t)) Ω → AlgebraicIndepOn κ₀ id s →
  Cardinal.mk s + 1 ≤ (g : Cardinal) →
  ∃ k' : IntermediateField κ₀ Ω, IsAlgClosed k' ∧ (∀ x : Ω, IsAlgebraic (Algebra.adjoin κ₀ s) x → x ∈ k') ∧
    Algebra.trdeg κ₀ k' = (g : Cardinal) ∧ Algebra.trdeg k' Ω = 1 ∧ ∃ j : Fin g, t (Fin.castSucc j) ∉ k'

theorem existsClosedIntermediateMissing_holds : existsClosedIntermediateMissing := by
  intro κ₀ Ω _ _ _ _ _ g t s ht halg hs hcs
  have : FaithfulSMul κ₀ Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap κ₀ Ω).injective
  have htb : IsTranscendenceBasis κ₀ t :=
    (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic).mpr ⟨ht, halg⟩
  have htr : Algebra.trdeg κ₀ Ω = ((g + 1 : ℕ) : Cardinal) := by
    rw [← htb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have halg2 : Algebra.IsAlgebraic (Algebra.adjoin κ₀ (s ∪ Set.range t)) Ω :=
    ⟨fun x => (halg.isAlgebraic x).tower_top_of_subalgebra_le
      (Algebra.adjoin_mono Set.subset_union_right)⟩
  obtain ⟨u, hsu, hut, hu⟩ := exists_isTranscendenceBasis_between (R := κ₀) s (s ∪ Set.range t)
    Set.subset_union_left hs
  have hcard : Cardinal.mk u = ((g + 1 : ℕ) : Cardinal) := by rw [hu.cardinalMk_eq_trdeg, htr]
  have hj : ∃ j : Fin g, t (Fin.castSucc j) ∈ u ∧ t (Fin.castSucc j) ∉ s := by
    by_contra hno
    push Not at hno
    have hsub : u ⊆ s ∪ {t (Fin.last g)} := by
      intro z hz
      rcases hut hz with h | ⟨i, rfl⟩
      · exact Or.inl h
      · by_cases hi : i = Fin.last g
        · exact Or.inr (hi ▸ rfl)
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          exact Or.inl (hno j hz)
    have h1 := Cardinal.mk_le_mk_of_subset hsub
    have h2 := Cardinal.mk_union_le s ({t (Fin.last g)} : Set Ω)
    rw [Cardinal.mk_singleton] at h2
    have h3 : Cardinal.mk u ≤ (g : Cardinal) := h1.trans (h2.trans hcs)
    rw [hcard] at h3
    norm_cast at h3
    omega
  obtain ⟨j, hju, hjs⟩ := hj
  set i : u := ⟨t (Fin.castSucc j), hju⟩
  have hsplit := (AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hu.1
  set x : u → Ω := Subtype.val with hx
  set t' : Set Ω := x '' ({i}ᶜ) with ht'
  let K0 := IntermediateField.adjoin κ₀ t'
  let E := algebraicClosure K0 Ω
  let k'' : IntermediateField κ₀ Ω := E.restrictScalars κ₀
  have hEc : IsAlgClosed E := (algebraicClosure.isAlgClosure (F := K0) (E := Ω)).isAlgClosed
  have hk''c : IsAlgClosed k'' := hEc
  have hmemE : ∀ z : Ω, IsAlgebraic (Algebra.adjoin κ₀ t') z → z ∈ k'' := by
    intro z hz
    show z ∈ E
    rw [mem_algebraicClosure_iff]
    exact IntermediateField.isAlgebraic_adjoin_iff.mpr hz
  have hst' : s ⊆ t' := by
    intro z hz
    refine ⟨⟨z, hsu hz⟩, ?_, rfl⟩
    intro hzi
    apply hjs
    have : (⟨z, hsu hz⟩ : u) = i := hzi
    have := congrArg Subtype.val this
    have h' : z = t (Fin.castSucc j) := this
    rw [← h']
    exact hz
  have hmem : ∀ j' : {j' // j' ≠ i}, x j' ∈ k'' := by
    intro j'
    apply hmemE
    exact isAlgebraic_algebraMap (⟨x j', Algebra.subset_adjoin ⟨j', j'.2, rfl⟩⟩ : Algebra.adjoin κ₀ t')
  have hind : AlgebraicIndependent κ₀ (fun j' : {j' // j' ≠ i} => (⟨x j', hmem j'⟩ : k'')) :=
    AlgebraicIndependent.of_comp (f := k''.val) hsplit.1
  have hm1 : Cardinal.mk {j' // j' ≠ i} = (g : Cardinal) := by
    have : Finite u := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0)
    have e1 := Cardinal.mk_sum_compl ({i} : Set u)
    rw [hcard, Cardinal.mk_singleton] at e1
    have hfin : Cardinal.mk ↑({i} : Set u)ᶜ < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite _
    obtain ⟨p, hp⟩ := Cardinal.lt_aleph0.mp hfin
    have e2 : Cardinal.mk {j' // j' ≠ i} = Cardinal.mk ↑({i} : Set u)ᶜ := rfl
    rw [e2, hp]
    rw [hp] at e1
    norm_cast at e1 ⊢
    omega
  have ha : (g : Cardinal) ≤ Algebra.trdeg κ₀ k'' := hm1 ▸ hind.cardinalMk_le_trdeg
  have htrb : Transcendental k'' (x i) := by
    intro halgb
    have h1 : IsAlgebraic E (x i) := halgb
    have h2 : IsAlgebraic K0 (x i) := IsAlgebraic.restrictScalars (R := K0) h1
    exact hsplit.2 (IntermediateField.isAlgebraic_adjoin_iff.mp h2)
  have hc : 1 ≤ Algebra.trdeg k'' Ω := by
    have hu1 : AlgebraicIndependent k'' (fun _ : Unit => x i) :=
      (algebraicIndependent_unique_type_iff).mpr htrb
    have := hu1.cardinalMk_le_trdeg
    rwa [Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one] at this
  have : FaithfulSMul κ₀ k'' := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap κ₀ k'').injective
  have : FaithfulSMul k'' Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k'' Ω).injective
  have hsum := _root_.trdeg_add_eq (R := κ₀) (S := k'') (A := Ω)
  rw [htr] at hsum
  obtain ⟨hA, hB⟩ := cardinal_eq_and_eq_one_of_add_eq_succ hsum ha hc
  refine ⟨k'', hk''c, ?_, hA, hB, j, ?_⟩
  · intro z hz
    exact hmemE z (hz.tower_top_of_subalgebra_le (Algebra.adjoin_mono hst'))
  · intro hin
    exact htrb (isAlgebraic_algebraMap (⟨x i, hin⟩ : k''))

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
