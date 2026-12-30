import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.TranscendenceDegreeTwo
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.TangentRelation
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.NonzeroDerivation

noncomputable section

open TensorProduct

namespace PadicSections.G.TangentLinesMeet

theorem genericTangentLinesMeet_holds : PadicSections.G.TrisecantLemmaStatement.GenericTangentLinesMeet := by
  intro k F Ω _ _ _ _ _ _ hF dr U e a hdr hU htr ha hrel
  classical
  have hinj : ∀ i j, i ≠ j →
      Function.Injective (Algebra.TensorProduct.productMap (e i) (e j)) :=
    fun i j h => PadicSections.G.InjectiveOfFree.inj_of_free hF (e i) (e j) (htr i j h)
  obtain ⟨G, hG⟩ := hF.1
  let N : IntermediateField k Ω := (e 2).fieldRange
  let T : Set Ω := (e 0) '' (G : Set F) ∪ (e 1) '' (G : Set F)
  let L : IntermediateField N Ω := IntermediateField.adjoin N T
  have hTfin : T.Finite := (G.finite_toSet.image _).union (G.finite_toSet.image _)
  have hfg : Algebra.EssFiniteType N L :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite hTfin)
  have sub : ∀ i, (e i) '' (G : Set F) ⊆ T → ∀ x, e i x ∈ L := by
    intro i hi x
    have hx : e i x ∈ (IntermediateField.adjoin k (G : Set F)).map (e i) := by
      rw [hG]
      exact ⟨x, trivial, rfl⟩
    rw [IntermediateField.adjoin_map] at hx
    have hle : IntermediateField.adjoin k ((e i) '' (G : Set F)) ≤ L.restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz => IntermediateField.subset_adjoin N T (hi hz))
    simpa using hle hx
  have mem : ∀ i x, e i x ∈ L := by
    intro i x
    match i with
    | ⟨0, _⟩ => exact sub 0 Set.subset_union_left x
    | ⟨1, _⟩ => exact sub 1 Set.subset_union_right x
    | ⟨2, _⟩ =>
      have := L.algebraMap_mem (⟨e 2 x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩ : N)
      simpa using this
  let e' : Fin 3 → F →+* L := fun i => (e i).toRingHom.codRestrict L (mem i)
  have hcoe : ∀ i x, ((e' i x : L) : Ω) = e i x := fun _ _ => rfl
  have hek : ∀ i c, e' i (algebraMap k F c) = e' 2 (algebraMap k F c) := fun i c =>
    Subtype.ext (((e i).commutes c).trans ((e 2).commutes c).symm)
  obtain ⟨i0, hi0⟩ : ∃ i, a i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha (funext hcon)
  obtain ⟨ν, hν⟩ : ∃ ν : Module.Dual L Ω, ν (a i0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hi0 ((Module.forall_dual_apply_eq_zero_iff L (a i0)).mp hcon)
  let a' : Fin 3 → L := fun i => ν (a i)
  have rel' : ∀ u ∈ U, ∑ i, a' i * e' i u = 0 := by
    intro u hu
    have h := congrArg ν (hrel u hu)
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : a i * e i u = (e' i u) • a i := by
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe, mul_comm]
    rw [this, map_smul, smul_eq_mul]
    exact mul_comm _ _
  by_cases h2 : a' 2 = 0
  · refine ⟨fun j => ((![a' 0, 0, a' 1, 0] j : L) : Ω), ?_, ?_⟩
    · intro hc
      have c0 : a' 0 = 0 := Subtype.ext (congrFun hc 0)
      have c2 : a' 1 = 0 := Subtype.ext (congrFun hc 2)
      apply hν
      match i0 with
      | ⟨0, _⟩ => exact c0
      | ⟨1, _⟩ => exact c2
      | ⟨2, _⟩ => exact h2
    · intro u hu
      have h := rel' u hu
      rw [Fin.sum_univ_three, h2, zero_mul, add_zero] at h
      have h' := congrArg (fun z : L => (z : Ω)) h
      push_cast at h'
      simp only [hcoe] at h'
      show (a' 0 : Ω) * e 0 u + ((0 : L) : Ω) * e 0 (dr u) + (a' 1 : Ω) * e 1 u +
        ((0 : L) : Ω) * e 1 (dr u) = 0
      push_cast
      linear_combination h'
  let α : Fin 3 → L := fun i => a' i / a' 2
  have hα2 : α 2 = 1 := div_self h2
  have h2' : (a' 2 : Ω) ≠ 0 := by exact_mod_cast h2
  have relα : ∀ u ∈ U, ∑ i, α i * e' i u = 0 := by
    intro u hu
    have e3 : ∑ i, α i * e' i u = (∑ i, a' i * e' i u) / a' 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp only [α]; ring
    rw [e3, rel' u hu, zero_div]
  have hα0 : α 0 ≠ 0 := by
    intro h0
    have ha0 : a' 0 = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h h2
    apply PadicSections.G.NonzeroDerivationExistence.nz (e 1) (e 2) (hinj 1 2 (by decide)) U (by omega) (a' 1 : Ω)
      (a' 2 : Ω) h2'
    intro u hu
    have h := rel' u hu
    rw [Fin.sum_univ_three, ha0, zero_mul, zero_add] at h
    have h' := congrArg (fun z : L => (z : Ω)) h
    push_cast at h'
    simpa only [hcoe] using h'
  have hα1 : α 1 ≠ 0 := by
    intro h0
    have ha1 : a' 1 = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h h2
    apply PadicSections.G.NonzeroDerivationExistence.nz (e 0) (e 2) (hinj 0 2 (by decide)) U (by omega) (a' 0 : Ω)
      (a' 2 : Ω) h2'
    intro u hu
    have h := rel' u hu
    rw [Fin.sum_univ_three, ha1, zero_mul, add_zero] at h
    have h' := congrArg (fun z : L => (z : Ω)) h
    push_cast at h'
    simpa only [hcoe] using h'
  have htrans : ¬ Algebra.IsAlgebraic N L := by
    intro halg
    obtain ⟨-, ⟨x0, hx0, -⟩, -⟩ := hF
    let z : L := ⟨e 0 x0, mem 0 x0⟩
    obtain ⟨p, hp0, hpz⟩ := halg.isAlgebraic z
    have hpz' : Polynomial.aeval (e 0 x0) p = 0 := by
      have := congrArg L.val hpz
      rw [← Polynomial.aeval_algHom_apply, map_zero] at this
      exact this
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at hpz'
    choose f hf using fun j : Fin (p.natDegree + 1) => AlgHom.mem_fieldRange.mp (p.coeff j).2
    have hsum : ∑ j : Fin (p.natDegree + 1), e 0 (x0 ^ (j : ℕ)) * e 2 (f j) = 0 := by
      rw [← hpz']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf j, map_pow, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_comm]
    have hz := PadicSections.G.LinearRelationDescent.eq_zero_of_linearIndependent_of_sum_mul_eq_zero (e 0) (e 2) (hinj 0 2 (by decide)) _
      (PadicSections.G.NonzeroDerivationExistence.linearIndependent_pow_of_transcendental₁₅ x0 hx0 _) f hsum
    apply hp0
    have hl : p.leadingCoeff = 0 := by
      have h1 := hf ⟨p.natDegree, by omega⟩
      rw [hz, map_zero] at h1
      exact_mod_cast h1.symm
    exact Polynomial.leadingCoeff_eq_zero.mp hl
  obtain ⟨δ, hδ⟩ := PadicSections.G.NonzeroDerivationExistence.nd htrans
  have hne : ∃ i x, δ (e' i x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hδ
    let K := PadicSections.G.DerivationKernelIntermediateField.derivationKernelField₃ (k := N) (RingHom.id L) (fun z => δ z)
      (fun a b => map_add δ a b) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
      (fun c => δ.map_algebraMap c)
    have hle : L ≤ K.map L.val := by
      show IntermediateField.adjoin N T ≤ _
      refine IntermediateField.adjoin_le_iff.mpr fun z hz => ?_
      refine ⟨⟨z, IntermediateField.subset_adjoin N T hz⟩, ?_, rfl⟩
      rcases hz with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩
      · exact hcon 0 y
      · exact hcon 1 y
    refine Derivation.ext fun y => ?_
    obtain ⟨y', hy', hyy⟩ := hle y.2
    have hy : y' = y := Subtype.ext hyy
    rw [Derivation.zero_apply, ← hy]
    exact hy'
  have hδ2 : ∀ x, δ (e' 2 x) = 0 := fun x => by
    have : e' 2 x = algebraMap N L ⟨e 2 x, AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩ := Subtype.ext rfl
    rw [this, Derivation.map_algebraMap]
  obtain ⟨c, hc0, hcrel⟩ := PadicSections.G.TangentRelation.core hF dr hdr U e' hek α hα0 hα1 hα2 relα
    (fun z => δ z) (map_add δ) (fun a b => by simp [Derivation.leibniz, smul_eq_mul]) hδ2 hne
  refine ⟨fun j => (c j : Ω), ?_, ?_⟩
  · intro h
    apply hc0
    funext j
    exact Subtype.ext (congrFun h j)
  · intro u hu
    have h' := congrArg (fun z : L => (z : Ω)) (hcrel u hu)
    push_cast at h'
    simpa only [hcoe] using h'

end PadicSections.G.TangentLinesMeet
