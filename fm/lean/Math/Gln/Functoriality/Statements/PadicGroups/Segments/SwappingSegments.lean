import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.Statements.Statements.AdmissibleFields.UnramifiedLines
section
open NumberField Filter Matrix Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.SegmentSwap
open WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass IsDualClass₂)
open AutomorphicTensorProduct (str AllClassesGenericPosDim LinkedSegments₂ IsUnlinked CuspidalMultisegment qs AllIrreducibleSubmodulesGeneric IR)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass)
variable {x : Pt} {a b c φ J : Cl x} {ψ : AddChar x.K Circle} {p q : Cl x × ℕ} {A B L : List (Cl x)}
theorem str_tw (h : a ∈ str p) : ∃ z : ℂ, a = tw (nu x z) p.1 := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨_, rfl⟩
theorem str_self (p : Cl x × ℕ) : ∃ z : ℂ, tw (nu x z) p.1 ∈ str p :=
  ⟨_, Multiset.mem_map.2 ⟨0, (Finset.mem_range.2 p.2.succ_pos : 0 ∈ Finset.range (p.2 + 1)), rfl⟩⟩
theorem unr_of (z w : ℂ) (e : tw (nu x z) a = tw (nu x w) b) (h : IsUnramifiedCharacterClass b) : IsUnramifiedCharacterClass a := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨-z + (w + y), ?_⟩
  have := congrArg (tw (nu x (-z))) e
  rw [AutomorphicTensorProduct.tw_nu_nu, neg_add_cancel, AutomorphicTensorProduct.tw_nu_zero, twist_charClass, twist_charClass, ← nu_add, ← nu_add] at this
  exact this
theorem not_linked_of_not_unramified_of_unramified (hp : ¬ IsUnramifiedCharacterClass p.1) (hq : IsUnramifiedCharacterClass q.1) : ¬ LinkedSegments₂ p q := by
  rintro ⟨-, -, r, -, hr⟩
  obtain ⟨z, mz⟩ := str_self p
  obtain ⟨w, mw⟩ := str_self q
  obtain ⟨u, eu⟩ := str_tw ((hr _).2 (Or.inl mz))
  obtain ⟨v, ev⟩ := str_tw ((hr _).2 (Or.inr mw))
  exact hp (unr_of z u eu (unr_of v w ev.symm hq))
theorem not_lk' (hp : ¬ IsUnramifiedCharacterClass p.1) (hq : IsUnramifiedCharacterClass q.1) : ¬ LinkedSegments₂ q p := fun ⟨a1, a2, r, a3, a4⟩ =>
  not_linked_of_not_unramified_of_unramified hp hq ⟨a2, a1, r, a3, fun c => (a4 c).trans or_comm⟩
theorem not_self (p : Cl x × ℕ) : ¬ LinkedSegments₂ p p := fun h => h.1 (Multiset.Subset.refl _)
theorem unlinked_pair_of_not_unramified_of_unramified (hp : ¬ IsUnramifiedCharacterClass p.1) (hq : IsUnramifiedCharacterClass q.1) : IsUnlinked (([p, q] : List (Cl x × ℕ)) : Multiset (Cl x × ℕ)) := by
  intro a ha b hb
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [not_self _, not_linked_of_not_unramified_of_unramified hp hq, not_lk' hp hq, not_self _]
variable (G : GoodPsi x ψ)
include G
theorem embedding_swap_adjacent (h : AllClassesGenericPosDim ψ [a, b]) (i : IR ψ [a, b]) (e : ClassEmbedsInProduct φ (A ++ b :: a :: B)) : ClassEmbedsInProduct φ (A ++ a :: b :: B) := by
  obtain ⟨α, s1, s2⟩ := LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.grp (φ := φ) (A := A) (B := B) (M := [b, a]) (by simpa using e) (by simp)
  have h' : AllClassesGenericPosDim ψ [b, a] := fun c m => h c (by simp at m ⊢; tauto)
  obtain ⟨γ, k⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_class_embeds_product (L := [a, b]) fun c m => (h c m).1
  obtain rfl := LocalHarmonicAnalysis.LinkedSegments.gu' x ψ _ _ G ((AutomorphicTensorProduct.IR.ir G h' ⟨i.2, i.1⟩).gp G (fun c m => (h' c m).2) s1) (i.1 _ k)
    (by simp [s1.supp, k.sq.supp, add_comm])
  simpa using s2.ins k
theorem quotient_swap_adjacent (h1 : AllClassesGenericPosDim ψ (A ++ a :: b :: B :)) (h : AllClassesGenericPosDim ψ [a, b]) (i : IR ψ [a, b]) (q : IsQuotientOfProduct₂ J (A ++ a :: b :: B)) :
    IsQuotientOfProduct₂ J (A ++ b :: a :: B) := by
  have h2 : AllClassesGenericPosDim ψ (A ++ b :: a :: B :) := fun c m => h1 c (by simp at m ⊢; tauto)
  obtain ⟨φ', d⟩ := (LocalHarmonicAnalysis.ClassTwistDual.ProductRelation.gd q).du
  have e1 := LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.th (LocalHarmonicAnalysis.ClassTwistDual.IsQuotientOfProduct.du (AutomorphicTensorProduct.forall2_dual_of_generic G h1) d q)
  simp only [List.map_map, Function.comp_def, mirrorClass_mirrorClass, List.map_id', List.reverse_append, List.reverse_cons,
    List.append_assoc, List.cons_append, List.nil_append] at e1
  have e2 := embedding_swap_adjacent (A := B.reverse) (B := A.reverse) G h i e1
  have e3 := LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.th e2
  have e4 : ClassEmbedsInProduct φ' ((A ++ b :: a :: B).map mirrorClass) := by
    simpa [mirrorClass_mirrorClass, List.map_reverse] using e3
  exact LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.du ((AutomorphicTensorProduct.forall2_dual_of_generic G h2).flip.imp fun _ _ => IsDualClass₂.symm) d.symm e4
omit G
theorem quotient_swap_segments_of_different_lines {A B : List (Cl x × ℕ)} (c : ∀ r ∈ A ++ p :: q :: B, Cu r.1) (hp : ¬ IsUnramifiedCharacterClass p.1) (hq : IsUnramifiedCharacterClass q.1)
    (e : IsQuotientOfProduct₂ J ((A ++ p :: q :: B).map qs)) : IsQuotientOfProduct₂ J ((A ++ q :: p :: B).map qs) := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  have cm : CuspidalMultisegment ((A ++ p :: q :: B : List (Cl x × ℕ)) : Multiset (Cl x × ℕ)) := fun r m => c r m
  have cp : CuspidalMultisegment (([p, q] : List (Cl x × ℕ)) : Multiset (Cl x × ℕ)) := fun r m => c r (by simp at m ⊢; tauto)
  have g1 : AllClassesGenericPosDim ψ ((A ++ p :: q :: B).map qs :) := cm.gn G
  have g2 : AllClassesGenericPosDim ψ ([qs p, qs q] :) := cp.gn G
  have i : IR ψ [qs p, qs q] := (AutomorphicTensorProduct.irreducible_multiset_iff G g2).1 ((AutomorphicTensorProduct.irrM_map_qs_iff_unlinked G cp).2 (unlinked_pair_of_not_unramified_of_unramified hp hq))
  simp only [List.map_append, List.map_cons] at e g1 ⊢
  exact quotient_swap_adjacent G g1 g2 i e
end AdmissibleField.SegmentSwap
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.SegmentSwap
section
variable {α : Type*} (T : List α → Prop) (P : α → Prop) (R : α → α → Prop)
theorem move (sw : ∀ A B a b, ¬ P a → P b → R a b → T (A ++ a :: b :: B) → T (A ++ b :: a :: B)) {b : α} (hb : P b) {w : List α} :
    ∀ u : List α, (∀ a ∈ u, ¬ P a ∧ R a b) → ∀ A, T (A ++ (u ++ b :: w)) → T (A ++ b :: (u ++ w)) := by
  intro u
  induction u with
  | nil => exact fun _ _ => id
  | cons d u ih =>
    intro h A e
    have := ih (fun a m => h a (by simp [m])) (A ++ [d]) (by simpa using e)
    exact sw A (u ++ w) d b (h d (by simp)).1 hb (h d (by simp)).2 (by simpa using this)
theorem move_filter_to_front_of_swap [DecidablePred P] [DecidablePred fun a => ¬ P a]
    (sw : ∀ A B a b, ¬ P a → P b → R a b → T (A ++ a :: b :: B) → T (A ++ b :: a :: B)) :
    ∀ (l u A : List α), (∀ a ∈ u, ¬ P a) → (u ++ l).Pairwise R → T (A ++ (u ++ l)) →
      T (A ++ (l.filter (fun a => P a) ++ (u ++ l.filter fun a => ¬ P a))) := by
  intro l
  induction l with
  | nil => intro u A _ _ e; simpa using e
  | cons c t ih =>
    intro u A hu pw e
    by_cases hc : P c
    · have e1 := move T P R sw hc u (fun a m => ⟨hu a m, (List.pairwise_append.1 pw).2.2 a m c (by simp)⟩) A e
      have pw' : (u ++ t).Pairwise R := by
        have := (List.pairwise_append.1 pw)
        exact List.pairwise_append.2 ⟨this.1, (List.pairwise_cons.1 this.2.1).2, fun a m b k => this.2.2 a m b (by simp [k])⟩
      have := ih u (A ++ [c]) hu pw' (by simpa using e1)
      simpa [List.filter_cons, hc] using this
    · have pw' : ((u ++ [c]) ++ t).Pairwise R := by simpa using pw
      have := ih (u ++ [c]) A (fun a m => by
        rcases List.mem_append.1 m with m | m
        · exact hu a m
        · rw [List.mem_singleton.1 m]; exact hc) pw' (by simpa using e)
      simpa [List.filter_cons, hc] using this
end
end AdmissibleField.SegmentSwap
namespace AdmissibleField
open LocalHarmonicAnalysis.LinkedSegments (Cl Cu dm IsQuotientOfProduct₂)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass)
open WeilDeligneTheory (Pt)
theorem front : AdmissibleField.UnramifiedLineDominance.UnramifiedSegmentsMoveToFront := by
  intro x l J θ hl s q
  let T : List (Cl x × ℕ) → Prop := fun m => (∀ r ∈ m, Cu r.1) ∧ IsQuotientOfProduct₂ J (m.map AutomorphicTensorProduct.qs)
  have sw : ∀ (A B : List (Cl x × ℕ)) (a b : Cl x × ℕ), ¬ (IsUnramifiedCharacterClass a.1 ∧ θ < nx a.1) → (IsUnramifiedCharacterClass b.1 ∧ θ < nx b.1) → nx b.1 ≤ nx a.1 →
      T (A ++ a :: b :: B) → T (A ++ b :: a :: B) := by
    intro A B a b ha hb r e
    have hu : ¬ IsUnramifiedCharacterClass a.1 := fun k => ha ⟨k, hb.2.trans_le r⟩
    exact ⟨fun r m => e.1 r (by simp at m ⊢; tauto), SegmentSwap.quotient_swap_segments_of_different_lines e.1 hu hb.1 e.2⟩
  have := SegmentSwap.move_filter_to_front_of_swap T (fun q => IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1) (fun a b => nx b.1 ≤ nx a.1) sw l [] [] (by simp) (by simpa using s)
    ⟨fun r m => (hl r (by simpa using m)).1, by simpa using q⟩
  simpa using this.2
end AdmissibleField
end
end
