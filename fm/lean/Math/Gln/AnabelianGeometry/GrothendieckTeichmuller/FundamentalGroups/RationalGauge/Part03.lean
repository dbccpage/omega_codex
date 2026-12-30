import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open Polynomial

private theorem exists_const_affine_form_ne_on_finite {K J : Type} [Field K] [CharZero K] [Finite J] (a b : J → K) (s d : K)
    (W : Set K) (hW : W.Finite) : ∃ c, c ≠ d ∧ ∀ j, ∀ w ∈ W, s * w + c ≠ a j * w + b j := by
  have hf : (insert d (⋃ j, (fun w => a j * w + b j - s * w) '' W)).Finite :=
    (Set.finite_iUnion fun j => hW.image _).insert d
  obtain ⟨c, hc⟩ := hf.exists_notMem
  refine ⟨c, fun e => hc (Or.inl e), fun j w hw e => hc (Or.inr ?_)⟩
  exact Set.mem_iUnion.2 ⟨j, w, hw, by simp only; linear_combination -e⟩

theorem twoGeneralForms_holds : TwoGeneralForms := by
  intro K _ _ I J _ _ S h u v hd hc hu hv
  choose a b hab using fun j => exists_eq_X_add_C_of_natDegree_le_one (hd j)
  have he : ∀ j z, (h j).eval z = a j * z + b j := fun j z => by rw [hab j]; simp
  obtain ⟨s, hs⟩ := (Set.finite_range a).exists_notMem
  have hs' : ∀ j, s - a j ≠ 0 := fun j e => hs ⟨j, by linear_combination -e⟩
  have hW : (insert u (insert v (Set.range S))).Finite :=
    ((Set.finite_range S).insert v).insert u
  obtain ⟨c0, -, h0⟩ := exists_const_affine_form_ne_on_finite a b s 0 _ hW
  obtain ⟨c1, h10, h1⟩ := exists_const_affine_form_ne_on_finite a b s c0 _
    (hW.union (Set.finite_range fun j => (b j - c0) / (s - a j)))
  let c : Fin 2 → K := ![c0, c1]
  let t : Fin 2 × J → K := fun p => (b p.2 - c p.1) / (s - a p.2)
  have ht : ∀ n j z, s * z + c n = a j * z + b j ↔ z = t (n, j) := fun n j z => by
    simp only [t]
    rw [eq_div_iff (hs' j)]
    constructor <;> intro e <;> linear_combination e
  have hci : Function.Injective c := by
    intro n m e
    fin_cases n <;> fin_cases m
    · rfl
    · exact absurd e.symm h10
    · exact absurd e h10
    · rfl
  have hout : ∀ p, t p ∉ insert u (insert v (Set.range S)) := by
    rintro ⟨n, j⟩ hm
    have e := (ht n j _).2 rfl
    fin_cases n
    · exact h0 j _ hm e
    · exact h1 j _ (Or.inl hm) e
  have h01 : ∀ j l, t (0, j) ≠ t (1, l) := fun j l e =>
    h1 l _ (Or.inr ⟨j, rfl⟩) ((ht 1 l _).2 e)
  have hcol : ∀ j l z, j ≠ l → a j * z + b j = a l * z + b l → z ∈ Set.range S :=
    fun j l z ne e => (hc j l ne).2.2 z (by
      rw [IsRoot.def, eval_sub, he, he, e, sub_self])
  have hti : Function.Injective t := by
    rintro ⟨n, j⟩ ⟨m, l⟩ e
    have hnm : n = m := by
      fin_cases n <;> fin_cases m
      · rfl
      · exact absurd e (h01 j l)
      · exact absurd e.symm (h01 l j)
      · rfl
    subst hnm
    by_contra ne
    have ne' : j ≠ l := fun e' => ne (by rw [e'])
    exact hout (n, j) (Or.inr (Or.inr (hcol j l _ ne'
      (((ht n j _).2 rfl).symm.trans ((ht n l _).2 e)))))
  let T : Set K := Set.range S ∪ Set.range t
  have hT : T.Finite := (Set.finite_range S).union (Set.finite_range t)
  let k : Fin 2 → K[X] := fun n => C s * X + C (c n)
  have hk : ∀ n z, (k n).eval z = s * z + c n := fun n z => by simp [k]
  have hkd : ∀ n, (k n).natDegree ≤ 1 := fun n => natDegree_linear_le
  have hr : Set.range (Function.Embedding.subtype (· ∈ T)) = T := Subtype.range_coe
  have huT : u ∉ T := by
    rintro (e | ⟨p, e⟩)
    · exact hu e
    · exact hout p (Or.inl e)
  have hvT : v ∉ T := by
    rintro (e | ⟨p, e⟩)
    · exact hv e
    · exact hout p (Or.inr (Or.inl e))
  have hroot : ∀ p q : Fin 2 ⊕ J, p ≠ q → ∀ z,
      (Sum.elim k h p).eval z = (Sum.elim k h q).eval z →
      z ∈ Set.range S ∨ ∃ n j, z = t (n, j) ∧ ({p, q} : Set (Fin 2 ⊕ J)) = {.inr j, .inl n} := by
    rintro (n | j) (m | l) ne z e <;> simp only [Sum.elim_inl, Sum.elim_inr, hk, he] at e
    · exact absurd (congrArg _ (hci (add_left_cancel e))) ne
    · exact Or.inr ⟨n, l, (ht _ _ _).1 e, Set.pair_comm _ _⟩
    · exact Or.inr ⟨m, j, (ht _ _ _).1 e.symm, rfl⟩
    · exact Or.inl (hcol j l z (fun e' => ne (congrArg _ e')) e)
  have hroot' : ∀ p q : Fin 2 ⊕ J, p ≠ q → ∀ z,
      (Sum.elim k h p).eval z = (Sum.elim k h q).eval z → z ∈ T := fun p q ne z e =>
    (hroot p q ne z e).imp id fun ⟨n, j, e', _⟩ => ⟨(n, j), e'.symm⟩
  have hdeg : ∀ p : Fin 2 ⊕ J, (Sum.elim k h p).natDegree ≤ 1 := by
    rintro (n | j)
    · exact hkd n
    · exact hd j
  refine ⟨T, hT.to_subtype, Function.Embedding.subtype (· ∈ T),
    ⟨fun x => ⟨S x, Or.inl ⟨x, rfl⟩⟩, fun x y e => S.injective (congrArg Subtype.val e)⟩, k,
    by ext x; rfl, by rw [hr]; exact huT, by rw [hr]; exact hvT, hkd, ?_, ?_⟩
  · intro p q ne
    refine ⟨fun e => huT (hroot' p q ne u (by rw [e])), Splits.of_natDegree_le_one
      ((natDegree_sub_le _ _).trans (max_le (hdeg p) (hdeg q))), fun r hr' => ?_⟩
    rw [hr]
    rw [IsRoot.def, eval_sub, sub_eq_zero] at hr'
    exact hroot' p q ne r hr'
  · intro n j
    refine ⟨t (n, j), fun p q ne => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rcases hroot p q ne _ e with e' | ⟨m, l, e', e''⟩
      · exact absurd (Or.inr (Or.inr e')) (hout (n, j))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hti e')
        exact e''
    · have e0 : (k n).eval (t (n, j)) = (h j).eval (t (n, j)) := by
        rw [hk, he]; exact (ht n j _).2 rfl
      rcases Set.pair_eq_pair_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e0.symm
      · exact e0

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
