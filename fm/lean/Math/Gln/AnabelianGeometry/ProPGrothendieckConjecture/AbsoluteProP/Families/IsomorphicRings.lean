import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial Filter Topology

theorem exists_uncountable_pairwise_not_rel {α : Type} (s : Setoid α) (hs : ∀ x, {y | s x y}.Countable) (W : Set α) (hW : ¬ W.Countable) :
    ∃ Z ⊆ W, ¬ Z.Countable ∧ Z.Pairwise fun x y => ¬ s x y := by
  let t : Setoid W := s.comap Subtype.val
  refine ⟨Set.range fun q : Quotient t => (q.out : α), ?_, fun hZ => hW ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.2
  · refine (hZ.biUnion fun z _ => hs z).mono fun w hw => ?_
    exact Set.mem_biUnion ⟨Quotient.mk t ⟨w, hw⟩, rfl⟩ (Quotient.mk_out (s := t) ⟨w, hw⟩)
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ hne h
    exact hne (by rw [(Quotient.out_equiv_out (s := t)).1 h])

theorem curvePolynomial_zero_one_eq {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K] (x : K) :
    cv ({0, 1} : Finset k) x = X * (X - 1) * (X - C x) := by
  rw [cv, Finset.prod_pair zero_ne_one]
  simp [mul_comm]

def ringEquivSetoid {K : Type} (A : K → Type) [∀ x, Mul (A x)] [∀ x, Add (A x)] : Setoid K :=
  ⟨fun x y => Nonempty (A x ≃+* A y), ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩⟩

theorem exists_uncountable_pairwise_isEmpty_ringEquiv {K : Type} (A : K → Type) [∀ x, Mul (A x)] [∀ x, Add (A x)] (hs : ∀ x, {y | Nonempty (A x ≃+* A y)}.Countable)
    (W : Set K) (hW : ¬ W.Countable) : ∃ Z ⊆ W, ¬ Z.Countable ∧ Z.Pairwise fun x y => IsEmpty (A x ≃+* A y) := by
  obtain ⟨Z, h1, h2, h3⟩ := exists_uncountable_pairwise_not_rel (ringEquivSetoid A) hs W hW
  exact ⟨Z, h1, h2, fun x hx y hy hne => not_nonempty_iff.1 (h3 hx hy hne)⟩

theorem is_of_is_of_is_common_left {p : ℕ} {K : Type} [Field K] {f g h : K[X]} (a : HasIsomorphicProPGroups p f g) (b : HasIsomorphicProPGroups p f h) : HasIsomorphicProPGroups p g h := by
  obtain ⟨e⟩ := a
  obtain ⟨e'⟩ := b
  exact ⟨e.symm.trans e'⟩

theorem not_mem_range_algebraMap_of_fu {p : ℕ} {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K] (hp : p.Prime) {x : K}
    (hx : IsFullPoint p ({0, 1} : Finset k) x) : x ∉ Set.range (algebraMap k K) := by
  rintro ⟨a, rfl⟩
  have h := hx (fun b => if b = 0 then 1 else 0) 1 a (by rw [Finset.prod_pair zero_ne_one]; simp) 0 (by simp)
  exact hp.one_lt.ne' (by simpa using h)

theorem hasIsomorphicProPGroups_of_norm_eq {p : ℕ} {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K] {x y : K}
    (h1 : (∀ a ∈ ({0, 1} : Finset k), Algebra.norm k (y - algebraMap k K a) = Algebra.norm k (x - algebraMap k K a)) →
      HasIsomorphicProPGroups p (cv ({0, 1} : Finset k) x) (cv ({0, 1} : Finset k) y))
    (h2 : Algebra.norm k y = Algebra.norm k x) (h3 : Algebra.norm k (y - 1) = Algebra.norm k (x - 1)) :
    HasIsomorphicProPGroups p (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C y)) := by
  rw [curvePolynomial_zero_one_eq, curvePolynomial_zero_one_eq] at h1
  refine h1 fun a ha => ?_
  rcases Finset.mem_insert.1 ha with rfl | ha
  · simpa using h2
  · rw [Finset.mem_singleton.1 ha]
    simpa using h3

theorem uncountableFourPuncturedLines_of (hAD : IsomorphicGroupsOfEqualNorms) (hEX : FullPointExists) (hIF : NormFibreNearPoint) (hCT : IsomorphicPuncturedLines) : UncountableFourPuncturedLines := by
  classical
  intro p _ K _ _ _ hp hD h3
  obtain ⟨x, hx⟩ := hEX p K hp hD.1 h3
  have hr : x ∉ Set.range (algebraMap ℚ_[p] K) := @not_mem_range_algebraMap_of_fu p _ _ _ (_) _ _ Fact.out _ hx
  have hU := hAD p K hp ℚ_[p] _ x hD (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]) hx
  have hU' : {y : K | Algebra.norm ℚ_[p] y = Algebra.norm ℚ_[p] x → Algebra.norm ℚ_[p] (y - 1) = Algebra.norm ℚ_[p] (x - 1) →
      HasIsomorphicProPGroups p (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C y))} ∈ 𝓝 x :=
    hU.mono fun y hy => @hasIsomorphicProPGroups_of_norm_eq p _ _ _ (_) _ _ _ _ hy
  have hW := hIF p K hp h3 x hr _ hU'
  obtain ⟨Z, hZ, hc, hP⟩ := exists_uncountable_pairwise_isEmpty_ringEquiv (fun x : K => Localization.Away (X * (X - 1) * (X - C x))) (hCT p K hp) _ fun h => hW
    ((h.union (Set.toFinite ({0, 1} : Set K)).countable).mono (Set.subset_sdiff_union _ _))
  have hI : ∀ y ∈ Z, HasIsomorphicProPGroups p (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C y)) := fun y hy =>
    (hZ hy).1.1 (hZ hy).1.2.1 (hZ hy).1.2.2
  exact ⟨Z, hc, fun h => (hZ h).2 (.inl rfl), fun h => (hZ h).2 (.inr rfl),
    fun y hy y' hy' hne => ⟨is_of_is_of_is_common_left (hI y hy) (hI y' hy'), hP hy hy' hne⟩⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
