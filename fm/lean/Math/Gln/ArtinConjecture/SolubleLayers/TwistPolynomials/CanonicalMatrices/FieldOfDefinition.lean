import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Lifting

namespace ArtinSoluble.G.Can
open Matrix Charts Finset TwistRankBound

set_option linter.unusedSectionVars false
variable {K Q H σ : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype Q] [DecidableEq Q] [Fintype H]
  [DecidableEq H] [Nonempty H]

theorem mem_of_fixed [Finite σ] (F : Subfield K) (y : σ → K) {x : K}
    (h : ∀ (S : Sp K K) (y' : σ → K), (∀ a ∈ F, S.R a a) → (∀ s, S.R (y s) (y' s)) → S.R x x) : x ∈ F := by
  obtain ⟨A, _, hx, hy⟩ : ∃ A : Subalgebra F K, Algebra.FiniteType F A ∧ x ∈ A ∧ ∀ s, y s ∈ A :=
    ⟨Algebra.adjoin F (insert x (Set.range y)), .adjoin_of_finite (Set.toFinite _), Algebra.subset_adjoin (.inl rfl),
      fun s => Algebra.subset_adjoin (.inr ⟨s, rfl⟩)⟩
  obtain ⟨E, _, _, _, ⟨f⟩⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra F E), Algebra.FiniteType F E ∧ Nonempty (A →ₐ[F] E) := by
    obtain ⟨m, _⟩ := Ideal.exists_maximal A
    exact ⟨A ⧸ m, Ideal.Quotient.field m, Ideal.Quotient.algebra F, .quotient F m, ⟨Ideal.Quotient.mkₐ F m⟩⟩
  have := finite_of_finite_type_of_isJacobsonRing F E
  have fix (τ : E →ₐ[F] K) : τ (f ⟨x, hx⟩) = x := by
    obtain ⟨S, hS⟩ := Sp.of_spec (Spec.of_hom A.val.toRingHom (τ.comp f).toRingHom
      (fun a k => by rw [show a = 0 from Subtype.ext k, map_zero]) id)
    refine (hS ⟨x, hx⟩).unique (h S _ (fun a ha => ?_) fun s => hS ⟨_, hy s⟩) rfl
    have : S.R a (τ.comp f (algebraMap F A ⟨a, ha⟩)) := hS (algebraMap F A ⟨a, ha⟩)
    rwa [AlgHom.commutes] at this
  have : algebraMap F K (Algebra.trace F E (f ⟨x, hx⟩)) / Module.finrank F E ∈ F :=
    div_mem (Subtype.prop _) (natCast_mem _ _)
  simpa [trace_eq_sum_embeddings, fix, Module.finrank_pos.ne'] using this

theorem rational {r : ℕ} {g : Pair Q K} {G : Matrix (Q × H) (Q × H) K} {t : Bool} (b : IsBase (g false))
    (hG : RigidityCriterion (g t) G) (hr : (diff g).rank ≤ r) (uniq : ∀ g', polys g' = polys g → (diff g').rank ≤ r → Equivalent g' g)
    {F : Subfield K} (h1 : ∀ x, polys g x ∈ F) (h2 : ∀ J, pminor G J ∈ F) (z w c d) :
    (G z w + G w z) * (g false z.1 c * g false w.1 c) ∈ F ∧
      (G z w - G w z) * (g false z.1 c * g false w.1 d * g false c d) ∈ F := by
  let y := Sum.elim (ents g) fun a : _ × _ => G a.1 a.2
  have both {u v : K} (h : ∀ (S : Sp K K) (y' : _ → K), (∀ a ∈ F, S.R a a) → (∀ s, S.R (y s) (y' s)) → S.R u u ∧ S.R v v) :
      u ∈ F ∧ v ∈ F := ⟨mem_of_fixed F y fun S y' a b => (h S y' a b).1, mem_of_fixed F y fun S y' a b => (h S y' a b).2⟩
  refine both fun S y' hF hy => ?_
  obtain ⟨g', m⟩ : ∃ g' : Pair Q K, ∀ t, S.M (g t) (g' t) := ⟨Gauge.pairOfEntries (y' ∘ .inl), fun t a b => hy (.inl (t, a, b))⟩
  obtain ⟨G', M⟩ : ∃ G', S.M G G' := ⟨of fun a b => y' (.inr (a, b)), fun a b => hy (.inr (a, b))⟩
  obtain ⟨s, e, he, eg⟩ := exists_act (uniq g' (funext fun x => ((m x.1).pminor x.2).unique (hF _ (h1 x)) rfl)
    (((m false).sub (m true)).rank_le.trans hr))
  have sums : Sums (g' t) G' := ⟨fun z q => (minorSpecialisation_sum fun _ => M _ _).unique (m t _ _) (hG.row z q),
    fun z q => (minorSpecialisation_sum fun _ => M _ _).unique (m t _ _) (hG.col z q)⟩
  have eG : act s (e ∘ Prod.fst) G' = G := hG.unique
    ((pminor_act (fun _ => he _) _ _).trans (funext fun J => (M.pminor J).unique (hF _ (h2 J)) rfl)) (by
      rw [eg]; cases s; exacts [sums.gauge e, sums.transpose.gauge e])
  have alt : (g' false)ᵀ = -g' false := Matrix.ext fun i j => eq_neg_of_add_eq_zero_left <|
    ((m false j i).add (m false i j)).unique .zero (by simp [b.alt i j])
  have sq (i) : e i = e c ∨ e i = -e c := by
    obtain rfl | n := eq_or_ne i c
    · exact .inl rfl
    have k := b.alt i c
    have a : g' false c i = -g' false i c := congrFun₂ alt i c
    have n' : g' false i c ≠ 0 := fun z => b.ne_zero n (by cases s <;> simp [eg, act, gauge, a, z])
    have := he i; have := he c
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    cases s <;> simp only [eg, act, gauge, of_apply, cond_false, cond_true, transpose_apply, a] at k <;> field_simp at k
    exacts [by linear_combination k, by linear_combination -k]
  have cg {u v : K} (h : S.R u v) (e : u = v) : S.R u u := by rwa [← e] at h
  have := he c
  refine ⟨cg (((M z w).add (M w z)).mul ((m _ _ _).mul (m _ _ _))) ?_,
    cg (((M z w).sub (M w z)).mul (((m _ _ _).mul (m _ _ _)).mul (m _ _ _))) ?_⟩ <;> rw [← eG, eg] <;>
  cases s <;> rcases sq z.1 with k1 | k1 <;> rcases sq w.1 with k2 | k2 <;> rcases sq d with k3 | k3 <;>
  simp only [act, cond_false, cond_true, alt] <;>
  simp only [gauge, of_apply, transpose_apply, Matrix.neg_apply, Function.comp_apply, k1, k2, k3] <;> field_simp <;> ring

end ArtinSoluble.G.Can
