import Mathlib

namespace ArthurParameters.Carrier.Germs
open Filter
variable {k Ω A B : Type} [Field k] [Field Ω] [Algebra k Ω] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

theorem exists_algHom (R : A → B → Prop) (total : ∀ a, ∃ b, R a b) (unique : ∀ a b b', R a b → R a b' → b = b')
    (const : ∀ c, R (algebraMap k A c) (algebraMap k B c)) (ring : ∀ a a' b b', R a b → R a' b' → R (a + a') (b + b') ∧ R (a * a') (b * b')) :
    ∃ φ : A →ₐ[k] B, ∀ a, R a (φ a) := by
  choose φ h using total
  have c (c) := unique _ _ _ (h _) (const c)
  exact ⟨⟨⟨⟨⟨φ, by simpa using c 1⟩, fun a b => unique _ _ _ (h _) (ring _ _ _ _ (h a) (h b)).2⟩, by simpa using c 0,
    fun a b => unique _ _ _ (h _) (ring _ _ _ _ (h a) (h b)).1⟩, c⟩, h⟩

theorem exists_point [IsAlgClosed k] [Algebra.FiniteType k A] {I : Ideal A} (h : I ≠ ⊤) : ∃ c : A →ₐ[k] k, ∀ a ∈ I, c a = 0 := by
  obtain ⟨m, _, l⟩ := I.exists_le_maximal h
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  exact ⟨(IsAlgClosed.lift (R := k)).comp (Ideal.Quotient.mkₐ k m), fun a h => by simp [Ideal.Quotient.eq_zero_iff_mem.2 (l h)]⟩

variable (k Ω) in
structure Place where
  graph : Subalgebra k (Ω × k)
  eq_zero {x : k} : (0, x) ∈ graph → x = 0

namespace Place
variable {q : Place k Ω} {w w' : Ω} {x y : k} (α : A →ₐ[k] Ω)

theorem unique (h : (w, x) ∈ q.graph) (h' : (w, y) ∈ q.graph) : x = y := sub_eq_zero.1 (q.eq_zero (by simpa using sub_mem h h'))

theorem congr {a : Ω × k} (h : a ∈ q.graph) (e : a.1 = w) (e' : a.2 = x) : (w, x) ∈ q.graph := by subst e e'; exact h

theorem exists_of_ker (c : A →ₐ[k] k) (h : ∀ a, α a = 0 → c a = 0) : ∃ q : Place k Ω, ∀ a, (α a, c a) ∈ q.graph :=
  ⟨⟨(α.prod c).range, fun ⟨a, e⟩ => (congrArg Prod.snd e).symm.trans (h a (congrArg Prod.fst e))⟩, fun a => ⟨a, rfl⟩⟩

theorem exists_hom (h : ∀ a, ∃ x, (α a, x) ∈ q.graph) : ∃ c : A →ₐ[k] k, ∀ a, (α a, c a) ∈ q.graph :=
  exists_algHom _ h (fun _ _ _ => unique) (fun c => by simpa using q.graph.algebraMap_mem c) fun _ _ _ _ a b => by
    simpa using And.intro (add_mem a b) (mul_mem a b)

variable (k Ω) in
def generic : Filter (Place k Ω) := ⨅ w, 𝓟 {q | ∃ x, (w, x) ∈ q.graph}

variable (k) in
theorem defined (w : Ω) : ∀ᶠ q in generic k Ω, ∃ x, (w, x) ∈ q.graph := mem_iInf_of_mem w (mem_principal_self _)

theorem eventually_hom [h : Algebra.FiniteType k A] : ∀ᶠ q in generic k Ω, ∃ c : A →ₐ[k] k, ∀ a, (α a, c a) ∈ q.graph := by
  obtain ⟨t, top⟩ := h
  refine (t.eventually_all.2 fun a _ => defined k (α a)).mono fun q h => exists_hom α fun a => ?_
  simpa using Algebra.adjoin_le (S := (q.graph.map (.fst k Ω k)).comap α) (fun a m => by simpa using h a m) (top.ge (x := a) trivial)

variable [IsAlgClosed k]

theorem exists_centre {C : Subalgebra k Ω} (fg : C.FG) (V : ValuationSubring Ω) (l : ∀ w ∈ C, w ∈ V) :
    ∃ q : Place k Ω, ∀ w ∈ C, ∃ x, (w, x) ∈ q.graph ∧ (V.valuation w < 1 → x = 0) := by
  have := (Subalgebra.fg_iff_finiteType _).1 fg
  obtain ⟨c, z⟩ := exists_point (k := k) (Ideal.comap_ne_top (C.val.toRingHom.codRestrict V fun w => l w w.2) (IsLocalRing.maximalIdeal.isMaximal V).ne_top)
  exact (exists_of_ker C.val c (by simp +contextual [-Subtype.forall])).imp fun q h w m =>
    ⟨_, h ⟨w, m⟩, fun lt => z ⟨w, m⟩ ((V.valuation_lt_one_iff _).2 lt)⟩

instance : (generic k Ω).NeBot := (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {t} fin =>
  (exists_centre (k := k) (Subalgebra.fg_def.2 ⟨t, fin, rfl⟩) ⊤ fun _ _ => trivial).imp fun _ h =>
    Set.mem_iInter₂.2 fun w m => (h w (Algebra.subset_adjoin m)).imp fun _ => And.left

theorem eq_of_eventually (h : ∀ᶠ q in generic k Ω, ∃ x, (w, x) ∈ q.graph ∧ (w', x) ∈ q.graph) : w = w' := by
  by_contra n
  obtain ⟨q, ⟨x, a, b⟩, y, c⟩ := (h.and (defined k (w - w')⁻¹)).exists
  exact zero_ne_one (unique (by simpa [sub_ne_zero.2 n] using mul_mem (sub_mem a b) c) q.graph.one_mem)

end Place
end ArthurParameters.Carrier.Germs
