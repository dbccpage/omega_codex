import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Global
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity WithZero Nodal Point Module Finset

variable {k E : Type} [Field k] [CommRing E] [Algebra k E] {s Z : Finset (Point k E)} {m : ℕ} {f : E} {P : Point k E}

open Classical in
def bound (s Z : Finset (Point k E)) (m : ℕ) (P : Point k E) : ℤ :=
  (if P ∈ s then m else 0) - if P ∈ Z then 1 else 0

def divisorOn (s Z : Finset (Point k E)) (m : ℕ) (c : Component k E) : Divisor k c.F :=
  ∑ v ∈ c.part s, .single v m - ∑ v ∈ c.part Z, .single v 1

theorem divisorOn_apply (c : Component k E) (v) : divisorOn s Z m c v = bound s Z m ⟨c, v⟩ := by
  classical
  simp [divisorOn, bound, Finsupp.single_apply]

theorem degree_divisorOn (c : Component k E) : (divisorOn s Z m c).degree = m * #(c.part s) - #(c.part Z) := by
  simp [divisorOn, mul_comm]

open Classical in
theorem card_part (c : Component k E) (s : Finset (Point k E)) : #(c.part s) = #{P ∈ s | P.component = c} := by
  refine card_bij (fun v _ => ⟨c, v⟩) (by simp) (by simp) ?_
  rintro ⟨c', v⟩ h
  obtain ⟨h, rfl⟩ := mem_filter.1 h
  exact ⟨v, by simpa, rfl⟩

variable [IsFunctionRing k E]

theorem sum_card_part (s : Finset (Point k E)) : ∑ c : Component k E, (#(c.part s) : ℤ) = #s := by
  simpa using sum_part s fun _ => (1 : ℤ)

def space (s Z : Finset (Point k E)) (m : ℕ) : Submodule k E := ⨅ P : Point k E, P.stalk (bound s Z m P)

theorem mem_space : f ∈ space s Z m ↔ ∀ P : Point k E, f ∈ P.stalk (bound s Z m P) := Submodule.mem_iInf _

theorem mem_space_empty : f ∈ space s ∅ m ↔ (∀ P ∈ s, f ∈ P.stalk m) ∧ ∀ P ∉ s, f ∈ P.stalk 0 := by
  rw [mem_space, ← forall_and]
  exact forall_congr' fun P => by by_cases h : P ∈ s <;> simp [bound, h]

theorem space_le {l : ℕ} (h : m ≤ l) : space s Z m ≤ space s ∅ l := fun f hf =>
  mem_space.2 fun P => mem_of_le (mem_space.1 hf P) (by simp only [bound, notMem_empty, ite_false]; split_ifs <;> omega)

theorem exists_mem_space (hf : ∀ P ∉ s, f ∈ P.stalk 0) : ∃ m, f ∈ space s ∅ m := by
  choose m hm using fun P : Point k E => P.exists_mem_stalk f
  exact ⟨s.sup m, mem_space_empty.2 ⟨fun P hP => mem_of_le (hm P) (mod_cast le_sup hP), hf⟩⟩

theorem mem_space_iff_restrict :
    f ∈ space s Z m ↔ ∀ c : Component k E, c.restrict f ∈ sections (divisorOn s Z m c) :=
  mem_space.trans ⟨fun h c v => divisorOn_apply c v ▸ h ⟨c, v⟩, fun h ⟨c, v⟩ => divisorOn_apply c v ▸ h c v⟩

variable (s Z m) in
def spaceEquiv : space s Z m ≃ₗ[k] ∀ c : Component k E, sections (divisorOn s Z m c) :=
  .ofBijective (.pi fun c => c.restrict.toLinearMap.restrict fun _ hf => mem_space_iff_restrict.1 hf c) <| by
    refine ⟨fun f h e => Subtype.ext (ext_restrict k fun c => congrArg Subtype.val (congrFun e c)), fun a => ?_⟩
    obtain ⟨f, hf⟩ := exists_restrict_eq fun c => (a c).1
    exact ⟨⟨f, mem_space_iff_restrict.2 fun c => hf c ▸ (a c).2⟩, funext fun c => Subtype.ext (hf c)⟩

variable [IsAlgClosed k]

instance instFiniteDimensionalSubtypeMemSubmoduleSpace : FiniteDimensional k (space s Z m) := .equiv (spaceEquiv s Z m).symm

theorem eval_eq_zero_of_mem_space (hf : f ∈ space s Z m) (hs : P ∉ s) (hZ : P ∈ Z) : P.eval f = 0 :=
  coeff_eq_zero (mem_space.1 hf P) (by simp [bound, hs, hZ])

def nodalSpace (X : Gluing k E) (s : Finset (Point k E)) (m : ℕ) : Submodule k E :=
  space s ∅ m ⊓ ⨅ P, LinearMap.eqLocus (X.partner P).eval P.eval

theorem mem_nodalSpace {X : Gluing k E} :
    f ∈ nodalSpace X s m ↔ f ∈ space s ∅ m ∧ ∀ P, (X.partner P).eval f = P.eval f := by
  simp [nodalSpace]

instance instFiniteDimensionalSubtypeMemSubmoduleNodalSpace (X : Gluing k E) : FiniteDimensional k (nodalSpace X s m) := Submodule.finiteDimensional_inf_left ..

omit [IsFunctionRing k E] [IsAlgClosed k] in
theorem partner_mem {X : Gluing k E} (h : P ∈ X.branches) : X.partner P ∈ X.branches := by
  simpa [X.mem_branches, eq_comm] using h

omit [IsFunctionRing k E] [IsAlgClosed k] in
theorem partner_eq {X : Gluing k E} (h : P ∉ X.branches) : X.partner P = P := by simpa [X.mem_branches] using h

theorem mem_nodalSpace_iff_regular {X : Gluing k E} (hs : ∀ P ∈ X.branches, P ∉ s) :
    f ∈ nodalSpace X s m ↔ (∀ P ∈ s, f ∈ P.stalk m) ∧ ∀ P ∉ s, f ∈ X.regular P := by
  rw [mem_nodalSpace, mem_space_empty, and_assoc]
  refine and_congr_right' ⟨fun h P hP => ⟨h.1 P hP, h.1 _ ?_, h.2 P⟩, fun h => ⟨fun P hP => (h P hP).1, fun P => ?_⟩⟩ <;>
    by_cases hb : P ∈ X.branches
  exacts [hs _ (partner_mem hb), by rwa [partner_eq hb], (h P (hs P hb)).2.2, by rw [partner_eq hb]]

variable [CharZero k]

variable (k E) in
def eulerChar : ℤ := ∑ c : Component k E, (1 - genus k c.F : ℤ)

theorem finrank_space (h : ∀ c : Component k E, 2 * genus k c.F + #(c.part Z) ≤ m * #(c.part s)) :
    (finrank k (space s Z m) : ℤ) = m * #s - #Z + eulerChar k E := by
  have pi (K : Component k E → Type) [∀ c, Field (K c)] [∀ c, Algebra k (K c)] [∀ c, IsFunctionField k (K c)]
      (D : ∀ c, Divisor k (K c)) : finrank k (∀ c, sections (D c)) = ∑ c, finrank k (sections (D c)) :=
    finrank_pi_fintype k
  rw [(spaceEquiv s Z m).finrank_eq.trans (pi Component.F _), Nat.cast_sum, ← sum_card_part s, ← sum_card_part Z,
    eulerChar, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have := h c
  zify at this
  rw [finrank_sections_of_lt] <;> rw [degree_divisorOn] <;> omega

theorem exists_mem_space_valuation (P : Point k E)
    (h : 2 * genus k P.component.F + #(P.component.part Z) ≤ #(P.component.part s)) :
    ∃ f ∈ space s Z 1, P.valuation f = exp (bound s Z 1 P) := by
  classical
  obtain ⟨u, hu, e⟩ := exists_mem_sections_valuation_eq (D := divisorOn s Z 1 P.component)
    (by rw [degree_divisorOn]; omega) P.place
  obtain ⟨f, hf⟩ := (spaceEquiv s Z 1).surjective (Pi.single P.component ⟨u, hu⟩)
  have := congrArg Subtype.val (congrFun hf P.component)
  rw [Pi.single_eq_same] at this
  exact ⟨f, f.2, (congrArg _ this).trans (e.trans (congrArg _ (divisorOn_apply ..)))⟩

theorem finrank_le_of_glued {S : Finset (Point k E)} {M : Submodule k E} (hM : M ≤ space s ∅ m) (hZ : Z ⊆ S)
    (hS : ∀ P ∈ S, P ∉ s) (glued : ∀ P ∈ Z, ∃ Q ∈ S, Q ∉ Z ∧ ∀ f ∈ M, P.eval f = Q.eval f)
    (h : ∀ c : Component k E, 2 * genus k c.F + #(c.part S) ≤ m * #(c.part s)) :
    (finrank k M : ℤ) ≤ m * #s - #Z + eulerChar k E := by
  classical
  have := Submodule.finiteDimensional_of_le hM
  let Λ : M →ₗ[k] (S \ Z : Finset _) → k := .pi fun P => P.1.eval ∘ₗ M.subtype
  have hker : (LinearMap.ker Λ).map M.subtype ≤ space s S m := by
    rintro _ ⟨f, hf, rfl⟩
    have h₀ (Q) (h₁ : Q ∈ S) (h₂ : Q ∉ Z) : Q.eval f = 0 := congrFun hf ⟨Q, mem_sdiff.2 ⟨h₁, h₂⟩⟩
    refine mem_space.2 fun P => ?_
    by_cases hP : P ∈ S
    · refine mem_of_coeff ((mem_space_empty.1 (hM f.2)).2 P (hS P hP)) ?_ (by simp [bound, hP, hS P hP])
      by_cases hPZ : P ∈ Z
      · obtain ⟨Q, h₁, h₂, e⟩ := glued P hPZ
        exact (e f f.2).trans (h₀ Q h₁ h₂)
      · exact h₀ P hP hPZ
    · simpa [bound, hP] using mem_space.1 (hM f.2) P
  have h₁ := Submodule.finrank_mono hker
  have h₂ := (LinearMap.range Λ).finrank_le
  rw [Submodule.finrank_map_subtype_eq] at h₁
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h₂
  have := Λ.finrank_range_add_finrank_ker
  have := finrank_space h
  have := card_sdiff_add_card_eq_card hZ
  omega

theorem sum_degree (X : Gluing k E) : ∑ c, X.degree c = #X.branches - 2 * eulerChar k E := by
  rw [← sum_card_part, eulerChar, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun c _ => by change _ + (#(c.part X.branches) : ℤ) = _; ring

end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
