import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Model

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity WithZero Nodal Module Finset
open Point hiding IsExpansion

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {E : Type} [CommRing E] [Algebra k E] [IsFunctionRing k E]

theorem genus_eq_of_equiv {F F' : Type} [Field F] [Algebra k F] [IsFunctionField k F] [Field F'] [Algebra k F']
    [IsFunctionField k F'] (e : F ≃ₐ[k] F') : genus k F = genus k F' := by
  algebraize [e.toAlgHom.toRingHom]
  obtain ⟨R, hR, h⟩ := riemannHurwitz k F F'
  obtain rfl : R = 0 := Finsupp.ext fun w => by
    rw [hR, Place.ramificationIndex_eq_one_of_surjective (φ := IsScalarTower.toAlgHom k F F') e.surjective]; rfl
  rw [← (LinearEquiv.ofBijective (Algebra.linearMap F F') e.bijective).finrank_eq, finrank_self, map_zero] at h
  omega

structure Complement (c : Component k E) (E' : Type) [CommRing E'] [Algebra k E'] [IsFunctionRing k E'] where
  restrict : E →ₐ[k] E'
  surjective : Function.Surjective restrict
  component : Component k E' ↪ Component k E
  exists_component : ∀ d, (∃ d', component d' = d) ↔ d ≠ c
  genus_eq : ∀ d, genus k (component d).F = genus k d.F
  point : Point k E' → Point k E
  component_point : ∀ P, (point P).component = component P.component
  valuation_point : ∀ P f, (point P).valuation f = P.valuation (restrict f)
  exists_point : ∀ P : Point k E, P.component ≠ c → ∃ P', point P' = P

theorem exists_complement (c : Component k E) :
    ∃ (E' : Type) (_ : CommRing E') (_ : Algebra k E') (_ : IsFunctionRing k E'), Nonempty (Complement c E') := by
  classical
  obtain ⟨E', _, _, π, hπ, p, hpπ, inj⟩ : ∃ (E' : Type) (_ : CommRing E') (_ : Algebra k E') (π : E →ₐ[k] E'),
      Function.Surjective π ∧ ∃ p : ∀ d : {d // d ≠ c}, E' →ₐ[k] d.1.F,
        (∀ d f, p d (π f) = d.1.restrict f) ∧ ∀ f, (∀ d, p d f = 0) → f = 0 := by
    refine ⟨∀ d : {d // d ≠ c}, d.1.F, inferInstance, inferInstance, AlgHom.pi fun d => d.1.restrict, fun a => ?_,
      Pi.evalAlgHom k _, fun _ _ => rfl, fun _ => funext⟩
    obtain ⟨f, hf⟩ := exists_restrict_eq fun d => if h : d ≠ c then a ⟨d, h⟩ else 0
    exact ⟨f, funext fun d => by simp [hf, d.2]⟩
  have hp (d) : Function.Surjective (p d) := d.1.restrict_surjective.forall.2 fun f => ⟨π f, hpπ d f⟩
  have := IsFunctionRing.of_family p hp inj
  have onto (d : Component k E') : Function.Surjective (d.restrict.comp π) := d.restrict_surjective.comp hπ
  obtain ⟨e, he⟩ : ∃ e : Component k E' → Component k E, ∀ d, e d = .ofHom (d.restrict.comp π) (onto d) := ⟨_, fun _ => rfl⟩
  have eq (d) : e (.ofHom (p d) (hp d)) = d.1 := Component.eq_of_restrict fun f h => by
    rwa [he, Component.restrict_ofHom_eq_zero, AlgHom.comp_apply, Component.restrict_ofHom_eq_zero, hpπ] at h
  have all := Component.exists_ofHom_eq p hp inj
  refine ⟨E', _, _, this, ⟨π, hπ, ⟨e, fun a b h => ?_⟩, fun d => ⟨?_, fun h => ⟨_, eq ⟨d, h⟩⟩⟩, fun d => ?_,
    fun P => ofPlace (P.component.restrict.comp π) (onto P.component) P.place, fun P => (he P.component).symm,
    fun P f => by rw [valuation_ofPlace, valuation_apply, AlgHom.comp_apply], fun P h => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := all a
    obtain ⟨b, rfl⟩ := all b
    obtain rfl : a = b := Subtype.ext ((eq a).symm.trans (h.trans (eq b)))
    rfl
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := all a
    exact (eq a).trans_ne a.2
  · change genus k (e d).F = _
    rw [he]
    exact genus_eq_of_equiv (Component.equivOfHom _ (onto d))
  · obtain ⟨d, hd⟩ : ∃ d, e d = P.component := ⟨_, eq ⟨_, h⟩⟩
    obtain ⟨v, hv⟩ := P.exists_ofPlace_eq (hd.symm.trans (he d))
    exact ⟨⟨d, v⟩, hv⟩

namespace Complement
variable {c : Component k E} {E' : Type} [CommRing E'] [Algebra k E'] [IsFunctionRing k E'] (D : Complement c E')
  {P : Point k E'} {f : E}

theorem injective : Function.Injective D.point := fun _ _ h =>
  ext_valuation (D.surjective.forall.2 fun f => by rw [← D.valuation_point, h, D.valuation_point])

theorem mem_stalk {m : ℤ} : D.restrict f ∈ P.stalk m ↔ f ∈ (D.point P).stalk m := by
  simp only [Point.mem_stalk, D.valuation_point]

theorem eval_restrict (h : f ∈ (D.point P).stalk 0) : P.eval (D.restrict f) = (D.point P).eval f :=
  eval_eq_of_sub_mem (by simpa using D.mem_stalk.2 (sub_eval_mem h))

theorem sum_eq {A : Type} [AddCommMonoid A] (a : Component k E → A) : a c + ∑ d, a (D.component d) = ∑ d, a d := by
  classical
  rw [← add_sum_erase _ a (mem_univ c), ← sum_map]
  congr 2
  ext d
  simp [D.exists_component]

def points (s : Finset (Point k E)) : Finset (Point k E') := s.preimage D.point D.injective.injOn

@[simp] theorem mem_points {s : Finset (Point k E)} : P ∈ D.points s ↔ D.point P ∈ s := mem_preimage

theorem card_part_points (s : Finset (Point k E)) (d : Component k E') :
    #(d.part (D.points s)) = #((D.component d).part s) := by
  classical
  rw [card_part, card_part]
  refine card_nbij D.point (fun P => by simp [D.component_point]) D.injective.injOn fun P h => ?_
  obtain ⟨P, rfl⟩ := D.exists_point P ((D.exists_component _).1 ⟨d, (mem_filter.1 h).2.symm⟩)
  exact ⟨P, by simpa [D.component_point] using h, rfl⟩

theorem card_points (s : Finset (Point k E)) : (#(c.part s) + #(D.points s) : ℤ) = #s := by
  simp only [← sum_card_part s, ← sum_card_part (D.points s), ← D.sum_eq, card_part_points]

end Complement

theorem exists_glued_off (X : Gluing k E) {c : Component k E} (hc : X.degree c ≤ 0) :
    ∃ S ⊆ X.branches, #X.branches + #(c.part S) + 2 * genus k c.F ≤ #S + 2 ∧
      ∀ P ∈ S, P.component ≠ c → (X.partner P).component = c →
        ∃ Q ∈ X.branches, Q ≠ P ∧ Q.component ≠ c ∧ (X.partner Q).component = c := by
  classical
  change _ + (#(c.part X.branches) : ℤ) ≤ 0 at hc
  have card := card_part c X.branches
  by_cases h : #(c.part X.branches) = 2
  · refine ⟨_, subset_rfl, by omega, fun P hP h₁ h₂ => ?_⟩
    obtain ⟨Q, hQ, ne⟩ := exists_mem_ne (s := {P ∈ X.branches | P.component = c}) (by omega) (X.partner P)
    obtain ⟨q₁, q₂⟩ := mem_filter.1 hQ
    refine ⟨_, partner_mem q₁, fun e => ne (by simp [← e]), fun e => (card.symm.trans h).not_gt ?_, by simpa⟩
    exact two_lt_card.2 ⟨_, hQ, _, mem_filter.2 ⟨partner_mem hP, h₂⟩, _, mem_filter.2 ⟨partner_mem q₁, e⟩, ne,
      ((X.mem_branches _).1 q₁).symm, fun e => h₁ (Function.Involutive.injective X.partner_partner e ▸ q₂)⟩
  · let B := {P ∈ X.branches | P.component = c}.image X.partner
    refine ⟨X.branches \ B, sdiff_subset, ?_, fun P hP _ h₂ => ?_⟩
    · have : #B ≤ _ := card_image_le
      have := card_le_card_sdiff_add_card (s := X.branches) (t := B)
      have : #(c.part (X.branches \ B)) ≤ #(c.part X.branches) := card_le_card fun v => by simp +contextual
      omega
    · obtain ⟨a, b⟩ := mem_sdiff.1 hP
      exact (b (mem_image.2 ⟨_, mem_filter.2 ⟨partner_mem a, h₂⟩, by simp⟩)).elim

variable {T : Trait k} {F : Type} [Field F] [Algebra T.K F] [IsFunctionField T.K F]

theorem Model.HasFibre.contract (hg : 2 ≤ genus T.K F) {M : Model T F E} {X : Gluing k E} (h : M.HasFibre X)
    {c : Component k E} (hc : X.degree c ≤ 0) {E' : Type} [CommRing E'] [Algebra k E'] [IsFunctionRing k E']
    (D : Complement c E') : Nonempty (Model T F E') := by
  have off (P) : (D.point P).component ≠ c := (D.exists_component _).1 ⟨_, (D.component_point P).symm⟩
  have : Nontrivial E' := by
    obtain ⟨d, -⟩ := nonempty_of_sum_ne_zero (s := univ) (f := fun d => X.degree (D.component d))
      (by have := (D.sum_eq _).trans h.sum_degree; omega)
    exact d.restrict.domain_nontrivial
  have const {f f₀} (r : M.Reduces f f₀) (a : ∀ P : Point k E, P.component = c → f₀ ∈ P.stalk 0)
      (b : ∀ P : Point k E', D.restrict f₀ ∈ P.stalk 0) : ∃ a, algebraMap k E a = f₀ :=
    M.connected r fun P => (em _).elim (a P) fun e => (D.exists_point P e).elim fun Q e => e ▸ D.mem_stalk.1 (b Q)
  refine ⟨{
    poles := D.points M.poles
    centre := M.centre ∘ D.point
    injOn := M.injOn.comp D.injective.injOn fun _ => D.mem_points.1
    large d := (M.large _).trans (D.card_part_points _ d).ge
    Reduces f f' := ∃ f₀, M.Reduces f f₀ ∧ (∀ P : Point k E, P.component = c → f₀ ∈ P.stalk 0) ∧ D.restrict f₀ = f'
    zero := ⟨0, M.zero, by simp⟩
    add := fun ⟨_, a, b, e⟩ ⟨_, a', b', e'⟩ => ⟨_, M.add a a', fun P hP => add_mem (b P hP) (b' P hP), by simp [e, e']⟩
    smul := fun t _ _ ⟨_, a, b, e⟩ => ⟨_, M.smul t a, fun P hP => Submodule.smul_mem _ _ (b P hP), by simp [e]⟩
    regular := fun ⟨_, a, _, e⟩ P hP => e ▸ D.mem_stalk.2 (M.regular a _ (by simpa using hP))
    exists_reduces f h₀ hf := ?_
    exists_expansions P hP := ?_
    connected := ?_
    exists_glued := ?_ }⟩
  · obtain ⟨t, f₀, h₀, r⟩ := M.exists_reduces f h₀ fun v hv => (hf v hv).elim fun P e => ⟨_, D.mem_points.1 e.1, e.2⟩
    have reg (P : Point k E) (e : P.component = c) : f₀ ∈ P.stalk 0 := by
      refine (em _).elim (fun hP => (M.valuation_le r hP).trans ?_) (M.regular r P)
      refine ((M.centre P).stalk 0).smul_mem t (Place.mem_stalk_zero.2 (by_contra fun hn => ?_))
      obtain ⟨Q, hQ, e'⟩ := hf _ hn
      exact off Q (by rwa [M.injOn (D.mem_points.1 hQ) hP e'])
    refine ⟨t, _, fun e => ?_, f₀, r, reg, rfl⟩
    obtain ⟨a, rfl⟩ := const r reg (by simp [e])
    exact h₀ (by rw [show a = 0 by simpa using e, map_zero])
  · obtain ⟨φ, ψ, hφ, hψ, H⟩ := M.exists_expansions _ (D.mem_points.1 hP)
    have val (f) := (hψ.valuation_eq f).trans (D.valuation_point P f)
    obtain ⟨ψ', e⟩ : ∃ ψ' : E' →+* LaurentSeries k, ∀ f, ψ' (D.restrict f) = ψ f :=
      ⟨_, (D.restrict : E →+* E').liftOfSurjective_comp_apply D.surjective
        ⟨ψ, fun f (hf : D.restrict f = 0) => by simpa [hf] using val f⟩⟩
    refine ⟨φ, ψ', hφ, ⟨fun a => ?_, D.surjective.forall.2 fun f => by rw [e, val]⟩, ?_⟩
    · rw [← D.restrict.commutes, e, hψ.map_algebraMap]
    · rintro f _ ⟨f₀, r, -, rfl⟩
      exact e f₀ ▸ H _ _ r
  · rintro f _ ⟨f₀, r, a, rfl⟩ b
    obtain ⟨t, rfl⟩ := const r a b
    exact ⟨t, by simp⟩
  · obtain ⟨S, sub, card, hS⟩ := exists_glued_off X hc
    refine ⟨D.points S, ?_, fun P hP => ?_⟩
    · have : 1 - genus k c.F + eulerChar k E' = eulerChar k E := by simp only [eulerChar, ← D.sum_eq, D.genus_eq]
      have := D.card_points S
      have := h.card
      omega
    rw [D.mem_points] at hP
    obtain ⟨Q, hQ, ne, e, H⟩ : ∃ Q ∈ X.branches, Q ≠ D.point P ∧ Q.component ≠ c ∧ ∀ f f₀, M.Reduces f f₀ →
        (∀ P : Point k E, P.component = c → f₀ ∈ P.stalk 0) → (D.point P).eval f₀ = Q.eval f₀ := by
      by_cases e : (X.partner (D.point P)).component = c
      · obtain ⟨Q, q₁, q₂, q₃, q₄⟩ := hS _ hP (off P) e
        refine ⟨Q, q₁, q₂, q₃, fun f f₀ r a => ?_⟩
        have (R : Point k E) (e : R.component = c) : algebraMap k _ (R.eval f₀) = c.restrict f₀ := by
          subst e; exact (restrict_eq_eval R fun v => a _ rfl).symm
        rw [← h.eval_partner r, ← h.eval_partner r Q]
        exact (algebraMap k c.F).injective ((this _ e).trans (this _ q₄).symm)
      · exact ⟨_, partner_mem (sub hP), (X.mem_branches _).1 (sub hP), e, fun _ _ r _ => (h.eval_partner r _).symm⟩
    obtain ⟨Q, rfl⟩ := D.exists_point Q e
    have nP := h.notMem _ (sub hP)
    have nQ := h.notMem _ hQ
    refine ⟨by simpa, Q, by simpa, ne_of_apply_ne _ ne, ?_⟩
    rintro f _ ⟨f₀, r, a, rfl⟩
    rw [D.eval_restrict (M.regular r _ nP), D.eval_restrict (M.regular r _ nQ), H f f₀ r a]

theorem Model.exists_stable (hg : 2 ≤ genus T.K F) (M : Model T F E) :
    ∃ (E' : Type) (_ : CommRing E') (_ : Algebra k E') (_ : IsFunctionRing k E') (M' : Model T F E') (X : Gluing k E'),
      M'.HasFibre X ∧ ∀ c, 0 < X.degree c := by
  induction hd : Fintype.card (Component k E) using Nat.strong_induction_on generalizing E with | _ d ih =>
  obtain ⟨X, h⟩ := M.exists_hasFibre
  by_cases! H : ∀ c, 0 < X.degree c
  · exact ⟨E, _, _, _, M, X, h, H⟩
  obtain ⟨c, hc⟩ := H
  obtain ⟨E', _, _, _, ⟨D⟩⟩ := exists_complement c
  refine ih _ ?_ (h.contract hg hc D).some rfl
  have := D.sum_eq fun _ => 1
  simp only [← Fintype.card_eq_sum_ones] at this
  omega

end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
