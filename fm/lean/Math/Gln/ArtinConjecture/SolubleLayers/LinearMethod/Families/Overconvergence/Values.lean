import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.ClassicalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Descent
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra
variable {p : ℕ} [Fact p.Prime] {G H A A₁ I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁]
  {E : Edge p G} {E' : Edge p H} {φ : G →ₜ* H} {x : A →+* Ultra ℂ_[p]} {Θ F : E.𝔸 A}
  {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [NormedAlgebra C (Ultra ℂ_[p])]

@[simp] theorem Pt.up_x (y : Pt p A) {C : Coef p} (h : y.C ≤ C) : (y.up h).x = y.x := RingHom.ext fun _ => Coef.coe_inclusionUltralimitRing h _
theorem Pt.overAt_iff (y : Pt p A) : OverAt E y.x Θ ↔ (E.spec y.f Θ).IsOver := 
  ⟨fun ⟨y', e, h⟩ => (AtAux.descent E (le_sup_right (a := y'.C) (b := y.C))).2 _ (by rw [← AtAux.same E e]; exact Edge.isOver_map _ _ h), fun h => ⟨y, rfl, h⟩⟩
theorem Pt.eqAt_iff (y : Pt p A) : EqAt E y.x Θ F ↔ E.spec y.f Θ = E.spec y.f F := 
  ⟨fun ⟨y', e, h⟩ => (AtAux.descent E (le_sup_right (a := y'.C) (b := y.C))).1 (by rw [← AtAux.same E e, ← AtAux.same E e, h]), fun h => ⟨y, rfl, h⟩⟩
theorem Pt.valAt_eq (y : Pt p A) (h : OverAt E y.x Θ) : valAt E y.x Θ =ᶠ[E.near C] E.val y.C.WW.subtype (E.spec y.f Θ) := by
  obtain ⟨y', ⟨e, k⟩, v⟩ : ∃ y' : Pt p A, (y'.x = y.x ∧ (E.spec y'.f Θ).IsOver) ∧ valAt (C := C) E y.x Θ = E.val y'.C.WW.subtype (E.spec y'.f Θ) :=
    ⟨h.choose, h.choose_spec, funext fun _ => dif_pos h⟩
  have a := AtAux.val_spec E C (y'.C ⊔ y.C).isPoint_ultralimitRing (Coef.inclusionUltralimitRing le_sup_left) k
  have b := AtAux.val_spec E C (y'.C ⊔ y.C).isPoint_ultralimitRing (Coef.inclusionUltralimitRing le_sup_right) (y.overAt_iff.1 h)
  rw [AtAux.sub_incl] at a b
  rw [AtAux.same E e] at a
  rw [v]; exact a.symm.trans b
theorem Pt.overAt_of_isOver (y : Pt p A) (h : Θ.IsOver) : OverAt E y.x Θ := ⟨y, rfl, Edge.isOver_map _ _ h⟩
theorem Pt.valAt_of_isOver (y : Pt p A) (h : Θ.IsOver) : valAt E y.x Θ =ᶠ[E.near C] E.val y.x Θ := 
  (y.valAt_eq (y.overAt_of_isOver h)).trans (AtAux.val_spec E C y.C.isPoint_ultralimitRing y.f h)

theorem spec_eul (j : A₁ →+* A) [IsLocalHom j] (P : Polynomial A₁) (g : G) : E.spec j (eul E P g) = eul E (P.map j) g := by
  rw [eul, eul, Edge.spec, Edge.map_algebraMap]; congr 1
  induction P using Polynomial.induction_on' <;> simp_all
theorem Pt.valAt_eul (y : Pt p A) (P : Polynomial A) (g : G) :
    ∀ᶠ χ in E.near C, valAt E y.x (eul E P g) χ = P.eval₂ y.x (algebraMap C _ (χ g)) := by
  have h : IsPoint y.x := y.C.isPoint_ultralimitRing.comp y.f
  filter_upwards [y.valAt_of_isOver (C := C) (Θ := eul E P g) (Bdry.isOver_algebraMap _), Edge.val_algebraMap (E := E) (C := C) h] with χ a b
  rw [a, eul, b]; clear a b
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Polynomial.eval₂_C, ev_algebraMap]
  | add _ _ a b => rw [map_add, h.ev_add, a, b, Polynomial.eval₂_add]
  | monomial n c a => rw [pow_succ, ← mul_assoc, map_mul, h.ev_mul, a, Polynomial.aeval_X, ev_of, Polynomial.eval₂_mul_X]

theorem OverAt.mul (h : OverAt E x Θ) (k : OverAt E x F) : OverAt E x (Θ * F) := by
  obtain ⟨y, rfl, h⟩ := h
  rw [y.overAt_iff, RingHom.map_mul]; exact h.mul (y.overAt_iff.1 k)
theorem OverAt.of_unit_mul (h : OverAt E x Θ) (u : IsUnit Θ) (k : OverAt E x (Θ * F)) : OverAt E x F := by
  obtain ⟨v, e, o⟩ := AtAux.exists_inv E h u
  rw [← one_mul F, ← e, mul_comm Θ, mul_assoc]; exact o.mul k
theorem OverAt.valAt_mul (h : OverAt E x Θ) (k : OverAt E x F) :
    ∀ᶠ χ in E.near C, valAt E x (Θ * F) χ = valAt E x Θ χ * valAt E x F χ := by
  obtain ⟨y, rfl, o⟩ := id h
  filter_upwards [y.valAt_eq (C := C) h, y.valAt_eq (C := C) k, y.valAt_eq (C := C) (h.mul k), Edge.val_mul (E := E) (C := C) y.C.isPoint_ultralimitRing o (y.overAt_iff.1 k)] with χ a b c d
  rw [a, b, c, RingHom.map_mul, d]
theorem OverAt.valAt_ne_zero (h : OverAt E x Θ) (u : IsUnit Θ) : ∀ᶠ χ in E.near C, valAt E x Θ χ ≠ 0 := by
  obtain ⟨v, e, o⟩ := AtAux.exists_inv E h u
  obtain ⟨y, rfl, -⟩ := id h
  filter_upwards [h.valAt_mul (C := C) o, y.valAt_eul (E := E) (C := C) 1 1] with χ a b
  exact left_ne_zero_of_mul_eq_one (a.symm.trans (by simpa [e, eul] using b))

section
variable (j : A₁ →+* A) [IsLocalHom j] {Θ₁ : E.𝔸 A₁}
theorem Pt.overAt_spec (y : Pt p A) : OverAt E y.x (E.spec j Θ₁) ↔ OverAt E (y.x.comp j) Θ₁ := by
  rw [y.overAt_iff, AtAux.spec_spec]; exact (Pt.overAt_iff ⟨y.C, y.f.comp j⟩).symm
theorem Pt.overAt_map (y : Pt p A) (k : E.IsHom E' φ) (h : OverAt E (y.x.comp j) Θ₁) : OverAt E' y.x (Edge.map k j Θ₁) := by
  rw [y.overAt_iff, AtAux.spec_map E k]; exact Edge.isOver_map _ _ ((Pt.overAt_iff ⟨y.C, y.f.comp j⟩).1 h)
theorem Pt.valAt_map (y : Pt p A) (k : E.IsHom E' φ) (h : OverAt E (y.x.comp j) Θ₁) :
    ∀ᶠ χ in E'.near C, valAt E' y.x (Edge.map k j Θ₁) χ = valAt E (y.x.comp j) Θ₁ (χ.comp φ) := by
  filter_upwards [y.valAt_eq (C := C) (y.overAt_map j k h), (k.tendsto (C := C)).eventually (Pt.valAt_eq ⟨y.C, y.f.comp j⟩ h),
    Edge.val_map (E := E) (C := C) y.C.isPoint_ultralimitRing k (.id _) ((Pt.overAt_iff ⟨y.C, y.f.comp j⟩).1 h)] with χ a b c
  rw [a, AtAux.spec_map E k]; exact c.trans b.symm
end

theorem OverAt.eqAt (h : OverAt E x Θ) (k : OverAt E x F) (z : Roots p ℂ_[p]) (δ : Chars G ℂ_[p])
    (e : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, valAt E x Θ (E.θ z n * (δ * ξ)) = valAt E x F (E.θ z n * (δ * ξ))) :
    EqAt E x Θ F := by
  obtain ⟨y, rfl, o⟩ := id h
  have o' := y.overAt_iff.1 k
  refine ⟨y, rfl, sub_eq_zero.1 (Edge.eq_zero (E := E) (z := z) y.C.isPoint_ultralimitRing Subtype.val_injective (o.sub o') δ fun ξ f => (e ξ f).mp ?_)⟩
  refine ((E.tendsto_θ_mul z (δ * ξ)).eventually (((y.valAt_eq h).and (y.valAt_eq k)).and (Edge.val_sub (E := E) (C := ℂ_[p]) y.C.isPoint_ultralimitRing o o'))).mono fun n a e => ?_
  rw [a.2, ← a.1.1, ← a.1.2, e, sub_self]

theorem far_of_near {P : Chars G ℂ_[p] → Prop} (h : ∀ᶠ χ in E.near ℂ_[p], P χ) :
    E.Far fun n δ => ∀ z : Roots p ℂ_[p], P (E.θ z n * δ) := fun r hr => by
  obtain _ | _ := isEmpty_or_nonempty (Roots p ℂ_[p])
  · simp
  let Q (n) (z : Roots p ℂ_[p]) := ¬ ∀ δ ∈ Chars.ball ℂ_[p] E.D r, P (E.θ z n * δ)
  exact ((AtAux.tendsto_θ E ℂ_[p] fun n => Classical.epsilon (Q n)).eventually (E.eventually_mul_ball h hr)).mono fun n k _ δ m z =>
    by_contra fun c => Classical.epsilon_spec (p := Q n) ⟨z, fun h => c (h δ m)⟩ k

variable [IsAdicComplete (maximalIdeal A) A] (η : G →* Aˣ) (hη : ∀ g, (η g : A) - 1 ∈ maximalIdeal A)

theorem OverAt.twist (h : OverAt E x Θ) : OverAt E x (E.twist η hη Θ) := by
  obtain ⟨y, rfl, o⟩ := h
  obtain ⟨k, e⟩ := AtAux.spec_twist E y.f η hη Θ
  rw [y.overAt_iff, e]; exact Edge.isOver_twist (E := E) _ k o
theorem OverAt.valAt_twist (h : OverAt E x Θ) (χ₀ : Chars G C) (e : ∀ g, x (η g) = algebraMap C _ (χ₀ g)) :
    ∀ᶠ χ in E.near C, valAt E x (E.twist η hη Θ) χ = valAt E x Θ (χ₀ * χ) := by
  obtain ⟨y, rfl, o⟩ := id h
  obtain ⟨k, s⟩ := AtAux.spec_twist E y.f η hη Θ
  filter_upwards [y.valAt_eq (C := C) (h.twist η hη), (E.tendsto_mul χ₀).eventually (y.valAt_eq h), Edge.val_twist (E := E) (C := C) y.C.isPoint_ultralimitRing _ k χ₀ e o] with χ a b c
  rw [a, b, s, c]

theorem eq_of_dense (h : Dense fun x => EqAt E x Θ F) : Θ = F := 
  sub_eq_zero.1 (Edge.eq_zero_of_spec (E := E) (fun y : {y : Pt p A // E.spec y.f Θ = E.spec y.f F} => y.1.f)
    (fun a z => h a (by rintro _ ⟨y, rfl, e⟩; exact congrArg Subtype.val (z ⟨y, e⟩))) fun y => by rw [RingHom.map_sub, y.2, sub_self])

end ArtinSoluble.L.Fam
