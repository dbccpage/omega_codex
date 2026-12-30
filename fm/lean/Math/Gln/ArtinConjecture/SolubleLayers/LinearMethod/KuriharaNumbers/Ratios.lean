import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Main
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers
open Function
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup]
  {Λ R R' ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  {θ : Sys B L Λ} {T : KuriharaLevel L} {Q : ι → Marked p} {x : BoundaryTwist B L Λ R}


namespace Ratio
set_option linter.unusedSectionVars false

theorem eq_iff (u : IsUnit (θ.val x)) {J a} : θ.poly x Q J = a ↔ θ.kurihara₂ x Q J = θ.val x * a := Ring.inverse_mul_eq_iff_eq_mul _ _ _ u

theorem map_eq (h : θ.Through x Q) (j : R →+* R') (u : IsUnit (j (θ.val x))) {J a} (e : θ.kurihara₂ x Q J = θ.val x * a) : θ.poly (x.map j) Q J = j a :=
  (eq_iff (x := x.map j) u).2 (by rw [h.kuriharaNumber_map, comp_apply, e, map_mul]; rfl)

theorem map (h : θ.Through x Q) (u : IsUnit (θ.val x)) (j : R →+* R') (J) : θ.poly (x.map j) Q J = j (θ.poly x Q J) :=
  map_eq h j (u.map j) ((eq_iff u).1 rfl)

theorem raise (h : θ.Through x Q) (le : x.T ≤ T) (n : ∀ i, (Q i).w ∉ T.S) (u : IsUnit (θ.val (x.raise le))) (J) : θ.poly (x.raise le) Q J = θ.poly x Q J := by
  rw [eq_iff u, h.kuriharaNumber_raise le n]
  rw [h.norm.val_raise] at u ⊢
  rw [mul_assoc, (eq_iff (isUnit_of_mul_isUnit_right u)).1 rfl]

variable [Nontrivial R] {F : BoundaryTwist B L Λ (PowerSeries R)}

variable (θ F Q) in
def Tends (A : Finset ι → R) : Prop := θ.Through F Q ∧ θ.val F ≠ 0 ∧ ∀ J, ∃ s, θ.kurihara₂ F Q J = θ.val F * s ∧ s.constantCoeff = A J

variable {Z : κ → Marked p} {a b : κ → R} (k : x.IsArc F Z a b) (n : ∀ i, (Q i).w ∉ F.T.S) (e : ∀ i, F.ch (Q i).φ = .C (x.ch (Q i).φ)) (u : IsUnit (θ.val x))
include k n e u

theorem stays (h : θ.Through x Q) (v : IsUnit (θ.eul x (F.T.S \ x.T.S))) : Tends θ Q F (θ.poly x Q) := by
  have hF := h.of_arc k.arc n e
  have c (J) : (θ.kurihara₂ F Q J).constantCoeff = θ.eul x (F.T.S \ x.T.S) * θ.kurihara₂ x Q J := by
    rw [← h.kuriharaNumber_raise k.le n, ← show F.map PowerSeries.constantCoeff = x.raise k.le from congrArg (BoundaryTwist.mk F.T) (RingHom.ext k.const), hF.kuriharaNumber_map]; rfl
  have c0 := c ∅
  rw [hF.kuriharaNumber_empty, h.kuriharaNumber_empty] at c0
  have w := PowerSeries.isUnit_iff_constantCoeff.2 (c0.symm ▸ v.mul u)
  refine ⟨hF, w.ne_zero, fun J => (w.dvd (a := θ.kurihara₂ F Q J)).imp fun s hs => ⟨hs, ((eq_iff u).2 (v.mul_left_cancel ?_)).symm⟩⟩
  rw [← c, hs, map_mul, c0, mul_assoc]

theorem moves (h : θ.Through x (Sum.elim Q Z)) (v : IsUnit (θ.eul x (F.T.S \ (BoundaryExpansions.add x.T Z).S))) {A : Finset ι → R}
    (hA : ∀ J, Expansion.form (fun J' => θ.poly x (Sum.elim Q Z) (J.disjSum J')) a b = A J) (d : IsUnit (A ∅)) :
    Tends θ Q F fun J => Ring.inverse (A ∅) * A J := by
  obtain ⟨hF, H⟩ := h.unfold k n e
  choose g g1 g2 using H
  simp only [(eq_iff u).1 rfl, ← Expansion.mul_form, hA, BoundaryExpansions.add_S, ← mul_assoc] at g2
  have c := (v.mul (BoundaryExpansions.cof_unit (Q := Z) (h.comp .inr) .univ)).mul u
  have w := PowerSeries.isUnit_iff_constantCoeff.2 ((g2 ∅).symm ▸ c.mul d)
  simp only [Tends, ← hF.kuriharaNumber_empty, g1]
  refine ⟨hF, fun z => w.ne_zero (PowerSeries.X_pow_mul_cancel (z.trans (mul_zero _).symm)), fun J => (w.dvd (a := g J)).imp fun s hs =>
    ⟨by rw [hs, mul_assoc], ((Ring.inverse_mul_eq_iff_eq_mul _ _ _ d).2 (c.mul_left_cancel ?_)).symm⟩⟩
  rw [← g2, hs, map_mul, g2]; ring

end ArtinSoluble.L.KuriharaNumbers.Ratio
