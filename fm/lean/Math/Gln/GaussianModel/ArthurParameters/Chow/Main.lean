import Gln.GaussianModel.ArthurParameters.Chow.ConeMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open Divisor
variable {k : Type} [Field k] [IsAlgClosed k] {X X' Y : Variety k} [X.Projective] [X'.Projective] [Y.Projective] {S : Set Y.Point} {T : Set X.Point}
  {f : Y.Point → X.Point} {f' : Y.Point → X'.Point} {z : Cycle Y} {e : X.G →+ Y.G} {Φ : Y.Coords k → X.Coords k}

theorem chern_smod (u : IsUpperSet S) (g : Y.G) (o : z ∈ on S) : chern g z ≡ (zero g).meet z [SMOD rat S] :=
  (gysin_id (D := zero g) u (subset_univ S) o).mono (rat_mono inter_subset_left)

theorem degree_chern (g : Y.G) (z P) : degree (chern g z) P = degree z (c₁ g * P) := by rw [degree_rat (chern_smod isUpperSet_univ g (on_univ z)), degree_meet]

def Pulls (S : Set Y.Point) (f : Y.Point → X.Point) (g : X.G) (L : Sym Y.G) : Prop := ∀ z ∈ on S, ∀ P, degree (gysin (.zero g) f z) P = degree z (L * P)

theorem IsLift.pulls (l : IsLift S f e Φ) (g) : Pulls S f g (c₁ (e g)) := fun z o P => by
  rw [← degree_chern, ← degree_rat ((isMap_id l.upper).gysin_zero l.1 (mapsTo_id S) l.isRootLift (fun _ _ _ => rfl) g o), one_nsmul]

namespace IsMap

theorem degree_gysin_add (m : IsMap S f) (o : z ∈ on S) (g g' : X.G) :
    degree (gysin (.zero (g + g')) f z) = degree (gysin (.zero g) f z) + degree (gysin (.zero g') f z) := by
  simp only [gysin, LinearMap.comp_apply, ← map_add]
  exact degree_rat (direct_rat _ m.isRoofPresentation_graph.maps (on_smod _ (((zero g).comap (Y.snd X)).meet + ((zero g').comap (Y.snd X)).meet) (m.lift_on o) fun _ a =>
    ((chernAt a).comp (Y.snd X).deg).map_add g g'))

theorem pulls_iff (m : IsMap S f) (n : IsMap S f') (t : MapsTo f S T) {h : X.Point → X'.Point} {e Φ} (l : IsLift T h e Φ)
    (eq : ∀ y ∈ S, IsMax y → f' y = h (f y)) {g L} : Pulls S f' g L ↔ Pulls S f (e g) L :=
  forall₂_congr fun z o => by rw [← degree_rat (m.gysin_zero n t l.isRootLift eq g o), one_nsmul]

theorem degree_push (m : IsMap S f) (φ : Sym X.G →ₐ[ℂ] Sym Y.G) (p : ∀ g, Pulls S f g (φ (c₁ g))) (o : z ∈ on S) (P) :
    degree (push f z) P = degree z (φ P) := by
  induction P using Sym.induction generalizing z with
  | one =>
    rw [map_one φ]
    exact SModEq.bot.1 <| m.smod m (degree.flip 1 ∘ₗ push f) (degree.flip 1) o fun _ _ _ _ _ _ _ _ _ r _ _ o => by simp [r.push o, degree_direct]
  | mul g P ih =>
    rw [map_mul φ, ← p g z o, ← ih (on_mono (m.gysin_on (D := zero g) (mapsTo_univ _ _) o) inter_subset_left), ← degree_chern,
      degree_rat ((isMap_id isUpperSet_univ).push_gysin (D := zero g) (mapsTo_univ _ _) m (mapsTo_univ _ _) m (fun _ _ _ => rfl) o)]
  | add _ _ a b => simp [a o, b o]
  | smul _ _ a => simp [a o]

end IsMap

theorem IsLift.degree_push (l : IsLift S f e Φ) (o : z ∈ on S) (P) : degree (push f z) P = degree z (Sym.map e P) :=
  l.1.degree_push _ (by simpa using l.pulls) o P

variable {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] (C : X.Covering Γ) (ρ : Representation ℂ Γ M) {p : ℕ} [CharP k p] [Fact p.Prime]

def test (c : X.Point → M) : Cycle X →ₗ[ℂ] C.Test ρ := Finsupp.linearCombination ℂ fun x => C.cyc ρ x (c x)

variable {C ρ} [C.Smooth] [X.Integral] {c : X.Point → M} {a b : Cycle X}

theorem test_div {x} (m : x ∈ C.dom ρ c) {s : X.Form} (n : s.val ∉ x.ideal) : test C ρ c (div x s) = Test.chern s.deg (C.cyc ρ x (c x)) := by
  classical
  have this (y) : ∑ᶠ _ : x ⋖ y, x.order y s.val • C.cyc ρ y (C.spread ρ x (c x) y) = div x s y • C.cyc ρ y (c y) := by
    rw [finsum_eq_if, div_apply n]
    split_ifs with h
    exacts [by rw [Covering.spread_eq m h.le, Nat.cast_smul_eq_nsmul], by simp]
  rw [Covering.chern_cyc m.1 s n, finsum_congr this]
  exact (finsum_eq_sum_of_support_subset _ fun _ h => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul h)).symm

theorem test_rat (r : a ≡ b [SMOD rat (C.dom ρ c)]) : test C ρ c a = test C ρ c b :=
  SModEq.bot.1 (map_rat _ r fun _ m _ _ p q e => by rw [test_div m p, test_div m q, e])

theorem test_chern (o : a ∈ on (C.dom ρ c)) (g) : test C ρ c (chern g a) = Test.chern g (test C ρ c a) :=
  (test_rat (chern_smod Covering.isUpperSet_dom g o)).trans <| on_eq (test C ρ c ∘ₗ (zero g).meet) (Test.chern g ∘ₗ test C ρ c) o fun x m => by
    obtain ⟨r, p, h, e⟩ := exists_meet (D := zero g) (x := x) trivial
    rw [LinearMap.comp_apply, e, map_sub, test_div m h.num, test_div m h.den, h.deg, Test.chern_add]
    simp [test]

end ArthurParameters.Chow
