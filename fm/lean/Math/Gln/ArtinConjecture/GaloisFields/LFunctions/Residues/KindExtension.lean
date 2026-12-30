import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.NullSets
import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.FamilyData
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def Kx (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) (j : Fin m) :
    Kind B := if h : mt j = none then kindOf W c i π mt ⟨j, h⟩ else .inl (π j)

theorem Kx_eq_kindOf {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) (a : Fr mt) :
    Kx W c i π mt a.1 = kindOf W c i π mt a := by
  simp [Kx, a.2]

theorem prod_sub {m : ℕ} (p : Fin m → Prop) [DecidablePred p] [Fintype {a // p a}] (f : Fin m → ℂ) :
    (∏ a : {a // p a}, f a.1) = ∏ j ∈ Finset.univ.filter p, f j :=
  (Finset.prod_subtype (Finset.univ.filter p) (by simp) f).symm

theorem Ig_eq_prod_weight_mul (Φ : List (KindPoint B) → ℂ) {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m))
    (x : Fr mt → ℂ) (X : Fin m → ℂ) (hx : ∀ a, x a = X a.1) :
    MatchingStateIntegrand W c i Φ π mt x = PP (Finset.univ.filter (mt · = none)) (fun j k => pfG W 0 (Kx W c i π mt j, X j) (Kx W c i π mt k, X k)) *
      (∏ j ∈ Finset.univ.filter (mt · = none), wt W c i (Kx W c i π mt j, X j)) *
      Φ (((Finset.univ : Finset (Fr mt)).sort).map fun a => (Kx W c i π mt a.1, X a.1)) := by
  unfold MatchingStateIntegrand PP
  simp only [hx, ← Kx_eq_kindOf]
  congr 2
  · rw [← prod_sub]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← prod_sub]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [Subtype.coe_lt_coe]
  · exact (prod_sub _ fun j => wt W c i (Kx W c i π mt j, X j))

section kinds
variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}

theorem kind_a (a : Fr mt) (ha : ∀ b', mt b' ≠ some a.1) : kindOf W c i π mt a = .inl (π a.1) := by
  unfold kindOf
  rw [dif_neg]
  rintro ⟨x, hx, -⟩
  exact ha _ hx

theorem kindOf_eq_inl_of_mem₂ (hCh : Choice W c i M) (hPM : IsReachedMatchingState W c i M π S mt) (bb : Fr mt) (hbb : π bb.1 ∈ M) :
    kindOf W c i π mt bb = .inl (π bb.1) := by
  unfold kindOf
  rw [dif_neg]
  rintro ⟨x, hx, hc⟩
  have h1 := (hPM.1.1 _ _ hx).1
  exact ((hCh.1 _ _ _ hc).1 hbb) h1

theorem kind_mem (hPM : IsReachedMatchingState W c i M π S mt) (j : Fr mt) :
    kindOf W c i π mt j = .inl (π j.1) ∨
      ∃ p' zz, kindOf W c i π mt j = .inr (π j.1, p', zz) ∧ Couple W c i (π j.1) p' zz ∧ p' ∈ M := by
  unfold kindOf
  split_ifs with h
  · exact Or.inr ⟨_, _, rfl, h.choose_spec.2, (hPM.1.1 _ _ h.choose_spec.1).1⟩
  · exact Or.inl rfl

theorem Kx_eq_inl_or_couple (hPM : IsReachedMatchingState W c i M π S mt) (j : Fin m) (hj : mt j = none) :
    Kx W c i π mt j = .inl (π j) ∨
      ∃ p' zz, Kx W c i π mt j = .inr (π j, p', zz) ∧ Couple W c i (π j) p' zz ∧ p' ∈ M := by
  have := kind_mem hPM ⟨j, hj⟩
  simpa [Kx, hj] using this

theorem couple_zc {π₁ π₂ : B.Form} (h : ∃ z, Couple W c i π₁ π₂ z) : Couple W c i π₁ π₂ (zc W c i π₁ π₂) := by
  unfold zc; rw [dif_pos h]; exact h.choose_spec

theorem mt'_none (bb a : Fr mt) (j : Fin m) :
    Function.update mt bb.1 (some a.1) j = none ↔ mt j = none ∧ j ≠ bb.1 := by
  by_cases h : j = bb.1
  · subst h; simp
  · simp [Function.update_of_ne h, h]

theorem kind_new_other (E : Env W c i) (bb a : Fr mt) (ha : ∀ b', mt b' ≠ some a.1) (j : Fin m)
    (h' : Function.update mt bb.1 (some a.1) j = none) (h : mt j = none) (hja : j ≠ a.1) :
    kindOf W c i π (Function.update mt bb.1 (some a.1)) ⟨j, h'⟩ = kindOf W c i π mt ⟨j, h⟩ := by
  have key : ∀ x : Fin m, Function.update mt bb.1 (some a.1) x = some j ↔ mt x = some j := by
    intro x
    by_cases hx : x = bb.1
    · subst hx
      simp only [Function.update_self, Option.some.injEq]
      constructor
      · intro e; exact absurd e.symm hja
      · intro e; rw [bb.2] at e; exact absurd e (by simp)
    · rw [Function.update_of_ne hx]
  unfold kindOf
  split_ifs with h1 h2 h2
  · have c1 := h1.choose_spec.2
    have c2 := h2.choose_spec.2
    obtain ⟨e1, e2, -⟩ := E.ch _ _ _ _ _ c1 c2
    simp only at e1 e2 ⊢
    rw [e1, e2]
  · exact absurd ⟨h1.choose, (key _).1 h1.choose_spec.1, h1.choose_spec.2⟩ h2
  · exact absurd ⟨h2.choose, (key _).2 h2.choose_spec.1, h2.choose_spec.2⟩ h1
  · rfl

theorem kind_new_a (E : Env W c i) (bb a : Fr mt) (ha : ∀ b', mt b' ≠ some a.1)
    (hz : ∃ z, Couple W c i (π a.1) (π bb.1) z) (h' : Function.update mt bb.1 (some a.1) a.1 = none) :
    kindOf W c i π (Function.update mt bb.1 (some a.1)) ⟨a.1, h'⟩ =
      .inr (π a.1, π bb.1, zc W c i (π a.1) (π bb.1)) := by
  have hzc := couple_zc hz
  have hab : a.1 ≠ bb.1 := fun e => hzc.1 (by rw [e])
  unfold kindOf
  split_ifs with h1
  · obtain ⟨⟨x, w⟩, hx, hc⟩ := id h1
    have key : ∀ y : Fin m × ℂ, Function.update mt bb.1 (some a.1) y.1 = some a.1 → y.1 = bb.1 := by
      intro y hy
      by_contra hne
      rw [Function.update_of_ne hne] at hy
      exact ha _ hy
    have e1 := key _ h1.choose_spec.1
    have c1 := h1.choose_spec.2
    rw [e1] at c1 ⊢
    obtain ⟨-, e2, -⟩ := E.ch _ _ _ _ _ c1 hzc
    rw [e2]
  · exact absurd ⟨(bb.1, zc W c i (π a.1) (π bb.1)), by simp, hzc⟩ h1

end kinds
end ArtinGaloisProofs.ContourResidueLimit
