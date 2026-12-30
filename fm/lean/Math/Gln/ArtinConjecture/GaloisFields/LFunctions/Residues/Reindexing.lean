import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.FamilyDataExists
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def othersEquivUnmatched {m : ℕ} {mt : Fin m → Option (Fin m)} (bb a : Fr mt) : OtherUnmatchedIndex bb ≃ Fr (Function.update mt bb.1 (some a.1)) where
  toFun u := ⟨u.1.1, (mt'_none bb a _).2 ⟨u.1.2, fun e => u.2 (Subtype.ext e)⟩⟩
  invFun d := ⟨⟨d.1, ((mt'_none bb a _).1 d.2).1⟩, fun e => ((mt'_none bb a _).1 d.2).2 (congrArg Subtype.val e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Tm {m : ℕ} {mt : Fin m → Option (Fin m)} (bb a : Fr mt) :
    (OtherUnmatchedIndex bb → ℝ) ≃ᵐ (Fr (Function.update mt bb.1 (some a.1)) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (othersEquivUnmatched bb a)

theorem reindex_apply_othersEquivUnmatched {m : ℕ} {mt : Fin m → Option (Fin m)} (bb a : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) (u : OtherUnmatchedIndex bb) :
    Tm bb a t (othersEquivUnmatched bb a u) = t u :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (othersEquivUnmatched bb a) t u

theorem Tm_eq_tau {m : ℕ} {mt : Fin m → Option (Fin m)} (bb a : Fr mt) (t : OtherUnmatchedIndex bb → ℝ)
    (d : Fr (Function.update mt bb.1 (some a.1))) : Tm bb a t d = τ bb t d.1 := by
  obtain ⟨u, rfl⟩ := (othersEquivUnmatched bb a).surjective d
  rw [reindex_apply_othersEquivUnmatched]
  have h1 : mt u.1.1 = none ∧ u.1.1 ≠ bb.1 := ⟨u.1.2, fun e => u.2 (Subtype.ext e)⟩
  unfold τ
  split_ifs with hh
  · rfl
  · exact absurd h1 hh

theorem xs_insert_update_eq_P {m : ℕ} {mt : Fin m → Option (Fin m)} (S : Finset (Fin m)) (bb a : Fr mt) (t : OtherUnmatchedIndex bb → ℝ) :
    xs W i (insert bb.1 S) (Function.update mt bb.1 (some a.1)) (Tm bb a t) = fun d => P W i S bb t d.1 := by
  funext d
  have hd : d.1 ≠ bb.1 := ((mt'_none bb a _).1 d.2).2
  simp [xs, P, Tm_eq_tau, hd]

theorem rng_meas (κ : Kind B) : MeasurableSet (rng W c i κ) := by
  rcases κ with p | ⟨p, p', w⟩
  · exact measurableSet_Icc
  · show MeasurableSet ({t : ℝ | |t| ≤ 3 * W.H c i} ∩ {t : ℝ | |t - w.im| ≤ 3 * W.H c i})
    exact (measurableSet_le (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) measurable_const)

section
variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
  {bb a : Fr mt}
variable (h : Hy W c i M π S mt bb a)
include h

def a' : OtherUnmatchedIndex bb := ⟨a, fun e => val_ne_of_simplePole_indices h (congrArg Subtype.val e)⟩

theorem mem_box_iff (t : OtherUnmatchedIndex bb → ℝ) :
    Tm bb a t ∈ Box W c i π (Function.update mt bb.1 (some a.1)) ↔
      t ∈ Box' W c i π bb ∧ |t (a' h) - (zc W c i (π a.1) (π bb.1)).im| ≤ 3 * W.H c i := by
  have key : ∀ u : OtherUnmatchedIndex bb, (t u ∈ rng W c i (kindOf W c i π (Function.update mt bb.1 (some a.1)) (othersEquivUnmatched bb a u)) ↔
      t u ∈ rng W c i (kindOf W c i π mt u.1) ∧ (u = a' h → |t u - (zc W c i (π a.1) (π bb.1)).im| ≤ 3 * W.H c i)) := by
    intro u
    by_cases hu : u.1.1 = a.1
    · have hua : u = a' h := Subtype.ext (Subtype.ext hu)
      subst hua
      have e1 : kindOf W c i π (Function.update mt bb.1 (some a.1)) (othersEquivUnmatched bb a (a' h)) =
          .inr (π a.1, π bb.1, zc W c i (π a.1) (π bb.1)) :=
        kind_new_a h.E bb a h.ha h.hz _
      have e2 : kindOf W c i π mt (a' h).1 = .inl (π a.1) := kind_a a h.ha
      rw [e1, e2]
      simp only [rng, Set.mem_Icc, Set.mem_setOf_eq, forall_const, abs_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
    · have e1 : kindOf W c i π (Function.update mt bb.1 (some a.1)) (othersEquivUnmatched bb a u) = kindOf W c i π mt u.1 :=
        kind_new_other h.E bb a h.ha u.1.1 _ u.1.2 hu
      rw [e1]
      have : u ≠ a' h := fun e => hu (by rw [e]; rfl)
      simp [this]
  simp only [Box, Box', Set.mem_univ_pi]
  constructor
  · intro H
    have H' : ∀ u, t u ∈ rng W c i (kindOf W c i π (Function.update mt bb.1 (some a.1)) (othersEquivUnmatched bb a u)) := fun u => by
      have := H (othersEquivUnmatched bb a u); rwa [reindex_apply_othersEquivUnmatched] at this
    exact ⟨fun u => ((key u).1 (H' u)).1, ((key _).1 (H' (a' h))).2 rfl⟩
  · rintro ⟨H1, H2⟩ d
    obtain ⟨u, rfl⟩ := (othersEquivUnmatched bb a).surjective d
    rw [reindex_apply_othersEquivUnmatched]
    exact (key u).2 ⟨H1 u, fun e => e ▸ H2⟩

theorem mem_crossing_iff_abs_sub_im_le (t : OtherUnmatchedIndex bb → ℝ) :
    a ∈ CrossedPoleIndices W c i π bb t ↔ |t (a' h) - (zc W c i (π a.1) (π bb.1)).im| ≤ 3 * W.H c i := by
  have hab : a ≠ bb := fun e => val_ne_of_simplePole_indices h (congrArg Subtype.val e)
  unfold CrossedPoleIndices
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ArtinGalois.ContourResidueClaims.ext, dif_neg hab]
  exact ⟨fun H => H.2.2, fun H => ⟨h.ha, h.hz, H⟩⟩

end
end ArtinGaloisProofs.ContourResidueLimit
