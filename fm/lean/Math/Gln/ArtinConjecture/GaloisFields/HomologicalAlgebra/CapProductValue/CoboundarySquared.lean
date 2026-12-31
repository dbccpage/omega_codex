import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EilenbergZilber.LeibnizRule
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CapCoboundaryValue
open ArtinSoluble.Z.K (cob)
open ArtinSoluble.L.Op (ez)
open ArtinGaloisProofs.EilenbergZilberSlant (sh sh_cons sh_nil_left sh_nil_right)

section gen
variable {I I' A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem eilenbergZilber_nil_left_eq_zero (t : List I') (c : List (I × I') → A) : ez c ([] : List I) t = 0 := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, sh_nil_left]

theorem eilenbergZilber_nil_right_eq_zero (s : List I) (c : List (I × I') → A) : ez c s ([] : List I') = 0 := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, sh_nil_right]

theorem sh_hom (g : A →+ B) (s : List I) : ∀ (t : List I') (c : List (I × I') → A),
    sh s t (fun r => g (c r)) = g (sh s t c) := by
  induction s with
  | nil => intro t c; simp [sh_nil_left]
  | cons x xs ihx =>
    intro t
    induction t with
    | nil => intro c; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c
      rw [sh_cons, sh_cons, ihx (y :: ys) (fun l => c ((x, y) :: l)), ihy (fun l => c ((x, y) :: l))]
      split_ifs <;> simp [map_add, map_zsmul]

theorem eilenbergZilber_comp_addMonoidHom (g : A →+ B) (s : List I) (t : List I') (c : List (I × I') → A) :
    ez (fun r => g (c r)) s t = g (ez c s t) := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, sh_hom]

theorem eilenbergZilber_add (s : List I) (t : List I') (c d : List (I × I') → A) :
    ez (fun r => c r + d r) s t = ez c s t + ez d s t := by
  have h := ArtinGaloisProofs.EilenbergZilberSlant.sh_sub s t c (fun r => - d r)
  have h2 := sh_hom (negAddMonoidHom : A →+ A) s t d
  simp only [sub_neg_eq_add, negAddMonoidHom_apply] at h h2
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, h, h2, sub_neg_eq_add]

theorem eilenbergZilber_congr (s : List I) (t : List I') (c d : List (I × I') → A)
    (h : ∀ l, l.length + 1 = s.length + t.length → c l = d l) : ez c s t = ez d s t := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, ArtinGaloisProofs.EilenbergZilberSlant.sh_congr s t c d h]

theorem sh_map {J J' : Type} (f : I → J) (g : I' → J') (s : List I) : ∀ (t : List I') (c : List (J × J') → A),
    sh (s.map f) (t.map g) c = sh s t (fun r => c (r.map (Prod.map f g))) := by
  induction s with
  | nil => intro t c; simp [sh_nil_left]
  | cons x xs ihx =>
    intro t
    induction t with
    | nil => intro c; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c
      rw [List.map_cons, List.map_cons, sh_cons, sh_cons, ← List.map_cons, ihx (y :: ys), ← List.map_cons,
        ihy]
      simp [List.length_map]

theorem eilenbergZilber_map_map₂ {J J' : Type} (f : I → J) (g : I' → J') (s : List I) (t : List I') (c : List (J × J') → A) :
    ez c (s.map f) (t.map g) = ez (fun r => c (r.map (Prod.map f g))) s t := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, sh_map]

theorem sh_zero (s : List I) : ∀ (t : List I') (c : List (I × I') → A),
    (∀ r : List (I × I'), (∀ p ∈ r, p.2 ∈ t) → c r = 0) → sh s t c = 0 := by
  induction s with
  | nil => intro t c _; simp [sh_nil_left]
  | cons x xs ihx =>
    intro t
    induction t with
    | nil => intro c _; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c hc
      rw [sh_cons, ihx (y :: ys), ihy]
      · split_ifs
        · rw [hc]; · simp
          intro p hp; simp at hp; simp [hp]
        · simp
      · intro r hr
        apply hc
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp
        · exact List.mem_cons_of_mem _ (hr p hp)
      · intro r hr
        apply hc
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp
        · exact hr p hp

theorem eilenbergZilber_eq_zero (s : List I) (t : List I') (c : List (I × I') → A)
    (h : ∀ r : List (I × I'), (∀ p ∈ r, p.2 ∈ t) → c r = 0) : ez c s t = 0 := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, sh_zero s t c h]

theorem cob_sub' (s : List I) (f g : List I → A) :
    cob (fun t => f t - g t) s = cob f s - cob g s := by
  rw [ArtinGaloisProofs.EilenbergZilberLists.cob_erase, ArtinGaloisProofs.EilenbergZilberLists.cob_erase, ArtinGaloisProofs.EilenbergZilberLists.cob_erase, ← Finset.sum_sub_distrib]
  simp [smul_sub]

theorem cob_cob (c : List I → A) (s : List I) : cob (cob c) s = 0 := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih =>
    rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_cons]
    have : (fun t => cob c (x :: t)) = fun t => c t - cob (fun r => c (x :: r)) t := by
      funext t; rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_cons]
    rw [this, cob_sub', ih]
    abel

end gen
end ArtinGaloisProofs.CapCoboundaryValue
