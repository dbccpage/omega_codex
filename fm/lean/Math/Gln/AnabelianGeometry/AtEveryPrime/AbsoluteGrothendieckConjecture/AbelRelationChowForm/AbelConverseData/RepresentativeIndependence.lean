import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.RepresentativeIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem pt_beta_add_atEveryPrime (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form_add_padicInt, map_add, mul_add, Finset.sum_add_distrib]

theorem pt_eqv_trans_atEveryPrime (z : PtAtEveryPrime M) {x x' x'' : z.G.CC} (h : Eqv z.β x x') (h' : Eqv z.β x' x'') :
    Eqv z.β x x'' := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [pt_beta_add_atEveryPrime]; ring⟩

theorem at_iff_of_eta_eq_atEveryPrime (z : PtAtEveryPrime M) {x x' : z.G.CC} (h : z.eta x' = z.eta x) (y : Fin (M.d + 1) → z.G.CC) :
    z.HasBlockPointAt x' y ↔ z.HasBlockPointAt x y := by
  simp only [PtAtEveryPrime.HasBlockPointAt, PtAtEveryPrime.E, h]

theorem etaAt_eq_of_reps₃_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {XX XX' : Finset z.G.CC} (h1 : z.Reps XX)
    (h2 : z.Reps XX') (y : Fin (M.d + 1) → z.G.CC) : z.etaAt XX y = z.etaAt XX' y := by
  classical
  have hE : ∀ x x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x := fun x =>
    ((hcl X M z).2.2.2.2.2.2.1 x).2.2.2.1
  have f1 : ∀ x ∈ XX, ∃ x0 ∈ XX', Eqv z.β x0 x := fun x hx => h2.2.2 x (h1.1 x hx)
  have f2 : ∀ x ∈ XX', ∃ x0 ∈ XX, Eqv z.β x0 x := fun x hx => h1.2.2 x (h2.1 x hx)
  choose f hf using f1
  choose g hg using f2
  funext i k
  simp only [PtAtEveryPrime.etaAt, Finset.sum_filter]
  refine Finset.sum_bij' (fun x hx => f x hx) (fun x hx => g x hx) (fun x hx => (hf x hx).1)
    (fun x hx => (hg x hx).1) ?_ ?_ ?_
  · intro x hx
    have e1 := (hg (f x hx) (hf x hx).1).2
    have e2 := (hf x hx).2
    exact h1.2.1 _ (hg _ (hf x hx).1).1 _ hx (pt_eqv_trans_atEveryPrime z e1 e2)
  · intro x hx
    have e1 := (hf (g x hx) (hg x hx).1).2
    have e2 := (hg x hx).2
    exact h2.2.1 _ (hf _ (hg x hx).1).1 _ hx (pt_eqv_trans_atEveryPrime z e1 e2)
  · intro x hx
    obtain ⟨hm, he⟩ := hE _ _ (hf x hx).2
    rw [at_iff_of_eta_eq_atEveryPrime z he.symm y, hm, he]

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
