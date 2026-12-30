import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_add_padicInt {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) :
    form c (a + b) = form c a + form c b := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem form_neg_padicInt {h : ℕ} (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form c (-a) = - form c a := by
  simp only [form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

variable {X : Ctx p} {M : Mod X}

theorem pt_beta_add (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form_add_padicInt, map_add, mul_add, Finset.sum_add_distrib]

theorem pt_beta_neg (z : Pt M) (a : M.B) : z.β (-a) = - z.β a := by
  simp only [Pt.β, form_neg_padicInt, map_neg, mul_neg, Finset.sum_neg_distrib]

theorem pt_eqv_symm (z : Pt M) {x x' : z.G.CC} (h : Eqv z.β x x') : Eqv z.β x' x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [pt_beta_neg]; ring⟩

theorem pt_eqv_trans (z : Pt M) {x x' x'' : z.G.CC} (h : Eqv z.β x x') (h' : Eqv z.β x' x'') :
    Eqv z.β x x'' := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [pt_beta_add]; ring⟩

theorem at_iff_of_eta_eq (z : Pt M) {x x' : z.G.CC} (h : z.eta x' = z.eta x) (y : Fin (M.d + 1) → z.G.CC) :
    z.HasBlockPointAt x' y ↔ z.HasBlockPointAt x y := by
  simp only [Pt.HasBlockPointAt, Pt.E, h]

theorem etaAt_eq_of_reps₃ (hcl : ClassesOfPoint p) (z : Pt M) {XX XX' : Finset z.G.CC} (h1 : z.Reps XX)
    (h2 : z.Reps XX') (y : Fin (M.d + 1) → z.G.CC) : z.etaAt XX y = z.etaAt XX' y := by
  classical
  have hE : ∀ x x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x := fun x =>
    ((hcl X M z).2.2.2.2.2.2.1 x).2.2.2.1
  have f1 : ∀ x ∈ XX, ∃ x0 ∈ XX', Eqv z.β x0 x := fun x hx => h2.2.2 x (h1.1 x hx)
  have f2 : ∀ x ∈ XX', ∃ x0 ∈ XX, Eqv z.β x0 x := fun x hx => h1.2.2 x (h2.1 x hx)
  choose f hf using f1
  choose g hg using f2
  funext i k
  simp only [Pt.etaAt, Finset.sum_filter]
  refine Finset.sum_bij' (fun x hx => f x hx) (fun x hx => g x hx) (fun x hx => (hf x hx).1)
    (fun x hx => (hg x hx).1) ?_ ?_ ?_
  · intro x hx
    have e1 := (hg (f x hx) (hf x hx).1).2
    have e2 := (hf x hx).2
    exact h1.2.1 _ (hg _ (hf x hx).1).1 _ hx (pt_eqv_trans z e1 e2)
  · intro x hx
    have e1 := (hf (g x hx) (hg x hx).1).2
    have e2 := (hg x hx).2
    exact h2.2.1 _ (hf _ (hg x hx).1).1 _ hx (pt_eqv_trans z e1 e2)
  · intro x hx
    obtain ⟨hm, he⟩ := hE _ _ (hf x hx).2
    rw [at_iff_of_eta_eq z he.symm y, hm, he]
    
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
