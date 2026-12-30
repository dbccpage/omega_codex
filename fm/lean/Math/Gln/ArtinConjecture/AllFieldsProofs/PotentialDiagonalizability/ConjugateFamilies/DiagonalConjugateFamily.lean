import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ConjugateFamilies.Circle
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalConjugationBounds
open Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def dT (a : Fin n → ℕ) (u : (PadicAlgCl p)ˣ) : GL (Fin n) (PadicAlgCl p) :=
  ⟨Matrix.diagonal fun i => ((u ^ a i : (PadicAlgCl p)ˣ) : PadicAlgCl p),
   Matrix.diagonal fun i => ((u⁻¹ ^ a i : (PadicAlgCl p)ˣ) : PadicAlgCl p),
   by rw [Matrix.diagonal_mul_diagonal]; simp [← Units.val_mul, ← mul_pow],
   by rw [Matrix.diagonal_mul_diagonal]; simp [← Units.val_mul, ← mul_pow]⟩

theorem diagPow_one (a : Fin n → ℕ) : dT (p := p) a 1 = 1 := by
  ext i j
  simp [dT, Matrix.diagonal, Matrix.one_apply]

theorem diagPow_conj_apply (a : Fin n → ℕ) (u : (PadicAlgCl p)ˣ) (M : GL (Fin n) (PadicAlgCl p)) (i j : Fin n) :
    ((dT a u * M * (dT a u)⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j =
      (u : PadicAlgCl p) ^ a i * (M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j * (u : PadicAlgCl p)⁻¹ ^ a j := by
  simp [dT, Matrix.mul_apply, Matrix.diagonal, Units.val_inv_eq_inv_val]

theorem diagPow_conj_sub_one_apply (a : Fin n → ℕ) (u : (PadicAlgCl p)ˣ) (M : GL (Fin n) (PadicAlgCl p)) (i j : Fin n) :
    (((dT a u * M * (dT a u)⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j =
      (u : PadicAlgCl p) ^ a i * (((M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j) *
        (u : PadicAlgCl p)⁻¹ ^ a j := by
  rw [Matrix.sub_apply, Matrix.sub_apply, diagPow_conj_apply]
  by_cases h : i = j
  · subst h
    have hu : (u : PadicAlgCl p) ^ a i * (u : PadicAlgCl p)⁻¹ ^ a i = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ u.ne_zero, one_pow]
    rw [Matrix.one_apply_eq, mul_sub, sub_mul, mul_one, hu]
  · rw [Matrix.one_apply_ne h, sub_zero, sub_zero]

theorem norm_diagonalPow_conj_sub_one_entry (a : Fin n → ℕ) (u : (PadicAlgCl p)ˣ) (M : GL (Fin n) (PadicAlgCl p)) (i j : Fin n) :
    ‖(((dT a u * M * (dT a u)⁻¹ : GL (Fin n) (PadicAlgCl p)) : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j‖ =
      ‖(u : PadicAlgCl p)‖ ^ a i * ‖((M : Matrix (Fin n) (Fin n) (PadicAlgCl p)) - 1) i j‖ *
        ‖(u : PadicAlgCl p)‖⁻¹ ^ a j := by
  rw [diagPow_conj_sub_one_apply, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]

def uPt (c : (PadicAlgCl p)ˣ) (x : Cir p) : (PadicAlgCl p)ˣ := Units.mk0 (pt (c : PadicAlgCl p) x) (pt_ne _ c.ne_zero x)

theorem step (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hρ : PadicHodge.Crys H ρ) (a : Fin n → ℕ)
    (c : (PadicAlgCl p)ˣ) (hc1 : ‖(c : PadicAlgCl p)‖ ≤ 1) (c₀ : ℝ) (hc₀ : c₀ < 1)
    (b1 : ∀ g ∈ H, ∀ i j, ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ c₀)
    (b2 : ∀ g ∈ H, ∀ i j,
      ‖(((dT a c * ρ g * (dT a c)⁻¹ : GL (Fin n) (PadicHodge.Qp p)) : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ c₀) :
    ∃ (X : Type) (𝒜 : Subalgebra (PadicHodge.Qp p) (X → ℂ_[p])) (r : X → PadicHodge.LRep p n) (Mw : PadicHodge.Γ p → Multiset ℤ) (x y : X),
      IsDomain 𝒜 ∧ (∀ f : X → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜) ∧
      (∀ g ∈ H, ∀ i j : Fin n, (fun x : X => ((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j : ℂ_[p])) ∈ 𝒜) ∧
      (∃ c < (1 : ℝ), ∀ x : X, ∀ g ∈ H, ∀ i j : Fin n, ‖((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ c) ∧
      (∀ ε > 0, ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, g ∈ H → ∀ (x : X) (i j : Fin n),
        ‖((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ ≤ ε) ∧
      (∀ x : X, PadicHodge.Crys H (r x) ∧ PadicHodge.DeR H (r x) ∧ ∀ γ : PadicHodge.Γ p, PadicHodge.HasHT H (r x) γ (Mw γ)) ∧
      r x = ρ ∧ r y = fun g => dT a c * ρ g * (dT a c)⁻¹ := by
  have hc : (c : PadicAlgCl p) ≠ 0 := c.ne_zero
  have hcp : 0 < ‖(c : PadicAlgCl p)‖ := norm_pos_iff.2 hc
  have hH : IsOpen (H : Set (PadicHodge.Γ p)) := hρ.1.1
  set r : Cir p → PadicHodge.LRep p n := fun x g => dT a (uPt c x) * ρ g * (dT a (uPt c x))⁻¹ with hr
  have hdR : PadicHodge.DeR H ρ := hL.cris_dR n H ρ hρ
  have hHT : PadicHodge.IsHodgeTateLocal H ρ := hL.hodgeTateOfDeRham n H ρ hdR
  choose Mw hMw using fun γ => hHT.2 γ
  have hres : ∀ x : Cir p, (PadicHodge.Crys H ρ → PadicHodge.Crys H (r x)) ∧ (PadicHodge.DeR H ρ → PadicHodge.DeR H (r x)) ∧
      (PadicHodge.IsHodgeTateLocal H ρ → ∀ γ M, PadicHodge.HasHT H ρ γ M → PadicHodge.HasHT H (r x) γ M) := fun x => by
    obtain ⟨h1, -, h3, h4, -⟩ := hL.res n H H ρ (r x) (dT a (uPt c x)) 1 hH (fun g hg => by simpa using hg)
      (fun g _ => by simp [hr])
    exact ⟨h1, h3, fun hh γ M hM => ((h4 hh).2 γ M).1 (by simpa using hM)⟩
  have hnorm : ∀ x : Cir p, ∀ g i j, ‖((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ =
      ‖pt (c : PadicAlgCl p) x‖ ^ a i * ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ *
        ‖pt (c : PadicAlgCl p) x‖⁻¹ ^ a j := fun x g i j => by
    rw [hr]; exact norm_diagonalPow_conj_sub_one_entry a (uPt c x) (ρ g) i j
  have hnormc : ∀ g i j,
      ‖(((dT a c * ρ g * (dT a c)⁻¹ : GL (Fin n) (PadicHodge.Qp p)) : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ =
      ‖(c : PadicAlgCl p)‖ ^ a i * ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ *
        ‖(c : PadicAlgCl p)‖⁻¹ ^ a j := fun g i j => norm_diagonalPow_conj_sub_one_entry a c (ρ g) i j
  set A := Finset.univ.sup a with hA
  refine ⟨Cir p, alg (c : PadicAlgCl p) hc hc1, r, Mw, (false, ⟨1, norm_one⟩), (true, ⟨1, norm_one⟩),
    alg_domain _ hc hc1, alg_closed _ hc hc1, ?_, ⟨c₀, hc₀, ?_⟩, ?_, ?_, ?_, ?_⟩
  ·
    intro g _ i j
    have e : (fun x : Cir p => ((r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j : ℂ_[p])) =
        lf (c : PadicAlgCl p) (C ((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j) * X ^ a i) (a j) := by
      funext x
      have hx := pt_ne (c : PadicAlgCl p) hc x
      have e1 : (r x g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j = pt (c : PadicAlgCl p) x ^ a i *
          (ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j * (pt (c : PadicAlgCl p) x)⁻¹ ^ a j := by
        show ((dT a (uPt c x) * ρ g * (dT a (uPt c x))⁻¹ : GL (Fin n) (PadicAlgCl p)) :
          Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j = _
        rw [diagPow_conj_apply]
        simp [uPt]
      have key : pt (c : PadicAlgCl p) x ^ a i * (ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j *
          (pt (c : PadicAlgCl p) x)⁻¹ ^ a j = (C ((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j) * X ^ a i).eval
            (pt (c : PadicAlgCl p) x) / pt (c : PadicAlgCl p) x ^ a j := by
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        rw [inv_pow, div_eq_mul_inv]
        ring
      rw [e1, key]
      rfl
    rw [e]
    exact laurentFunction_mem _ hc hc1 _ _
  ·
    intro x g hg i j
    rw [hnorm]
    rcases x with ⟨b, u⟩
    cases b
    · have : ‖pt (c : PadicAlgCl p) (false, u)‖ = 1 := by rw [norm_pt]; rfl
      rw [this, one_pow, inv_one, one_pow, one_mul, mul_one]
      exact b1 g hg i j
    · have : ‖pt (c : PadicAlgCl p) (true, u)‖ = ‖(c : PadicAlgCl p)‖ := by rw [norm_pt]; rfl
      rw [this, ← hnormc]
      exact b2 g hg i j
  ·
    intro ε hε
    set δ := ε * ‖(c : PadicAlgCl p)‖ ^ A with hδ
    have hδ0 : 0 < δ := mul_pos hε (pow_pos hcp A)
    have hone : ρ 1 = 1 := by
      have := hρ.1.2.1 1 (one_mem H) 1 (one_mem H)
      rw [mul_one] at this
      exact (mul_eq_left.1 this.symm)
    have hcont : ContinuousAt (fun g => (ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))) 1 :=
      hρ.1.2.2.continuousAt (hH.mem_nhds (one_mem H))
    have hev : ∀ᶠ g in nhds (1 : PadicHodge.Γ p), ∀ i j : Fin n,
        ‖(ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j - (1 : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j‖ < δ := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      have hc' : ContinuousAt (fun g => (ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j) 1 :=
        (continuous_id.matrix_elem i j).continuousAt.comp hcont
      have := hc'.tendsto.eventually (Metric.ball_mem_nhds ((ρ 1 : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i j) hδ0)
      refine this.mono fun g hg => ?_
      rw [dist_eq_norm, hone, Units.val_one] at hg
      exact hg
    obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 hev
    refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun g hgU hgH x i j => ?_⟩
    have hg := hsub hgU i j
    rw [hnorm, ← Matrix.sub_apply] at *
    have hpt1 : ‖pt (c : PadicAlgCl p) x‖ ≤ 1 := norm_pt_le _ hc1 x
    have hpt2 : ‖(c : PadicAlgCl p)‖ ≤ ‖pt (c : PadicAlgCl p) x‖ := norm_pt_ge _ hc1 x
    have hptp : 0 < ‖pt (c : PadicAlgCl p) x‖ := lt_of_lt_of_le hcp hpt2
    have h1 : ‖pt (c : PadicAlgCl p) x‖ ^ a i ≤ 1 := pow_le_one₀ (norm_nonneg _) hpt1
    have h2 : ‖pt (c : PadicAlgCl p) x‖⁻¹ ^ a j ≤ ‖(c : PadicAlgCl p)‖⁻¹ ^ A := by
      calc ‖pt (c : PadicAlgCl p) x‖⁻¹ ^ a j ≤ ‖(c : PadicAlgCl p)‖⁻¹ ^ a j :=
            pow_le_pow_left₀ (by positivity) (inv_anti₀ hcp hpt2) _
        _ ≤ ‖(c : PadicAlgCl p)‖⁻¹ ^ A :=
            pow_le_pow_right₀ (one_le_inv₀ hcp |>.2 hc1) (Finset.le_sup (Finset.mem_univ j))
    calc ‖pt (c : PadicAlgCl p) x‖ ^ a i * ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i j‖ *
          ‖pt (c : PadicAlgCl p) x‖⁻¹ ^ a j
        ≤ 1 * δ * ‖(c : PadicAlgCl p)‖⁻¹ ^ A := by
          refine mul_le_mul (mul_le_mul h1 hg.le (norm_nonneg _) zero_le_one) h2 (by positivity) (by positivity)
      _ = ε := by
          rw [hδ, one_mul, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_pos hcp A).ne', mul_one]
  · intro x
    exact ⟨(hres x).1 hρ, (hres x).2.1 hdR, fun γ => (hres x).2.2 hHT γ (Mw γ) (hMw γ).2⟩
  · funext g
    have : uPt c (false, ⟨1, norm_one⟩) = 1 := Units.ext (by simp [uPt, pt])
    simp only [hr, this, diagPow_one, one_mul, inv_one, mul_one]
  · funext g
    have : uPt c (true, ⟨1, norm_one⟩) = c := Units.ext (by simp [uPt, pt])
    simp only [hr, this]

end ArtinAllFieldsProofs.DiagonalConjugationBounds
