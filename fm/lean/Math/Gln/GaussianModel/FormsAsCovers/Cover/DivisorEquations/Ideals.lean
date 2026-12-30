import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.IdealMembership

noncomputable section

namespace FormsAsCovers.Cover.Eqns
open GaussianFoundations GaussianFoundations.Integers Rules Graphs Filter Topology MeasureTheory FormsAsCovers.Powers.Bands Cells

variable {L L' : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (Grand.thetaCode L) Z} {R : Realisation N L'}
  {w w' ρ : ℝ} {J : L'.Place → ℝ} {A θ θ' φ ψ : Z → ℝ}

local notation "𝒞" => R.curve.square

theorem eventually_V_le (f : (𝒞).Fin φ) (l : comass φ < w') (p : 0 < ρ) : ∀ᶠ w in atTop, (𝒞).V φ w w' ≤ (w - mass φ) * (w' - comass φ) - (𝒞).E φ + ρ := by
  filter_upwards [((Square.Flat.out f.adj (sub_pos.2 l)).comp (tendsto_atTop_add_const_right _ (-mass φ) tendsto_id)).eventually_const_le (sub_lt_self _ p)] with w h
  rw [Function.comp_apply, Square.defect_adj f.isOpen, Square.E_adj f.isOpen, Square.defect, add_sub_cancel, id, add_add_neg_cancel'_right] at h
  linarith

namespace Cells
variable (x : Cells R.curve)

theorem ideal_leg : x.ideal ψ (J, 0) w w' = x.ideal ψ 0 w w' ⊓ x.a.zeros J := by simp [Cells.ideal]

variable (l : w ≤ x.a.width) (l' : w' ≤ x.b.width)
include l'

theorem excess_ideal_sup_le (o : IsOpenProfile ψ) (f : (𝒞).Fin φ) (j : R.curve.Regular J) (lt : comass φ < w') :
    x.vol * exc (x.ideal ψ 0 w w' ⊔ x.ideal φ 0 w w') (x.a.zeros J) ≤ x.b.width * excMod J (x.b.K (Z.adj ψ)) (x.b.K (Z.adj φ)) + (w' - comass φ) * ∫ v, J v := by
  have d := x.apart; have := x.b.width_pos; have := x.a.width_pos
  have le {ψ} (o : IsOpenProfile ψ) : x.ideal ψ 0 w w' ≤ x.a.Γ (x.b.K (Z.adj ψ) ⊓ x.b.T w') := by
    rw [x.a.Γ_inf, x.a.Γ_eq (x.b.T w'), ← Rules.Factor.symm d o]; exact inf_le_left.trans (inf_le_inf_right _ inf_le_left)
  have h : _ ≤ excMod J _ _ + _ * ∫ v, J v := x.a.sums ⟨J, j⟩ (x.b.K (Z.adj ψ) ⊓ x.b.T w') (by member) (x.b.bundle_kernel_inf_truncation f.adj l').1
  have cut : excMod J (x.b.K (Z.adj ψ) ⊓ x.b.T w') (x.b.K (Z.adj φ) ⊓ x.b.T w') ≤ excMod J (x.b.K (Z.adj ψ)) (x.b.K (Z.adj φ)) :=
    integral_mono (integrable_excessUpToDepth _ _ j.integrable) (integrable_excessUpToDepth _ _ j.integrable) fun v => (Crossings.clean_T _ f.adj (by simpa) l' v).excTo_cut _ _
  have r := x.b.rk_K_T f.adj.profile l'
  rw [mass_adj, max_eq_left (by linarith)] at r
  grw [Cells.vol, mul_comm x.a.width, mul_assoc, le o, le f.isOpen, x.a.zeros_eq j, h, cut, ← r]; linarith

include l

theorem rk_leg (o : IsOpenProfile ψ) (j : R.curve.Regular J) : x.vol * rk (x.ideal ψ 0 w w' ⊓ x.a.zeros J) = (𝒞).V ψ (w - ∫ v, J v) w' := by
  simpa [ideal_leg] using x.rk_ideal o j Stable.zero.regular l l'

theorem vol_mul_rank_ideal_eq (o : IsOpenProfile ψ) : x.vol * rk (x.ideal ψ 0 w w') = (𝒞).V ψ w w' := by simpa using x.rk_leg l l' o Stable.zero.regular

theorem rk_sum (a : IsOpenProfile φ) (b : IsOpenProfile ψ) :
    x.vol * rk (x.ideal φ 0 w w' ⊔ x.ideal ψ 0 w w') = (𝒞).V φ w w' + (𝒞).V ψ w w' - (𝒞).V (φ ⊔ ψ) w w' := by
  rw [← x.vol_mul_rank_ideal_eq l l' a, ← x.vol_mul_rank_ideal_eq l l' b, ← x.vol_mul_rank_ideal_eq l l' (a.sup b), ← mul_add, ← rk_sup_add_inf,
    show x.ideal (φ ⊔ ψ) 0 w w' = x.ideal φ 0 w w' ⊓ x.ideal ψ 0 w w' by
      simp only [Cells.ideal, polys, x.a.K_sup a.profile b.profile, x.b.Γ_inf, ← inf_inf_distrib_right]]
  ring

end Cells

theorem eventually_widths (w w' : ℝ) : ∀ᶠ x in fine R.curve, w ≤ x.a.width ∧ w' ≤ x.b.width :=
  ((Cells.both (Cell.eventually_wide w)).and (Cells.both (Cell.eventually_wide w'))).mono fun _ h => ⟨h.1.1, h.2.2⟩

theorem spans_of_divides (j : Stable R J) (o : IsOpenProfile A) (a : IsOpenProfile φ) (b : IsOpenProfile ψ) (f : (𝒞).Fin (A + φ)) (le : A + ψ ≤ θ) (p : 0 < ρ)
    (h : ∀ k, excMod J (R.curve.K k (Z.adj ψ)) (R.curve.K k (Z.adj φ)) = 0) : Spans R (θ, 0) (A + φ, 0) (A, J, 0) ρ := by
  obtain ⟨w', l', lt⟩ := ((eventually_ge_atTop (Triple.deg₂ (L := L') (θ, 0) + 1)).and (eventually_gt_atTop (comass (A + φ)))).exists
  obtain ⟨w, l, small⟩ := ((eventually_ge_atTop ((Triple.deg₁ (L := L') (θ, 0) + 1) ⊔ mass (A + φ))).and
    ((tendsto_atTop_add_const_right _ (-∫ v, J v) tendsto_id).eventually (eventually_V_le f lt p))).exists
  simp only [sup_le_iff] at l
  refine ⟨w, w', l.1, l', (eventually_below (o.add b) le).mono fun χ u => (eventually_below f.isOpen le_rfl).mono fun χ₁ u₁ =>
    (eventually_below o le_rfl).mono fun χ₂ u₂ => ?_⟩
  rw [← u₁.2.1.antisymm u₁.2.2, ← u₂.2.1.antisymm u₂.2.2]
  filter_upwards [eventually_widths w w', eventually_widths 0 (mass (Z.adj A) + mass (Z.adj ψ ⊔ Z.adj φ))] with x ⟨k, k'⟩ ⟨_, wide⟩
  have zero : x.b.width * excMod J (x.b.K (Z.adj (A + ψ))) (x.b.K (Z.adj (A + φ))) = 0 := by
    rw [← h ⌈mass (Z.adj ψ ⊔ Z.adj φ)⌉₊]
    simp only [excMod, excessUpToDepth, ← integral_const_mul, adj_add, zero_add, Crossings.excAt_factor_curve _ o.adj.profile IsOpenProfile.zero.profile b.adj.profile a.adj.profile wide
      (k := ⌈mass (Z.adj ψ ⊔ Z.adj φ)⌉₊) (by simpa using Nat.le_ceil _)]
  have sum := x.excess_ideal_sup_le (w := w) k' (o.add b) f j.regular lt
  have r := x.rk_leg k k' f.isOpen j.regular; have r' := x.vol_mul_rank_ideal_eq k k' f.isOpen; have := x.vol_pos
  grw [x.ideal_anti (o.add b) u.1 u.2.1, ideal_leg, ← sup_le (x.ideal_anti o (o.add b) (le_add_of_nonneg_right b.1)) (x.ideal_anti o f.1 (le_add_of_nonneg_right a.1))]
  generalize x.ideal (A + ψ) 0 w w' = P at *; generalize x.ideal (A + φ) 0 w w' = Q at *
  have s := rk_sup_add_inf Q ((P ⊔ Q) ⊓ x.a.zeros J)
  rw [← inf_assoc, inf_eq_left.2 (le_sup_right (a := P))] at s; rw [excess_eq_rank_sub_rank_inf₂] at sum; rw [id, ← sub_eq_add_neg] at small
  rw [exc, ← sup_assoc, sup_inf_self]
  linarith [f.le_V l.2 lt.le, congrArg (x.vol * ·) s]

theorem spans_of_cross (j : Stable R J) (a : (𝒞).Fin φ) (b : (𝒞).Fin ψ) (z : φ ⊓ ψ = 0) (p : 0 < ρ) (len : (𝒞).cross 0 φ ψ ≤ ∫ v, R.curve.crossLen φ ψ v)
    (h : ∀ᵐ v, R.curve.crossTail φ ψ v (J v) = 0) : Spans R (0, J, 0) (Z.adj φ, 0) (Z.adj ψ, 0) ρ := by
  have e : φ ⊔ ψ = φ + ψ := by rw [← inf_add_sup, z, zero_add]
  have f := e ▸ (a.lattice b).1
  have m := mass_nonneg a.profile; have m' := mass_nonneg b.profile
  obtain ⟨w, l, small⟩ := ((eventually_ge_atTop (((∫ v, J v) + 1) ⊔ (comass φ ⊔ comass ψ))).and
    (eventually_V_le (w' := mass φ + mass ψ + 1) f.adj (by simp [mass_add a.profile b.profile]) p)).exists
  simp only [sup_le_iff] at l
  refine ⟨w, mass φ + mass ψ + 1, by simpa [Triple.deg₁] using l.1, by simpa [Triple.deg₂] using add_nonneg m m', (eventually_below .zero le_rfl).mono fun χ u =>
    (eventually_below a.adj.1 le_rfl).mono fun χ₁ u₁ => (eventually_below b.adj.1 le_rfl).mono fun χ₂ u₂ => ?_⟩
  rw [← u.2.1.antisymm u.2.2, ← u₁.2.1.antisymm u₁.2.2, ← u₂.2.1.antisymm u₂.2.2]
  filter_upwards [eventually_widths w (mass φ + mass ψ + 1)] with x ⟨k, k'⟩
  rw [integral_congr_ae (g := fun v => J v * mass φ - x.b.width * excessUpToDepth (x.b.K ψ) (x.b.K φ) v (J v)) ((h.and j.nonneg).mono fun v h =>
      (Crossings.crossLen_eq a.profile b.profile h.1).trans (Crossings.crossTo_eq _ a.profile b.profile (by rw [e, mass_add a.profile b.profile]; linarith) h.2 v)),
    integral_sub (j.integrable.mul_const _) ((integrable_excessUpToDepth _ _ j.integrable).const_mul _), integral_mul_const, integral_const_mul, ← excMod] at len
  have sum := x.excess_ideal_sup_le (w := w) k' b.adj.1 a.adj j.regular (by rw [comass_adj]; linarith)
  have r := (x.rk_leg k k' .zero j.regular).trans_le (Square.V_le .zero ..); have r' := x.rk_sum k k' a.adj.1 b.adj.1
  have v := a.adj.le_V (w := w) (w' := mass φ + mass ψ + 1) (by simpa using l.2.1) (by rw [comass_adj]; linarith)
  have v' := b.adj.le_V (w := w) (w' := mass φ + mass ψ + 1) (by simpa using l.2.2) (by rw [comass_adj]; linarith)
  rw [mass_zero, comass_zero, max_eq_left (by linarith), max_eq_left (by linarith)] at r; rw [← adj_sup, e] at r'; rw [excess_eq_rank_sub_rank_inf₂, sup_comm] at sum
  simp only [mass_adj, comass_adj, adj_adj, Square.E_adj a.1, Square.E_adj b.1, Square.E_adj f.1, mass_add a.profile b.profile, comass_add a.profile b.profile, Square.cross,
    zero_add, Square.E_zero] at sum small v v' len
  rw [ideal_leg, excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_eq_right.2 (sup_le (x.ideal_anti .zero a.adj.1 a.adj.1.1) (x.ideal_anti .zero b.adj.1 b.adj.1.1))]
  linarith

theorem spans_of_far (t : IsTheta 𝒞 θ) (t' : IsTheta 𝒞 θ') (a : IsOpenProfile φ) (b : IsOpenProfile ψ) (l : φ ≤ θ) (l' : ψ ≤ θ') (z : φ ⊓ ψ = 0)
    (small : (1 + mass θ + mass θ' - mass φ - mass ψ) * (1 + comass θ + comass θ' - comass φ - comass ψ) - 1 + mass θ * comass θ' + mass θ' * comass θ ≤ ρ) :
    Spans R 0 (θ, 0) (θ', 0) ρ := by
  have bounds {θ φ} (t : IsTheta 𝒞 θ) (a : IsOpenProfile φ) (l : φ ≤ θ) : 0 ≤ mass θ ∧ 0 ≤ comass θ ∧ mass φ ≤ mass θ ∧ comass φ ≤ comass θ :=
    ⟨t.null.mass_nonneg, by simpa using t.null.adj.mass_nonneg, t.null.mass_le a l, by simpa using t.null.adj.mass_le a.adj (adj_mono l)⟩
  obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ := And.intro (bounds t a l) (bounds t' b l')
  refine ⟨mass θ + (mass θ' + 1), comass θ + (comass θ' + 1), by simp [Triple.deg₁]; linarith, by simp [Triple.deg₂]; linarith,
    (eventually_below .zero le_rfl).mono fun χ u => (eventually_below a l).mono fun χ₁ u₁ => (eventually_below b l').mono fun χ₂ u₂ => ?_⟩
  rw [← u.2.1.antisymm u.2.2]
  filter_upwards [eventually_widths (mass θ + (mass θ' + 1)) (comass θ + (comass θ' + 1))] with x ⟨k, k'⟩
  have r := (x.vol_mul_rank_ideal_eq k k' .zero).trans_le (Square.V_le .zero ..); have r' := (x.rk_sum k k' u₁.1 u₂.1).ge
  have m := mass_sup_add_inf a.profile b.profile; have m' := comass_sup_add_inf a.profile b.profile
  simp only [z, mass_zero, comass_zero, add_zero] at m m' r
  grw [Square.V_mono (a.sup b) (u₁.1.sup u₂.1) (sup_le_sup u₁.2.1 u₂.2.1) le_rfl le_rfl, Square.V_le (a.sup b), m, m'] at r'
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at r r'
  have v := t.null.le_V (a := mass θ' + 1) (b := comass θ' + 1) u₁.1 u₁.2.2 (by positivity) (by positivity)
  have v' := t'.null.le_V (a := mass θ + 1) (b := comass θ + 1) u₂.1 u₂.2.2 (by positivity) (by positivity)
  rw [add_left_comm, add_left_comm (comass θ')] at v'
  change x.vol * exc (x.ideal 0 0 _ _) (x.ideal χ₁ 0 _ _ ⊔ x.ideal χ₂ 0 _ _) ≤ _
  rw [excess_of_ge₂ (sup_le (x.ideal_anti .zero u₁.1 u₁.1.1) (x.ideal_anti .zero u₂.1 u₂.1.1))]
  linarith

end FormsAsCovers.Cover.Eqns
