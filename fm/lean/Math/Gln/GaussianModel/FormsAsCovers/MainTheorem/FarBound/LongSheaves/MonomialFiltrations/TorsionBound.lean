import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.LengthContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.ConvexTwistSplitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.BoundedHulls

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Supply

open QuaternionForms Grand Grand.Limit Diagonal
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open scoped ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {h : (convex P).Convex} {N : Native X} {Γ : (P → ℝ) → N.Sub} {Z : Deg h → N.Sub} {a γ D : P → ℝ}
  {o x y b e g : Deg h} {ρ ε δ θ : ℝ}

local notation "𝐡" => Tests.Space.polar h

variable (Γ Z γ o) in
abbrev extendedRelations (y : Deg h) : N.Sub := Z y ⊔ Γ (↑(y + o) + γ)

variable (free : Boxes.IsFree N Γ ρ) (lattice : N.Lattice Z) (M : N.Limit) [Boxes.Faithful M]

include lattice in
omit [Boxes.Faithful M] in
theorem gauge_hull_extendedRelations_eq_zero (pos : 0 < θ) (room : IsConvex (b.1 - θ • h.1)) (cv : IsConvex e.1) (le : D ≤ b.1 + e.1) : 𝔤 (M.hull (Z x) D) (M.hull (extendedRelations Γ Z γ o (x + e)) b) = 0 :=
  Gauge.eq_zero _ ((LatticeTranslates.spanned_mono le).trans ((hull_lattice M lattice pos room cv x).trans (M.hull_mono le_sup_left)))

include free

theorem new_null (cv : IsConvex a ∧ IsConvex D ∧ IsConvex ((y + o).1 + γ) ∧ IsConvex b.1) (large : IsBroad ((y + o).1 + γ)) (le : a + D ≤ (y + o).1 + γ + b.1) :
    𝔤 (M.hull (Γ a) D) (M.hull (extendedRelations Γ Z γ o y) b) = 0 := null_mono (hull_free M free cv large le) le_rfl (M.hull_mono le_sup_right)

variable (le : ∀ D, Z D ≤ Γ ↑(D + o)) (kills : ∀ D, Γ ↑(D - g + o) ≤ Z D) (convex : IsConvex γ) (deep : ∃ c ≥ γ ⊓ 0, IsConvex c ∧ c + g.1 ≤ e.1) (up : 0 ≤ e.1)

include lattice le kills convex deep up

theorem inf_extendedRelations (cv : IsConvex (y + o).1) : Γ ↑(y + o) ⊓ extendedRelations Γ Z γ o y ≤ Z (y + e) := by
  rw [inf_comm, sup_inf_assoc_of_le _ (le y)]
  obtain ⟨c, above, k, deep⟩ := deep
  refine sup_le (lattice.mono (le_add_of_nonneg_right up)) ((free.inf (isConvex_add₂ cv convex) cv (isConvex_add₂ cv k)
    (le_of_eq_of_le (by rw [add_inf, add_zero]) (add_le_add le_rfl above))).trans ((free.mono ?_).trans (kills _)))
  exact sub_nonneg.1 ((sub_nonneg.2 deep).trans_eq (by push_cast; abel))

theorem torsion_null (big : X.IsBig h) (pos : 0 < δ) (cv : IsConvex (x + o).1 ∧ IsConvex (y + o).1 ∧ IsConvex b.1) (early : x.1 ≤ y.1) :
    𝔤 (M.hull (Γ ↑(x + o)) b ⊓ M.hull (extendedRelations Γ Z γ o y) b) (M.lim (Γ ↑(b + x + o) ⊓ Z (b + y + δ • 𝐡 + e))) = 0 := by
  have first : IsConvex (b + x + o).1 := isConvex_congr (isConvex_add₂ cv.2.2 cv.1) (add_assoc ..).symm
  have second : IsConvex (b + y + δ • 𝐡 + o).1 := isConvex_congr (isConvex_add₂ (isConvex_add₂ cv.2.2 cv.2.1) (isConvex_smul h.2 δ)) (show b.1 + (y.1 + o.1) + δ • h.1 = b.1 + y.1 + δ • h.1 + o.1 by abel)
  have later : b.1 + y.1 + o.1 ≤ (b + y + δ • 𝐡 + o).1 := add_le_add (le_add_of_nonneg_right (smul_nonneg pos.le big.nonneg)) le_rfl
  have fin {a} (c : IsConvex a) : 𝔤 (Γ a) ⊥ ≠ ∞ := (free.size c).trans_ne ENNReal.ofReal_ne_top
  have left : 𝔤 (M.hull (Γ ↑(x + o)) b) (M.lim (Γ ↑(b + x + o))) = 0 := null_mono (free.hull_le M cv.1 cv.2.2) le_rfl (M.mono (free.mono (le_of_eq (by push_cast; abel))))
  have right : 𝔤 (M.hull (extendedRelations Γ Z γ o y) b) (M.lim (extendedRelations Γ Z γ o (b + y + δ • 𝐡))) = 0 := by
    rw [Double.hull_sup, M.sup]
    exact nonpos_iff_eq_zero.1 ((Gauge.sup_sup ..).trans (add_nonpos ((Gauge.le_closure_iff _).1 (M.hull_le big lattice y b pos)).le
      (null_mono (free.hull_le M (isConvex_add₂ cv.2.1 convex) cv.2.2) le_rfl (M.mono (free.mono (le_of_eq_of_le (by push_cast; abel) (add_le_add later le_rfl))))).le))
  have meet := (Double.lim_square M (fun _ a b => (Boxes.Faithful.size le_rfl a b).ge) (π := .id) (π' := .id) (V := extendedRelations Γ Z γ o (b + y + δ • 𝐡)) (fun _ _ => rfl)
    (by simp only [Submodule.map_id, implies_true]) (free.full _) (Wide.full_join (lattice.full _) (free.full _)) (fin first)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨lattice.finite _, fin (isConvex_add₂ second convex)⟩) (Gauge.sup_le_add ..))).2
  exact Gauge.zero_trans _ (nonpos_iff_eq_zero.1 ((Gauge.inf_inf ..).trans (add_nonpos left.le right.le))) (null_mono meet le_rfl (M.mono (le_inf inf_le_left
    ((inf_le_inf_right _ (free.mono (le_trans (add_le_add (add_le_add le_rfl early) le_rfl) later))).trans (inf_extendedRelations free lattice le kills convex deep up second)))))

end FormsAsCovers.Summit.Far.Supply
