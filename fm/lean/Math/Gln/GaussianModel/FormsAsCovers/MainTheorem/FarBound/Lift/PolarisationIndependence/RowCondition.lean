import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.UniformConstants

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift.Same
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary

variable {r : ℕ} {s s' : Setting r} {z : CentralCharge r} {K θ : ℝ}

def Rooted (δ : ℝ) (e : ℚ) (H : s.D → ℝ) (ρ : Stability s.D) : Prop := (∀ X, ρ.Z X = ideal r (s.χ X)) ∧
  ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∃ σ, Good σ z K ∧ Sees σ e W H ∧
    ∀ ξ > 0, ∃ τ w, ImChain ξ σ z (4 * (r + 1)) τ w ∧ ρ.Turns τ.toSlicing id 1

variable (r) in
theorem exists_rigid : ∃ δ > 0, ∃ e > 0, ∀ {s : Setting r} {𝒮} (_ : Ordinary.Action 𝒮 s) {H} {ρ ρ' : Stability s.D},
    HasKoszul s → IsLength H → Rooted δ e H ρ → Rooted δ e H ρ' → ρ = ρ' := by
  obtain ⟨K₀, K0, ref⟩ := exists_reference r
  have quarter : {θ : ℝ | |θ| = π / 4}.Finite := (Set.toFinite {π / 4, -(π / 4)}).subset fun _ => eq_or_eq_neg_of_abs_eq
  obtain ⟨δ₀, δ0, small, coarse⟩ := ((eventually_le_nhds one_pos).and <|
    quarter.eventually_all.2 fun θ (e : _ = _) => Ordinary.Short.exists_computes r (θ := θ) (ε := 1 / 100) (by angles) (by simp) K0).exists_gt
  obtain ⟨e, e0, l⟩ := exists_pos_rat_lt δ0
  obtain ⟨δ, δ1, ref⟩ := ref δ₀ δ0
  refine ⟨_, lt_min δ0 δ1, e, e0, fun {s 𝒮} α H ρ ρ' koszul len u v => ?_⟩
  have key {ρ} (u : Rooted (min δ₀ δ) e H ρ) : Good ρ (ideal r) K₀ ∧ ∃ z, dist z (charge r 1) < δ₀ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∃ σ, Good σ z K ∧ Sees σ e W H ∧
      ∃ ξ > 0, ∀ τ w, ImChain ξ σ z (4 * (r + 1)) τ w → ρ.Turns τ.toSlicing id δ₀ := by
    obtain ⟨Z, z, near, adm, K, Kp, W, W0, σ, g, sees, chain⟩ := u
    obtain ⟨ξ, ξ0, C, ref⟩ := ref z (lt_min_iff.1 near).2 K Kp
    obtain ⟨ρ', g', -, turns⟩ := ref s σ g
    obtain ⟨τ, w, c, t⟩ := chain ξ ξ0
    obtain rfl : ρ = ρ' := Stability.eq_of_turns ((t.comp (turns τ w c).symm).mono (by linarith [two_le_pi])) (funext fun X => (Z X).trans (g'.Z X).symm)
    exact ⟨g', z, (lt_min_iff.1 near).1, adm, K, Kp, W, W0, σ, g, sees, ξ, ξ0, turns⟩
  obtain ⟨good, z, near, adm, K, Kp, W, W0, σ, g, sees, ξ, ξ0, turns⟩ := key u
  obtain ⟨good', z', near', adm', K', Kp', W', W1, σ', g', sees', ξ', ξ1, turns'⟩ := key v
  refine Alike.eq (fun θ m X J => ?_) (funext fun X => (good.Z X).trans (good'.Z X).symm)
  obtain ⟨V, N, -, h⟩ := coarse θ m 𝒮 e ((abs_of_pos (mod_cast e0)).trans_le l.le) (Bool.rec z z') (Bool.rec near near') (Bool.rec adm adm')
    (max K K') (by positivity) (min ξ ξ') (by positivity) (max W W') (by positivity)
  have a := h _ α _ _ _ false koszul len (good_mono g (by simp)) (sees.mono (by simp)) good (fun _ _ c => turns _ _ (c.mono (by simp))) X J
  have b := h _ α _ _ _ true koszul len (good_mono g' (by simp)) (sees'.mono (by simp)) good' (fun _ _ c => turns' _ _ (c.mono (by simp))) X J
  refine (Finset.sum_le_sum fun j _ => dist_triangle_left (ρ.rk _ X) (ρ'.rk _ X) (H (α.apply V (X⟦j⟧)) / N)).trans ?_
  simp only [Finset.sum_add_distrib, Real.dist_eq]; linarith only [a, b]

def margin (r : ℕ) : ℝ := (exists_rigid r).choose

def width (r : ℕ) : ℚ := (exists_rigid r).choose_spec.2.choose

theorem margin_pos (r) : 0 < margin r := (exists_rigid r).choose_spec.1

theorem width_pos (r) : 0 < width r := (exists_rigid r).choose_spec.2.choose_spec.1

theorem Rooted.eq {𝒮} (α : Ordinary.Action 𝒮 s) {H} {ρ ρ' : Stability s.D} (k : HasKoszul s) (l : IsLength H) :
    Rooted (margin r) (width r) H ρ → Rooted (margin r) (width r) H ρ' → ρ = ρ' := (exists_rigid r).choose_spec.2.choose_spec.2 α k l

def Based (H ν : s.D → ℝ) (ρ : Stability s.D) : Prop := Good ρ (ideal r) (idealBound r) ∧
  ∃ z, dist z (charge r 1) < margin r ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∃ σ, Good σ z K ∧ Sees σ (width r) W H ∧ (∀ X, ν X ≤ K * σ.mass X) ∧
    ∃ ξ > 0, ∀ τ w, ImChain ξ σ z (4 * (r + 1)) τ w → ρ.Turns τ.toSlicing id 1

structure Pulls (F : s.D ⥤ s'.D) (σ : Stability s.D) (σ' : Stability s'.D) : Prop where
  below {θ : ℝ} {X : s.D} : σ.below θ X ↔ σ'.below θ (F.obj X)
  above {θ : ℝ} {X : s.D} : σ.above θ X ↔ σ'.above θ (F.obj X)
  Z (X : s.D) : σ'.Z (F.obj X) = σ.Z X

structure Embeds (F : s.D ⥤ s'.D) : Prop where
  χ (X : s.D) : s'.χ (F.obj X) = s.χ X
  pull {σ' : Stability s'.D} {z : CentralCharge r} {K : ℝ} : Good σ' z K → ∃ σ, Pulls F σ σ'
  twist {σ' : Stability s'.D} {z : CentralCharge r} {K : ℝ} : Good σ' z K → ∀ a θ X, (σ'.below θ (F.obj ((s.T a).obj X)) ↔ σ'.below θ ((s'.T a).obj (F.obj X))) ∧
    (σ'.above θ (F.obj ((s.T a).obj X)) ↔ σ'.above θ ((s'.T a).obj (F.obj X)))

variable {F : s.D ⥤ s'.D} {σ τ : Stability s.D} {σ' τ' : Stability s'.D}

namespace Pulls
variable (p : Pulls F σ σ')
include p

theorem raises (q : Pulls F τ τ') (t : σ'.Raises τ'.toSlicing id θ) : σ.Raises τ.toSlicing id θ := fun _ _ b => q.below.2 (t (p.below.1 b))

theorem turns (q : Pulls F τ τ') (t : σ'.Turns τ'.toSlicing id θ) : σ.Turns τ.toSlicing id θ := ⟨p.raises q t.1, fun _ _ b => q.above.2 (t.2 (p.above.1 b))⟩

theorem twist (e : Embeds F) (g : Good σ' z K) (a) : Pulls F (σ.comap (s.T a)) (σ'.comap (s'.T a)) :=
  ⟨p.below.trans (e.twist g ..).1, p.above.trans (e.twist g ..).2, fun X => show σ'.Z _ = σ.Z _ by rw [← p.Z, g.Z, g.Z, e.χ, s.χ_twist, s'.χ_twist, e.χ]⟩

theorem exists_chain (e : Embeds F) (g : Good σ' z K) (K0 : 0 < K) (adm : Admissible z) {ξ : ℝ} (pos : 0 < ξ) (l : ℕ) :
    ∃ τ τ' w, ImChain ξ σ z l τ w ∧ ImChain ξ σ' z l τ' w ∧ Pulls F τ τ' ∧ Admissible w ∧ ∃ K > 0, Good τ' w K := by
  induction l with
  | zero => exact ⟨σ, σ', z, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, p, adm, K, K0, g⟩
  | succ l ih =>
    obtain ⟨ρ, ρ', w, c, c', p, adm, K, K0, g⟩ := ih
    obtain ⟨η, n, small⟩ := exists_narrow r K pos
    rw [← abs_of_pos (a := (η : ℝ)) (mod_cast n.1)] at small
    obtain ⟨K', K1, _, -, _, _, -, k⟩ := exists_step (Z := {w}) isCompact_singleton (by simpa) n K0 one_pos one_pos
    obtain ⟨τ', g', st, -⟩ := k s' ρ' w rfl g (-Complex.I) (by simp) (by simp) (by simp)
    obtain ⟨τ, q⟩ := e.pull g'
    refine ⟨τ, τ', _, ⟨ρ, w, η, c, ⟨fun X => ?_, p.raises q st.2, q.raises p st.3⟩, small, rfl, fun X => by rw [← q.Z, g'.Z, e.χ]⟩,
      ⟨ρ', w, η, c', st, small, rfl, g'.Z⟩, q, adm.step _ (by simp) (by simp), K', K1, g'⟩
    rw [← q.Z, st.Z, p.Z]
    exact congrArg (· - _) ((p.twist e g η).Z X)

variable [F.CommShift ℤ] [F.IsTriangulated]

theorem cuts {A X B} (c : σ.Cuts θ A X B) : σ'.Cuts θ (F.obj A) (F.obj X) (F.obj B) := ⟨c.1.map F, p.below.1 c.2, p.above.1 c.3⟩

theorem mass (X) : σ'.mass (F.obj X) = σ.mass X := by
  simpa using σ.mass_map (τ := σ') (F := F.obj) (a := 0) (z := 1) (fun θ _ _ _ c => (add_zero θ).symm ▸ p.cuts c) (by simpa using p.Z) X

theorem mass_lo (θ X) : σ'.mass (σ'.lo θ (F.obj X)) = σ.mass (σ.lo θ X) := (σ'.isNorm.iso (p.cuts (σ.cuts θ X)).loIso).trans (p.mass _)

theorem mass_hi (θ X) : σ'.mass (σ'.hi θ (F.obj X)) = σ.mass (σ.hi θ X) := (σ'.isNorm.iso (p.cuts (σ.cuts θ X)).hiIso).trans (p.mass _)

theorem good (e : Embeds F) (g : Good σ' z K) (c : σ.Complete σ.mass) : Good σ z K := by
  obtain ⟨β, lt, ε, pos, t⟩ := g.rough
  refine ⟨fun X => by rw [← p.Z, g.Z, e.χ], c, g.norm, fun X => by rw [← p.mass, ← e.χ]; exact g.bound _, β, lt, ε, pos, fun a l => ?_⟩
  have := p.turns (p.twist e g a) ⟨(t a l).1, (t a l).2⟩
  exact ⟨this.1, this.2⟩

theorem rooted {H : s.D → ℝ} {H' ν : s'.D → ℝ} (e : Embeds F) (b : Based H' ν σ') (len : IsLength H') (same : ∀ X, H' (F.obj X) = H X)
    (complete : ∀ {σ σ' K}, Pulls F σ σ' → σ'.Complete σ'.mass → (∀ X, ν X ≤ K * σ'.mass X) → σ.Complete σ.mass) : Rooted (margin r) (width r) H σ := by
  obtain ⟨good, z, near, adm, K, K0, W, W0, τ', g, sees, mass, ξ, ξ0, turns⟩ := b
  obtain ⟨τ, q⟩ := e.pull g
  refine ⟨fun X => by rw [← p.Z, good.Z, e.χ], z, near, adm, K, K0, W, W0, τ, q.good e g (complete q g.complete mass), fun Y => ?_, fun ζ pos => ?_⟩
  · have shift (j : ℤ) : H' ((F.obj Y)⟦j⟧) = H (Y⟦j⟧) := (len.iso ((F.commShiftIso j).app Y)).symm.trans (same _)
    simpa only [(q.twist e g _).mass_lo, (q.twist e g _).mass_hi, shift, e.χ] using sees (F.obj Y)
  · obtain ⟨ρ, ρ', w, c, c', k, -⟩ := q.exists_chain e g K0 adm (lt_min pos ξ0) (4 * (r + 1))
    exact ⟨ρ, w, c.mono (by simp), p.turns k (turns _ _ (c'.mono (by simp)))⟩

end Pulls
end FormsAsCovers.Summit.Far.Lift.Same
