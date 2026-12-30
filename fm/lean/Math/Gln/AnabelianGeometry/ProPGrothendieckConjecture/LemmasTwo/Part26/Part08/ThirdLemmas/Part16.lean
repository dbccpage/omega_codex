import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) {w w' : AbsoluteValue X.T.KK ℝ}

theorem conjugate_of_values_agree (nv : NormalizedValueCondition p w) (nv' : NormalizedValueCondition p w') (vg : ∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) w a)
    (vg' : ∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) w' a) (hL : ∀ a ∈ fx (Qb p) X.T.af ⊤, w' a = w a) :
    ∃ d, ∀ a, w' a = w (X.T.af d a) := by
  have hcl : ∀ a : X.T.KK, IsClosed {d : X.P | w' a = w (X.T.af d a)} := fun a =>
    ⟨by
      have e : {d : X.P | w' a = w (X.T.af d a)}ᶜ = (fun d => X.T.af d a) ⁻¹' {b | w' a = w b}ᶜ := rfl
      rw [e]
      exact isLocallyConstant_orbit_map₃ X.T.lin a _⟩
  obtain ⟨d, -, hd⟩ := isCompact_univ.inter_iInter_nonempty
    (fun a : X.T.KK => {d : X.P | w' a = w (X.T.af d a)}) hcl (fun A => by
    let O : OpenSubgroup X.P :=
      { carrier := {d | ∀ a ∈ A, X.T.af d a = a}
        mul_mem' := fun {d e} hd he a ha => by rw [map_mul, RingAut.mul_apply, he a ha, hd a ha]
        one_mem' := fun a _ => by rw [map_one]; rfl
        inv_mem' := fun {d} hd a ha => by
          have := congrArg (X.T.af d⁻¹) (hd a ha)
          rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
          exact this.symm
        isOpen' := by
          have e : {d : X.P | ∀ a ∈ A, X.T.af d a = a} = ⋂ a ∈ A, {d | X.T.af d a = a} := by
            ext d
            simp
          rw [e]
          exact isOpen_biInter_finset fun a _ => X.T.lin.2 a }
    obtain ⟨d, hd⟩ := conjugate_on_layer_of_values_agree X nv nv' vg vg' hL O
    exact ⟨d, trivial, Set.mem_iInter₂.2 fun a ha => hd a ((T.B.mem_fixedField_iff_forall_action X.T.lin _ a).2 fun e he => he a ha)⟩)
  exact ⟨d, fun a => Set.mem_iInter.1 hd a⟩

theorem surfaceTower_coordinate_transcendental : Transcendental (Qb p) X.x := by
  intro hy
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) X.x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hy.isIntegral))
  have := X.gd.2.2.1
  rw [← hc, Derivation.map_algebraMap] at this
  exact zero_ne_one this
end

def inertiaFieldSmoothClause : Prop := ForallSurfaceTower fun p _ X => ∀ w y, LiesOverDiscBoundary p w y → ∀ I : Subgroup X.P, (I : Set X.P) = X.TowerInertiaSet w →
  ∃ s ∈ fx (Qb p) X.T.af ⊤, F.IsSmoothWithCoordinate w X.D (fx _ X.T.af I) s

theorem inertiaFieldSmooth_of_clause (h4 : H4) (hs : inertiaFieldSmoothClause) : InertiaFieldSmooth := by
  intro p _ X w y g
  have vg := hasValueOfConstant_tower X g
  refine ⟨valueInertiaSubgroup X g.1 vg, rfl, isClosed_inertia₂ X w, inertia_isProP X g.1 vg,
    fun d hd a => inertia_preserves_val g.1 vg _ (X.T.lin.1 d) hd a, fun w' hL nv' => ?_, hs p X w y g _ rfl⟩
  have hx : X.x ∈ fx (Qb p) X.T.af ⊤ := X.gd.2.2.2.1.1.1
  obtain ⟨a, b, g2⟩ := (fixedField_property_of_transcendental X h4 ⊤ hx (surfaceTower_coordinate_transcendental X)).2.1 w y g
  have g' : LiesOverDiscBoundary p w' (a • X.x - algebraMap _ _ b) := ⟨nv', fun c => by
    rw [hL _ (sub_mem (sub_mem (IntermediateField.smul_mem _ hx) (IntermediateField.algebraMap_mem _ b))
      (IntermediateField.algebraMap_mem _ c)), g2.2 c]⟩
  exact conjugate_of_values_agree X g.1 nv' vg (hasValueOfConstant_tower X g') hL
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
