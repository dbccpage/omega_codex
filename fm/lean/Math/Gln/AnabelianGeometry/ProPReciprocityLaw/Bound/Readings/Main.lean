import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Readings.Descent
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Readings.Transfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Fintype Matrix
open scoped Classical NNReal Kronecker

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Readings

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E MumfordTateTateForms.LG
open MumfordTateTateForms.N (mx)

variable {K₀ K : IntermediateField ℚ ℂ} [NumberField K] {n g l k δ p : ℕ} [Fact p.Prime]
  {Φ : Raw K₀ n g} {A : Arith} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}

theorem eq_of_functionMatrix_ne_zero₂ {R I J : Type} [CommRing R] [DecidableEq J] {e : I → J} {y : J} {x : I}
    (h : mx R e y x ≠ 0) : y = e x :=
  by_contra fun n => h (ite_eq_right n)

theorem graded_turn {π : c.Pt p} {e : BoxSides c.b c.V} {i : Fin n} {Λ : π.Loc} (H : X.Hy π e)
    (ex : Λ.SidesAgreeExceptOrderOne e (· = i)) {u} (hu : Cx.Fam (ι := c.F₁) e u) (θ : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) :
    X.GradedReindexing i ((X.up1 H i Λ).sheetwiseRightProduct θ ((X.up1 H i Λ).bar u)) = π.w.S.cp 1 (Λ.sheetwiseRightProduct θ (Λ.bar u)) := by
  refine Eq.trans ?_ (copy_op_reindex (turn Λ θ) _).symm
  rw [← X.key H ex hu, parameter_eq_omega_turn, X.GradedReindexing, X.GradedReindexing,
    X.grading_reindex_comm (turn (X.up1 H i Λ) θ) (d := fun _ a => a.1.2 i) (.of_forall fun _ _ _ => .rfl)]
  rw [X.reindex_reindex_trans]
  refine Eq.trans ?_ (X.reindex_reindex_trans (μ := (Λ.I c.F₁).mul (X.t₁ e i).ix) (X.eA c.F₁ Λ.B Λ.o (X.t₁ e i))
    (fun j => (turn Λ θ j).prodCongr (.refl _)) _).symm
  rfl

theorem one_of_inOneOrbit [Fact l.Prime] {s : Bse c p} {D : ∀ j, Subgroup (c.X j).G} {ϱ : ℕ}
    {T : Trn s.π s.lam ϱ} {Λ : s.π.Loc} (ex : Λ.SidesAgreeExceptOrderOne s.e (· = s.i))
    (all : ∀ j, Function.Surjective (Λ.sh j)) (deep : ∀ᶠ j in c.UU, c.Q₀ j ^ 10 ≤ s.π.r j)
    (small : SmallCentres Λ) (agree : ConjugatesAgree s.π D) (orbit : InOneOrbit T D) :
    T.One Λ := by
  intro a x x' y y' hx hy
  have H : X.Hy s.π s.e :=
    ⟨localValues_image_condition _ _ (log_le_of_deep deep), fun _ => Cx.Pt.Loc.bar_family_of_whole (log_le_of_deep deep)⟩
  obtain ⟨R, hR, whole⟩ :=
    exists_relation (X.up1 H s.i Λ) (X.up1_ex H ex) all deep small agree orbit a
  let split := X.eA c.F₁ Λ.B Λ.o (X.t₁ s.e s.i)
  have hθ : s.π.w.S.AsymptoticMatrixCondition fun j => mx _ (split j) := .equiv split
  have hB := frameMatrix_property_of_surjective (X.up1 H s.i Λ) deep all
  have word {y y'} (h : T.TwoReadings₂ Λ a y y') :
      Transfer s.π.w (fun j => mx _ (split j)) (frameMatrix (X.up1 H s.i Λ)) R y y' := by
    induction h with
    | atom ρ u hu =>
      refine Transfer.gr hR hθ hB ⟨_, _, graded_turn H ex hu.1 _, graded_turn H ex hu.1 _,
        related_gr hR hB (X.fb _) (fun j y x h => ?_) (whole u hu)⟩
        (FP.class_sheets_index_map_property (ι := Λ.I c.F₁) ρ fun _ x => (x.1.1, x.2.2)) (fun j x => (split j x).1)
        (fun j y x h => congrArg Prod.fst (eq_of_functionMatrix_ne_zero₂ h)) fun j y x h => ?_
      · exact congrArg (fun z => (z.2 s.i : ℕ)) (eq_of_middle_ne_zero _ h).1
      · obtain ⟨e, e'⟩ := eq_of_middle_ne_zero _ h
        exact congrArg (fun z => (equivFin ((c.F₁.mul Λ.a.ix).ι j) z : ℕ))
          (show (y.1.1, y.2.2) = (x.1.1, x.2.2) by rw [e, e'])
    | box r _ _ _ _ _ _ h h' => exact h.box hR hθ hB h' r
  exact ⟨(word hx).dist_eq hR hθ hB (word hy), fun ch short =>
    (word hx).dist_red_eq hR hθ hB (word hy) ch
      (short.mono fun _ h => le_max_of_le_right (h.trans_eq (Nat.cast_pow _ _).symm))⟩

end Readings

theorem readingsAgree : ReadingsAgree := fun _ _ _ _ _ => .of_forall
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ _ _ _ =>
    Readings.one_of_inOneOrbit χ.ex.1 fun j => (χ.ex.2.2.2.2 j).1

end MainClauses.AnabelianReciprocity.ProP.Bound
