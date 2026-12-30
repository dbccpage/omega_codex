import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Determinant

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem per_fin {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (X : NodalCurve k) (B : Finset k) :
    {z : X.Pt | ¬ CoordinatisedFunctionField.LiesOutside z.2 B}.Finite := by
  refine (Set.finite_iUnion fun v : X.V => (((finite_places_over_point (M := X.C v) none).union
    (B.finite_toSet.biUnion fun b _ => finite_places_over_point (M := X.C v) (some b))).image (Sigma.mk v))).subset ?_
  rintro ⟨v, P⟩ hz
  refine Set.mem_iUnion.2 ⟨v, P, ?_, rfl⟩
  by_cases hx : (X.C v).x ∈ P.1
  · refine Or.inr (Set.mem_biUnion (x := CoordinatisedFunctionField.ev P (X.C v).x) ?_ ((xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨hx, rfl⟩))
    by_contra hb
    exact hz ⟨hx, hb⟩
  · exact Or.inl ((xp_eq_none_iff_x_not_mem P).2 hx)

theorem per_of_nrm_gen : FunctionAndNormValues₂ → DualisingSheafSections → PeriodStatement := by
  intro _ _ p h C _ _ _ _ _ _ C₀ _ _ _ j X B y Φ c ω hP hA hω
  have hW : ∀ a : Fin h → C₀, ∑ l, a l • ω l ∈ X.W := fun a => by
    rw [← hω.2]
    exact (Submodule.mem_span_range_iff_exists_fun C₀).2 ⟨a, rfl⟩
  have hW1 : ∀ l, ω l ∈ X.W := fun l => by
    rw [← hω.2]
    exact Submodule.subset_span ⟨l, rfl⟩
  have hev : ∀ (a : Fin h → C₀) (z : X.Pt), CoordinatisedFunctionField.LiesOutside z.2 B →
      j (NodalCurve.ev (∑ l, a l • ω l) z) = ∑ l, j (a l) * j (NodalCurve.ev (ω l) z) := fun a z hz => by
    have := place_ev_sum_smul z.2 a fun l => (mem_place_and_dx_mem_of_mem_W hA hz (hW1 l)).1
    unfold NodalCurve.ev
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [this, map_sum]
    simp only [map_mul]
  have h1 : ∀ α, ∃ b : Fin h → C, ∀ z : X.Pt, CoordinatisedFunctionField.LiesOutside z.2 B → sy (y z) α = ∑ l, b l * j (NodalCurve.ev (ω l) z) := fun α => by
    obtain ⟨n, a, f, hf, e⟩ := hP.ht α
    have : ∀ m, ∃ g : Fin h → C₀, ∑ l, g l • ω l = f m := fun m =>
      (Submodule.mem_span_range_iff_exists_fun C₀).1 (by have := hf m; rwa [← hω.2] at this)
    choose g hg using this
    refine ⟨fun l => ∑ m, a m * j (g m l), fun z hz => ?_⟩
    rw [e z hz]
    simp only [← hg, hev _ z hz, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  choose b hb using h1
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin h → Ix h → C, ∀ z : X.Pt, CoordinatisedFunctionField.LiesOutside z.2 B → y z = cb γ fun l => j (NodalCurve.ev (ω l) z) := by
    refine ⟨fun l => Sum.elim (fun i => b (Pi.single (.inr i) 1) l) fun i => -b (Pi.single (.inl i) 1) l, fun z hz => funext fun i => ?_⟩
    cases i with
    | inl i =>
      have := hb (Pi.single (.inr i) 1) z hz
      simpa [sy, cb, Pi.single_apply, mul_comm] using this
    | inr i =>
      have := congrArg Neg.neg (hb (Pi.single (.inl i) 1) z hz)
      simpa [sy, cb, Pi.single_apply, mul_comm] using this
  refine ⟨γ, hγ, fun a α => ⟨fun hF => ?_, fun e => ⟨hW a, fun z hz => ?_⟩⟩⟩
  · obtain ⟨z, hd⟩ := exists_det_ne_zero_of_separating (fun (z : {z : X.Pt // CoordinatisedFunctionField.LiesOutside z.2 B}) l => NodalCurve.ev (ω l) z.1) fun a ha =>
      eq_zero_of_sum_mul_ev_eq_zero_off_finite hω.1 (per_fin X B) a fun z hz => ha ⟨z, not_not.1 hz⟩
    have hd' := (map_ne_zero j).2 hd
    rw [RingHom.map_det] at hd'
    have := Matrix.eq_zero_of_mulVec_eq_zero hd' (v := fun l => sy (γ l) α - j (a l)) (funext fun m => by
      have e := hF.2 _ (z m).2
      rw [hγ _ (z m).2, sy_cb_eq_sum_sy_mul, hev _ _ (z m).2, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      exact Eq.trans (Finset.sum_congr rfl fun l _ => by ring) e)
    exact fun l => sub_eq_zero.1 (congrFun this l)
  · rw [hγ z hz, sy_cb_eq_sum_sy_mul, hev a z hz]
    simp only [e]
end ProPGrothendieck.NodalCurveReduction
