import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.LeastOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.GenericDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem finsum_indicator_one_eq_ncard {A : Type} {S : Set A} [DecidablePred (· ∈ S)] (hS : S.Finite) : (Function.support fun a => if a ∈ S then (1 : ℤ) else 0).Finite ∧ ∑ᶠ a, (if a ∈ S then (1 : ℤ) else 0) = S.ncard := by
  have h : (Function.support fun a => if a ∈ S then (1 : ℤ) else 0) ⊆ hS.toFinset := fun a ha => by simpa using ha
  refine ⟨hS.toFinset.finite_toSet.subset h, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h, Finset.sum_congr rfl fun a ha => if_pos (hS.mem_toFinset.1 ha), Set.ncard_eq_toFinset_card S hS]
  simp
theorem ncard_sigma_fiber_eq_ncard_index {J V : Type} {P : V → Type} [Finite J] (z : J → Σ v, P v) (hz : z.Injective) (v : V) (T : J → Prop) :
    {p : P v | ∃ j, z j = ⟨v, p⟩ ∧ T j}.Finite ∧ {p : P v | ∃ j, z j = ⟨v, p⟩ ∧ T j}.ncard = {j | (z j).1 = v ∧ T j}.ncard := by
  have e : Sigma.mk v '' {p : P v | ∃ j, z j = ⟨v, p⟩ ∧ T j} = z '' {j | (z j).1 = v ∧ T j} := by
    ext w; constructor
    · rintro ⟨p, ⟨j, h1, h2⟩, rfl⟩
      exact ⟨j, ⟨by rw [h1], h2⟩, h1⟩
    · rintro ⟨j, ⟨rfl, h2⟩, rfl⟩
      exact ⟨(z j).2, ⟨j, rfl, h2⟩, rfl⟩
  refine ⟨Set.Finite.of_finite_image (by rw [e]; exact (Set.toFinite _).image _) sigma_mk_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ (sigma_mk_injective (i := v)), e, Set.ncard_image_of_injective _ hz]
theorem ncard_points_on_vertex_eq_dp {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : NodalCurve k} {f : X.Fn} {n : ℕ} {z : Fin n → X.Pt} (h : NodalCurve.HasSimpleOrdinaryZeros f z) {v : X.V} (hv : X.G.GraphVertexCondition v) :
    ({j | (z j).1 = v}.ncard : ℤ) = X.G.dp v := by
  obtain ⟨P0⟩ := exists_place (k := k) (F := (X.C v).F)
  have h1 := ((rr (k := k) (F := (X.C v).F) 0).2.2.2 _ (h.2.2 ⟨v, P0⟩ hv).1).2
  obtain ⟨a1, a2⟩ := ncard_sigma_fiber_eq_ncard_index z h.1 v fun _ => True
  obtain ⟨b1, b2⟩ := ncard_sigma_fiber_eq_ncard_index X.nd X.inj v fun η => ¬ X.G.Br η
  have h2 : ∀ P : (X.C v).FunctionFieldPlace, formOrder₂ P (f v) = (if P ∈ {p | ∃ j, z j = ⟨v, p⟩ ∧ True} then (1 : ℤ) else 0) - if P ∈ {p | ∃ η, X.nd η = ⟨v, p⟩ ∧ ¬ X.G.Br η} then (1 : ℤ) else 0 := fun P => by
    rw [(h.2.2 ⟨v, P⟩ hv).2]
    simp only [Set.mem_ofPred_eq, and_true, Set.mem_range]
    split_ifs with c1 c2 <;> try rfl
    obtain ⟨j, hj⟩ := c1
    obtain ⟨η, hη, -⟩ := c2
    exact absurd ⟨η, hη.trans hj.symm⟩ (h.2.1 j).2.1
  replace h1 := (((finsum_congr h2).trans (finsum_sub_distrib (finsum_indicator_one_eq_ncard a1).1 (finsum_indicator_one_eq_ncard b1).1)).trans (congrArg₂ _ (finsum_indicator_one_eq_ncard a1).2 (finsum_indicator_one_eq_ncard b1).2)).symm.trans h1
  rw [a2, b2] at h1
  simp only [and_true] at h1
  show _ = 2 * (gen k (X.C v).F : ℤ) - 2 + {η | (X.nd η).1 = v ∧ ¬ X.G.Br η}.ncard
  omega
theorem exists_span_pair_of_finrank_le_two {k F J : Type} [Field k] [AddCommGroup F] [Module k F] [Finite J] (w : J → F) {f : F} (hf : f ∈ Submodule.span k (Set.range w)) (h0 : f ≠ 0)
    (h : Module.finrank k (Submodule.span k (Set.range w)) ≤ 2) : ∃ g, (g = 0 ∨ g ∈ Set.range w) ∧ ∀ i, ∃ a b : k, a • f + b • g = w i := by
  by_cases c : ∀ i, ∃ a : k, a • f = w i
  · exact ⟨0, Or.inl rfl, fun i => (c i).imp fun a ha => ⟨0, by simpa using ha⟩⟩
  push Not at c
  obtain ⟨i, hi⟩ := c
  have li : LinearIndependent k ![f, w i] := (LinearIndependent.pair_iff' h0).2 hi
  have := FiniteDimensional.span_of_finite k (Set.finite_range w)
  have e : Submodule.span k (Set.range ![f, w i]) = Submodule.span k (Set.range w) := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (by
    rintro _ ⟨t, rfl⟩
    fin_cases t
    exacts [hf, Submodule.subset_span ⟨i, rfl⟩])) (by rw [finrank_span_eq_card li]; exact h)
  refine ⟨w i, Or.inr ⟨i, rfl⟩, fun t => Submodule.mem_span_pair.1 ?_⟩
  rw [← Matrix.range_cons_cons_empty f (w i) ![], e]
  exact Submodule.subset_span ⟨t, rfl⟩
theorem nodalLimitStatement_of_lagrangian_pencil : LagrangianStatement → PencilStatement → MultiplicityFromSet → NodalLimitStatement := by
  intro hL hP hM k _ _ _ X h ω cn cq h2 bs v hv
  obtain ⟨N, h0, hN⟩ := hP k X h ω cn cq h2 bs (fun j => Pi.basisFun k _ (Sum.inl j)) ∅ ((Pi.basisFun k (Ix h)).linearIndependent.comp _ Sum.inl_injective) Set.finite_empty
  obtain ⟨b, hb⟩ := exists_sy_ne_zero_on_finset N h0
  obtain ⟨N', h0', hN'⟩ := hN b hb
  obtain ⟨a, ha⟩ := exists_sy_ne_zero_on_finset N' h0'
  obtain ⟨t, n, z, gf, -⟩ := (hN' a ha).exists
  obtain ⟨c, gf⟩ : ∃ c : Fin h → k, NodalCurve.HasSimpleOrdinaryZeros (∑ j, c j • ω j) z := ⟨_, gf⟩
  have hW : ∑ j, c j • ω j ∈ X.W := (mem_sections_iff_exists_basis_sum bs _).2 ⟨c, rfl⟩
  have lg := (hL k X h ω cn cq h2 bs _ hW n z gf).2
  have lv : X.G.GraphVertexCondition v := by
    by_contra hn
    simp only [GenusWeightedGraph.GraphVertexCondition, not_or, not_exists] at hn
    have e : {η | X.G.s η = v ∧ ¬ X.G.Br η} = ∅ := Set.eq_empty_of_forall_notMem hn.2
    rw [GenusWeightedGraph.dp, e, Set.ncard_empty] at hv
    have := hn.1
    omega
  have cnt := ncard_points_on_vertex_eq_dp gf lv
  obtain ⟨j0, rfl⟩ : {j | (z j).1 = v}.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  by_contra hr
  obtain ⟨g, hg, hw⟩ := exists_span_pair_of_finrank_le_two (k := k) (ω · (z j0).1) (f := (∑ j, c j • ω j) (z j0).1) ((Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, by simp [Finset.sum_apply]⟩) (gf.2.2 _ lv).1 (by omega)
  obtain ⟨g', hg', rfl⟩ : ∃ g' ∈ X.W, g' (z j0).1 = g := by
    rcases hg with rfl | ⟨i, rfl⟩
    exacts [⟨0, (mem_sections_iff_exists_basis_sum bs _).2 ⟨0, by simp⟩, rfl⟩, ⟨_, mem_W_of_bs bs i, rfl⟩]
  choose α β hw using hw
  have key : ∀ j, (z j).1 = (z j0).1 → (fun i => NodalCurve.ev (ω i) (z j)) = NodalCurve.ev g' (z j) • β := fun j hj => funext fun i => by
    obtain ⟨-, n1, n2⟩ := gf.2.1 j
    rw [NodalCurve.lo, if_neg n1, add_zero] at n2
    have reg : ∀ u ∈ X.W, u (z j).1 ∈ (z j).2.1 := fun u hu => by
      rcases hu.1 (z j) with e | e
      · rw [e]; exact zero_mem _
      · rw [NodalCurve.lo, if_neg n1, add_zero, ordw_eq_ord_of_ordw_one_eq_zero n2] at e
        exact (mem_iff_ord _ _).2 e
    obtain ⟨f0, f1⟩ := gf.2.2 (z j) (gf.2.1 j).1
    rw [if_pos ⟨j, rfl⟩] at f1
    have e := hw i
    rw [← hj] at e
    rw [NodalCurve.ev, ← e, place_ev_add₂ _ (smul_mem_place _ _ (reg _ hW)) (smul_mem_place _ _ (reg _ hg')), place_ev_smul _ _ (reg _ hW), place_ev_smul _ _ (reg _ hg'), (eval_eq_zero_iff_ordw_ne_zero n2 f0).2 (by omega)]
    simp [NodalCurve.ev, mul_comm]
  have e0 : NodalCurve.ev g' (z j0) ≠ 0 := fun e => lg.1 j0 (by show (fun i => _) = _; rw [key j0 rfl, e, zero_smul])
  have := le_trans' ((hM k _ n _ lg).1 j0) (Set.ncard_le_ncard (s := {j | (z j).1 = (z j0).1}) (fun j hj => ⟨NodalCurve.ev g' (z j) / NodalCurve.ev g' (z j0), by
    show (fun i => _) = _ • fun i => _
    rw [key j hj, key j0 rfl, smul_smul, div_mul_cancel₀ _ e0]⟩))
  omega
end ProPGrothendieck.NodalCurveReduction
