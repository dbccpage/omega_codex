import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.BilinearPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.HomomorphismSpace

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem norm_zC_le_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ‖zC p x‖ ≤ 1 := by
  change ‖algebraMap ℚ_[p] ℂ_[p] x‖ ≤ 1
  rw [norm_algebraMap']
  exact x.2
theorem nonempty_basis_fin_of_finrank_eq {C U : Type} [Field C] [AddCommGroup U] [Module C U] [FiniteDimensional C U] (K : Submodule C U) {g : ℕ} (h : Module.finrank C K = g) : Nonempty (Module.Basis (Fin g) C K) :=
  ⟨Module.finBasisOfFinrankEq _ _ h⟩
theorem homomorphism_dimension_count_of_reciprocity (w0 : W0) (km : KummerCocyclesFixedFields) (hc : CornerRules) (hv : CornerIsLogarithmicForm) (hz : ReciprocityStatement) (pg : BoundaryPlaceGenerators) (ld : LogarithmicFormsExist) (ln : IsotropicSubspaceStatement) : FV := by
  intro p _ X hp t B M g tM nB gn h
  obtain ⟨n, V, s, x, rp, cg, xM, sur, bd⟩ := pg p X hp t B M g tM nB gn h
  obtain ⟨G, lg, sp⟩ := ld p X hp t B M g tM nB gn h n V rp
  have ht := h.1
  have hB := h.2.1
  have Jt : X.PointwiseFixingSubgroup M ≤ X.PointwiseFixingSubgroup {t} := Fx_le_Fx_of_subset (by simpa)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    obtain ⟨b, hb⟩ := nB
    obtain ⟨W, y⟩ := (((w0.ev p X hp).2 t ht).2.1 b).1
    obtain ⟨i, -⟩ := rp.2 W _ _ (.inl ⟨PP_mono (by simpa) y, rfl, rfl⟩)
    exact Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  have res (l) (hl : l ∈ unipotentHomSpace h) (F η) (hF : ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) F) (h0 : 0 ≤ η) (nm : PlaceFunctionBoundCondition t B (X.ev · F) η) (e : ∀ W ∈ X.PP t Bᶜ, cr X t 1 l W = X.ev W F) : ‖l ∘ s‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
    obtain ⟨k, a, H, h1, h2, h3⟩ := hv p X hp t B _ l hl Jt nB
    obtain ⟨w, w', pm⟩ := rp.1 i
    obtain ⟨r, rfl, rr⟩ := (km p X hp).1 w
    have rM : r 0 ≠ 0 ∧ r 0 ∈ M := by
      rcases pm with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ <;> rw [e]
      · exact ⟨sub_ne_zero.2 fun e => ht (e ▸ isAlgebraic_algebraMap _), sub_mem tM (M.algebraMap_mem _)⟩
      · exact ⟨inv_ne_zero fun e => ht (e ▸ isAlgebraic_zero), inv_mem tM⟩
    obtain ⟨y, hy, -⟩ := ((km p X hp).2.1 r rM.1 rr (s i) (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (cg i).1 _ rM.2, fun a => mem_Fx_iff_forall_apply_eq.1 (cg i).1 _ (M.algebraMap_mem _)⟩)).1
    rw [Function.comp, h3 _ r w' pm rr _ (cg i).1 y (cg i).2.1 hy, residues_eq_of_values_eq w0.ev hp ht hB h1 hF (fun W v => (h2 W v).symm.trans (e W v)) pm, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_zC_le_one y)).trans ?_
    simpa using norm_residue_le_of_nm w0 hp ht hB nB hF h0 nm pm
  let Φ := cornerLinearMap hc hp h
  let P : unipotentHomSpace h →ₗ[ℂ_[p]] (Ix g → ℂ_[p]) := LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _
  let P' : unipotentHomSpace h →ₗ[ℂ_[p]] (Fin m → ℂ_[p]) := LinearMap.funLeft _ _ (s ∘ Fin.succ) ∘ₗ Submodule.subtype _
  have kr {l : unipotentHomSpace h} : Φ l = 0 ↔ ∀ W ∈ X.PP t Bᶜ, cr X t 1 l W = 0 := ⟨fun e W v => congrFun e ⟨W, v⟩, fun e => funext fun W => e W W.2⟩
  have k0 (l : unipotentHomSpace h) (e : Φ l = 0) : l.1 ∘ s = 0 := norm_le_zero_iff.1 (res l l.2 0 0 ⟨by simp, by simp, by simp⟩ le_rfl
    (fun W v => nB.imp fun b hb => ⟨hb, by simp [place_ev_zero v.1]⟩) fun W v => by simp [kr.1 e W v, place_ev_zero v.1])
  have rcp (l' : unipotentHomSpace h) (η) (nm : PlaceFunctionBoundCondition t B (cr X t 1 l') η) : ∀ a ∈ (LinearMap.ker Φ).map P, ‖a‖ ≤ 1 → ‖sy a (P l')‖ ≤ p ^ 8 * η := by
    rintro _ ⟨l, e, rfl⟩ n1
    obtain ⟨c, c1, c2⟩ := (bd l' l'.2).2.2 l l.2 (k0 l e)
    have := hz p X hp t B M l l' c η _ V s tM nB c1 (fun a y => ((bd l l.2).2.1 a y).trans (max_le n1 (by simp [k0 l e]))) (kr.1 e) nm (fun i => ⟨cg i, rp.1 i⟩) rp.2
    rwa [eq_neg_of_add_eq_zero_left c2, norm_neg] at this
  have iso : ∀ a ∈ (LinearMap.ker Φ).map P, ∀ b ∈ (LinearMap.ker Φ).map P, sy a b = 0 := by
    rintro a ha _ ⟨l, e, rfl⟩
    obtain ⟨u, u0, u1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (‖a‖ + 1)⁻¹) (by positivity)
    have := rcp l 0 (fun W v => nB.imp fun b hb => ⟨hb, by simp [kr.1 e W v]⟩) _ (Submodule.smul_mem _ u ha) (by
      rw [← one_div, lt_div_iff₀ (by positivity)] at u1
      rw [norm_smul]; nlinarith)
    rw [mul_zero, norm_le_zero_iff, ← symplecticPairingForm_apply, map_smul, LinearMap.smul_apply] at this
    exact (smul_eq_zero.1 this).resolve_left (norm_pos_iff.1 u0)
  obtain ⟨l1, l2⟩ := ln _ g _ iso
  let T : Submodule ℂ_[p] (X.PP t Bᶜ → ℂ_[p]) := Submodule.span _ (Set.range fun i W => X.ev W (G i))
  have mT (F) (hF : ChartFunctionCondition t B (X.PointwiseFixingSubgroup M) F) : (fun W : X.PP t Bᶜ => (X.ev W F : ℂ_[p])) ∈ T := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp F hF)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => a i, funext fun W => ?_⟩
    simp only [Algebra.smul_def (a _), ← c_eq_algebraMap₂]
    rw [place_ev_sum W.2.1 _ _ fun i _ => mul_mem (c_mem_valuationSubring W.2.1 _) ((lg i).2.1 W W.2), coe_Qb_eq_algebraMap, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [place_ev_c_mul W.2.1 _ ((lg i).2.1 W W.2), map_mul]; rfl
  have : FiniteDimensional ℂ_[p] T := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  obtain ⟨dK, on⟩ := finrank_eq_and_range_eq_of_count P P' Φ T (g := g) (m := m) (by simp) (by simp) ((finrank_range_le_card _).trans (by simp)) (fun ⟨α, r⟩ => by
    obtain ⟨l, a, b, c⟩ := sur α (Fin.cons (-∑ i, r i) r) (by simp [Fin.sum_univ_succ])
    exact ⟨⟨l, a⟩, Prod.ext b (funext fun i => congrFun c i.succ)⟩) (by
    rintro _ ⟨l, rfl⟩
    obtain ⟨k, a, H, h1, h2, -⟩ := hv p X hp t B _ l l.2 Jt nB
    convert T.sum_mem (t := Finset.univ) fun i _ => T.smul_mem (a i) (mT _ (h1 i)) using 1
    exact funext fun W => (h2 W W.2).trans (by simp)) (fun l e => funext fun i => congrFun (k0 l e) i.succ) l1
  refine ⟨fun F η hF nm => ?_, ?_⟩
  · have h0 : 0 ≤ η := by
      obtain ⟨z, y⟩ := hB.infinite_compl.nonempty
      obtain ⟨W, v⟩ := (((w0.ev p X hp).2 t ht).2.1 z).1
      obtain ⟨b, -, q⟩ := nm W (PP_mono (by simpa using y) v)
      exact le_trans (by positivity) q
    obtain ⟨l', e⟩ : _ ∈ LinearMap.range Φ := on ▸ mT F hF
    have e' (W) (v : W ∈ X.PP t Bᶜ) : cr X t 1 l' W = X.ev W F := congrFun e ⟨W, v⟩
    obtain ⟨_, ⟨l, k, rfl⟩, q⟩ := l2 dK _ _ (rcp l' η fun W v => by rw [e' W v]; exact nm W v)
    have e2 (W) (v : W ∈ X.PP t Bᶜ) : cr X t 1 (l' - l).1 W = X.ev W F := (congrFun (show Φ (l' - l) = Φ l' by rw [map_sub, show Φ l = 0 from k, sub_zero]) ⟨W, v⟩).trans (e' W v)
    have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    refine ⟨(l' - l).1, (l' - l).2, fun a y => ((bd _ (l' - l).2).2.1 a y).trans (max_le (le_trans q ?_) ((res _ (l' - l).2 F η hF h0 nm e2).trans ?_)), e2⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p1 (by norm_num)) h0
    · exact le_mul_of_one_le_left h0 (one_le_pow₀ p1)
  · obtain ⟨b⟩ := nonempty_basis_fin_of_finrank_eq _ dK
    choose e e1 e2 using fun i => (b i).2
    have z (a : Fin g → ℂ_[p]) : Φ (∑ i, a i • e i) = 0 := (LinearMap.ker Φ).sum_mem fun i _ => Submodule.smul_mem _ _ (e1 i)
    have ap (a : Fin g → ℂ_[p]) (y) : (∑ i, a i • e i).1 y = ∑ i, a i * (e i).1 y := by simp
    refine ⟨fun i => e i, .of_comp (LinearMap.funLeft _ _ fun i => (⟨x i, xM i⟩ : X.PointwiseFixingSubgroup M)) ?_, fun l => ⟨fun ⟨a, k⟩ => ?_, fun ⟨a, k⟩ => ?_⟩⟩
    · have := b.linearIndependent.map' _ (Submodule.ker_subtype _)
      rwa [show ((LinearMap.ker Φ).map P).subtype ∘ b = fun i => P (e i) from (funext e2).symm] at this
    · have k' : Φ ⟨l, a⟩ = 0 := kr.2 k
      refine ⟨b.repr ⟨_, _, k', rfl⟩, fun y hy => ?_⟩
      have q := congrArg Subtype.val (b.sum_repr ⟨_, _, k', rfl⟩)
      generalize b.repr _ = u at q ⊢
      have q1 : P (⟨l, a⟩ - ∑ i, u i • e i) = 0 := by simp only [map_sub, map_sum, map_smul, e2]; rw [sub_eq_zero, eq_comm]; simpa using q
      have := (bd _ (⟨l, a⟩ - ∑ i, u i • e i : unipotentHomSpace h).2).2.1 y hy
      rw [k0 _ (by rw [map_sub, k', z, sub_zero]), show (⟨l, a⟩ - ∑ i, u i • e i : unipotentHomSpace h).1 ∘ x = 0 from q1, norm_zero, norm_zero, max_self, norm_le_zero_iff] at this
      rw [← ap]
      exact sub_eq_zero.1 this
    · simp only [← ap] at k
      exact ⟨homomorphismSpace_congr_of_rc h (∑ i, a i • e i).2 k, fun W v => (homomorphismSpace_cr_of_rc hc hp h k v).trans (kr.1 (z a) W v)⟩
theorem lp_fv' : W0 → KummerCocyclesFixedFields → InertiaGeneration → CornerRules → CornerIsLogarithmicForm → ReciprocityStatement → BoundaryPlaceGenerators → LogarithmicFormsExist → IsotropicSubspaceStatement → FV := fun w k _ => homomorphism_dimension_count_of_reciprocity w k
end ProPGrothendieck.PadicSimpsonCocycles
