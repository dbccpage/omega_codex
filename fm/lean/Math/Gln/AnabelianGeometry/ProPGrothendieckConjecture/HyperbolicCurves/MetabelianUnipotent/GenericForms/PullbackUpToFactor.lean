import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Parts.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Proportionality

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y Y₀ : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {A₀ : Cu X Y₀.Q} {ψ : Y₀.Q →* Y.Q} {τ : X.Au}
theorem weight_sub_of_weight {k : ℕ} {a b : Y.Q → ℂ_[p]} (h : A.HasWeight₂ ⊤ k a) (h' : A.HasWeight₂ ⊤ k b) : A.HasWeight₂ ⊤ k (a - b) :=
  ⟨by simpa [neg_add_eq_sub] using d1_lin (-1) h'.1 h.1, nearOne_mono (nearOne_and h.2 h'.2) fun s o κ g u m => by
    rw [Pi.sub_apply, Pi.sub_apply, o.1 κ g u m, o.2 κ g u m, ← mul_sub]
    exact congrArg _ (map_sub (galoisExtendCompletion _) _ _).symm⟩
theorem continuous_of_proj_eq_comp_pullback (t0 : A₀.IsProPGroupOfCurve₂) (h : A.π = ψ ∘ A₀.π) : Continuous ψ := by
  obtain ⟨M, C, k, g, eJ, id⟩ := t0
  have := g.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  refine (g.2.1.isClosedMap.isQuotientMap g.2.1 g.2.2.1).continuous_iff.2 (continuous_of_continuousAt_one (ψ.comp k) ?_)
  rw [ContinuousAt, map_one]
  refine ((tendsto_nhds_of_tendsto_nhdsWithin (co_tend A.mp ⊤)).comp tι).congr fun u => ?_
  obtain ⟨v, a, b⟩ := id (ι u) (eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩))
  rw [h, show u = v from Subtype.ext (AlgEquiv.ext fun x => (hι u x).symm.trans (a x))] at *
  exact congrArg ψ b.symm
variable (c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃)
include c
theorem near_mul_inv_conj_mem_geometric : HoldsNearIdentity₃ X fun s => s * (τ⁻¹ * s * τ)⁻¹ ∈ A.J := by
  obtain ⟨S, f, k⟩ := gm_mem_of_rc A.mp.rc
  exact ⟨S ∪ τ '' S, f.union (f.image _), fun s m => k _ (mem_fixing_union_iff₂.2 ⟨mul_mem (mem_fixing_union_iff₂.1 m).1 (inv_mem (f3_conj (mem_fixing_union_iff₂.1 m).2)), res_eq_one_iff_fixes_Cs.1 (by simp [res_eq_one_iff_fixes_Cs.2 c])⟩)⟩
variable (cψ : Continuous ψ) (h : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₀.π s))
include cψ h
theorem isWeightPreservingLinear_comp (tg : A.IsProPGroupOfCurve₂) (t0 : A₀.IsProPGroupOfCurve₂) : isWeightPreservingLinear A A₀ (· ∘ ψ) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun k l w => ⟨⟨continuousOn_const, w.1.2.1.comp cψ.continuousOn fun _ _ => trivial, rfl, fun a _ b _ => by simp [trivial_cocycle_map_mul w.1]⟩,
    nearOne_mono (eventually_near_one_conj (nearOne_and w.2 (near_exists_galois_action_top tg)) τ⁻¹) fun s ⟨a, κ, b, _⟩ μ d u _ => ?_⟩⟩
  obtain ⟨g, m, rfl⟩ := (galoisActionAndLayers_holds p X Y.odd _ A₀ t0).1 u
  have := a κ b (ψ (A₀.π g)) trivial
  rw [show X.χ _ = X.χ s by simp, show X.res _ = X.res s by simp [res_eq_one_iff_fixes_Cs.2 c]] at this
  refine Eq.trans (congrArg l ?_) this
  rw [← (d.2 g m).2.2, ← (h g m).2, ← (b.2 _ (h g m).1).2.2, ← (h _ (d.2 g m).1).2]
  congr 1; group
omit cψ in
theorem isClassImageUpToCocycle_of_conj {z : A₀.P} {z' W : A.P} (e : τ • W.1 = z.1) (j : A.AreConjugatePlaces₂ ⊤ z' W) : isClassImageUpToCocycle A₀ A ψ (fun s => A.π (s * (τ⁻¹ * s * τ)⁻¹)) z z' := by
  obtain ⟨γ, ⟨m, -⟩, j⟩ := j
  refine ⟨A.π γ⁻¹, nearOne_mono (near_mul_inv_conj_mem_geometric (A := A) c) fun s o g a g' a' κ b b' k => ?_⟩
  obtain ⟨k1, -, k2⟩ := k.2 _ (inv_mem m)
  rw [← k2, ← (h g a).2, ← A.mp.mul _ k1 _ o, ← A.mp.mul _ (mul_mem k1 o) _ (h g a).1, ← A.mp.mul _ a' _ (inv_mem m)]
  refine k2_pi A (V := W) (mul_mem a' (inv_mem m)) (mul_mem (mul_mem k1 o) (h g a).1) ?_
  rw [show s * γ⁻¹ * s⁻¹ * (s * (τ⁻¹ * s * τ)⁻¹) * (τ⁻¹ * g * τ) = s * γ⁻¹ * τ⁻¹ * s⁻¹ * g * τ by group]
  simp only [mul_smul, e, ← b, inv_smul_smul]
  rw [← e, ← j]
  simp [b']
theorem eventually_formValue_comp_proportional : ∀ᶠ z in A₀.𝓩, ∃ W : A.P, τ • W.1 = z.1 ∧ ∀ l l', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l' → A₀.bz 1 (l ∘ ψ) z * A.bz 1 l' W = A₀.bz 1 (l' ∘ ψ) z * A.bz 1 l W := by
  have hp := Y.odd
  have ht := hf2_tr τ A.mp.rc.1
  obtain ⟨B, n, -, r⟩ := exists_Rc_change_of_parameter hp A₀.mp.rc.1 ht A₀.mp.rc.2.1
  refine eventually_comap.2 (((eventually_places_over_mem_compl hp ht A₀.mp.rc.1 A.mp.rc.2.1).and (eventually_places_over_mem_compl hp ht A₀.mp.rc.1 (r _ _ _ A₀.mp.rc).2.1)).mono fun _ k z e => ?_)
  have w := smul_mem_placesOver_of_res_mem τ⁻¹ (k.1 z ⟨z.2.1, z.2.2.1, e⟩) (Z' := A.Bᶜ) (by simp [res_eq_one_iff_fixes_Cs.2 c])
  rw [show τ⁻¹ (τ A.t) = A.t from τ.symm_apply_apply _] at w
  have q : ∀ {l}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (IsUnramifiedContinuousRep X A₀.t A₀.B (co_sub A₀.mp ⊤) fun s => !![1, ((l ∘ ψ) ∘ A₀.π) s; 0, 1]) ∧ A.bz 1 l ⟨_, w⟩ = cr X (τ A.t) 1 ((l ∘ ψ) ∘ A₀.π) z := fun {l} o => by
    refine ⟨affine_matrix_cocycle_comp_openSubgroup A₀.mp ⊤ (ψ := 1) ⟨continuousOn_const, o.2.1.comp cψ.continuousOn fun _ _ => trivial, rfl, fun a _ b _ => by simp [trivial_cocycle_map_mul o]⟩, ?_⟩
    have := (fieldNaturality_holds p X hp _ _ _ _ _ (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ o) _ w).2.1 τ
    simp only [chi_eq_one_of_mem_Fx_Cs c, res_eq_one_iff_fixes_Cs.2 c, one_smul, Units.val_one, map_one, matrix_map_one_smul_galois, smul_inv_smul] at this
    exact (congrFun (congrFun this 0) 1).symm.trans (cr_congr_germ (ψ := 1) (c := fun g => l (A.π (τ⁻¹ * g * τ))) (gm_of_rc_of_forall_mem A₀.mp.rc fun g m => ⟨rfl, congrArg l (h g m).2⟩))
  refine ⟨⟨_, w⟩, smul_inv_smul _ _, fun l l' o o' => ?_⟩
  rw [(q o).2, (q o').2]
  exact forms_proportional_two_parameters hp (q o).1 (q o').1 (r _ _ _ (q o).1) (r _ _ _ (q o').1) (fun _ m => A₀.mp.ft m.1) (fun s m => mem_Fx_singleton_iff.2
    (τ.symm_apply_eq.1 (mem_Fx_singleton_iff.1 (A.mp.ft (h s m.1).1)))) A₀.mp.ne n z z.2 (k.2 z ⟨z.2.1, z.2.2.1, e⟩)
end
theorem geometricMapLineCondition_of_linkedClassLine (lg : linkedClassLineCondition) : GeometricMapLineCondition := by
  rintro p _ Y St O h x sy ch X A tg nc rfl Y₀ S₀ A₀ u t0 n0 nh h6 uq nb ψ A₁ θ ρ ⟨-, -, cJ, cπ⟩ im hρ ⟨l₀, z₀, nz⟩
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  have c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ θ.commutes a
  have hτ : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₀.π s) := fun s m => by
    obtain ⟨s', a, b, d⟩ := im s (cJ ▸ m)
    rw [show τ⁻¹ * s * τ = s' from AlgEquiv.ext fun z => τ.symm_apply_eq.2 (b z), d, cπ]
    exact ⟨a, rfl⟩
  have cψ := continuous_of_proj_eq_comp_pullback t0 cπ
  have M := isWeightPreservingLinear_comp c cψ hτ tg t0
  have U := isWeightPreservingLinear_of_isInjectiveLinearOnHoms tg uq
  obtain ⟨n, l, g, -, sp, hl, -, dc⟩ := exists_coeffs_formValue_weightPreserving A tg
  obtain ⟨L, m, V, G, a1, a2, a3, a4, a5, a6, a7, a8⟩ := lg p Y St _ h x sy ch X A tg nc rfl Y₀ S₀ A₀ u t0 n0 nh h6 uq nb _
    ((eventually_formValue_comp_proportional c cψ hτ).and (eventually_all.2 fun i => hρ _ (hl i).1.1)) ψ (fun s => A.π (s * (τ⁻¹ * s * τ)⁻¹)) ⟨cψ, M.2 1, (near_mul_inv_conj_mem_geometric (A := A) c).imp fun S o => ⟨o.1, fun s a t b κ k => by
      rw [← (k.2 _ (o.2 t b)).2.2, ← A.mp.mul _ (k.2 _ (o.2 t b)).1 _ (o.2 s a)]
      congr 1; group⟩⟩
  refine ⟨L, m, V, G, a1, a2, a3, a4, a5, a6, a7, fun z j b d q => ?_⟩
  obtain ⟨k, r⟩ := a8 z j b d q
  refine (Fin.exists_fin_two.1 k).elim (fun ⟨⟨⟨W, e, w⟩, y⟩, k⟩ => r (by_contra fun o => nz (funext fun W => ?_)) (isClassImageUpToCocycle_of_conj c hτ e (nh _ _ fun H s o => ?_))) (·.2)
  · obtain ⟨b, e⟩ := dc l₀ z₀
    rw [e Y₀ A₀ (fun c => u c - c ∘ ψ) t0 ⟨fun c z a m z' => funext fun q => by simp [U.1 c z a m z']; ring, fun k c w => weight_sub_of_weight (U.2 k c w) (M.2 k c w)⟩]
    exact Finset.sum_eq_zero fun i _ => by rw [not_not.1 fun q => o ⟨_, (hl i).1, q⟩]; simp
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 s)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((six_le_card_forms_and_basePointFree sy tg nc h6 sp).2.2 (V (j 0)))
  obtain ⟨w1, w2⟩ := wv_sum_and_bz_sum_eq_ev_sum hl a
  have n1 := mt (k _ (hl i).1.1).1 (by rw [(hl i).2.2]; exact (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 hi)
  have n2 := (k _ w1.1).2 (by rw [w2, o]; simp)
  have n3 := w _ _ (hl i).1.1 w1.1
  have n4 := map_sum_smul_of_isWeightPreservingLinear M .univ (fun i => (hl i).1.1) fun i => (a i : ℂ_[p])
  rw [map_sum_smul_of_isWeightPreservingLinear U _ fun i => (hl i).1.1, (cocycle_finset_sum_and_form_sum (A := A₀) Y.odd co_holds ⊤ .univ (fun i => (U.2 _ _ (hl i).1).1) _).2] at n2
  rw [n4, (cocycle_finset_sum_and_form_sum (A := A₀) Y.odd co_holds ⊤ .univ (fun i => (M.2 _ _ (hl i).1).1) _).2, w2] at n3
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y, mul_left_comm _ (ρ _), ← Finset.mul_sum] at n1 n2 n3
  rw [(mul_eq_zero.1 n2).resolve_left (left_ne_zero_of_mul n1), zero_mul] at n3
  exact (map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 ((mul_eq_zero.1 n3).resolve_left (right_ne_zero_of_mul n1))
end ProPGrothendieck.HyperbolicCurves
