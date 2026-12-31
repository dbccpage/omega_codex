import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J J' : Subgroup X.Au} {n m k : ℕ} {V : X.ValuationRings}
  {ρ σ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} {ρ' : X.Au → Matrix (Fin m) (Fin m) ℂ_[p]} {ψ c c' ψ' l : X.Au → ℂ_[p]}
private theorem zero_fin_one_eq_vec : (0 : Fin 1 → ℂ_[p]) = ![0] := by ext i; fin_cases i; rfl
private theorem zero_fin_two_eq_vec : (0 : Fin 2 → ℂ_[p]) = ![0, 0] := by ext i; fin_cases i <;> rfl
theorem matrix_map_one_smul_galois (A : Matrix (Fin n) (Fin m) ℂ_[p]) : A.map ((1 : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) • ·) = A := by ext i j; exact one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _
theorem exp_fin_one_apply (v : Fin 1 → ℂ_[p]) : exp v 0 = exp (v 0) := by
  rw [exp_eq_tsum_rat, exp_eq_tsum_rat]
  exact (ContinuousLinearEquiv.funUnique (Fin 1) ℂ_[p] ℂ_[p]).map_tsum
def automorphismGermFilter (X : ClosedCurveField p) : Filter X.Au where
  sets := {A | AutomorphismCondition X (· ∈ A)}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨S, h, k⟩ l => ⟨S, h, fun s hs => l (k s hs)⟩
  inter_sets := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ => ⟨S ∪ T, h.union h', fun s hs =>
    ⟨k s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) hs), k' s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) hs)⟩⟩
theorem gm_iff_eventually_germFilter {P : X.Au → Prop} : AutomorphismCondition X P ↔ ∀ᶠ s in automorphismGermFilter X, P s := Iff.rfl
theorem gm_and_germ {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (b : AutomorphismCondition X Q) : AutomorphismCondition X fun s => P s ∧ Q s := gm_iff_eventually_germFilter.2 ((gm_iff_eventually_germFilter.1 a).and (gm_iff_eventually_germFilter.1 b))
theorem gm_mono_germ {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (b : ∀ s, P s → Q s) : AutomorphismCondition X Q := gm_iff_eventually_germFilter.2 ((gm_iff_eventually_germFilter.1 a).mono b)
theorem gm_of_forall {P : X.Au → Prop} (b : ∀ s, P s) : AutomorphismCondition X P := gm_iff_eventually_germFilter.2 (.of_forall b)
theorem apply_one_of_gm {P : X.Au → Prop} (a : AutomorphismCondition X P) : P 1 := a.choose_spec.2 1 (one_mem _)
theorem gm_mem_of_rc (h : IsUnramifiedContinuousRep X t B J ρ) : AutomorphismCondition X (· ∈ J) := (h.2.2.2.2.2.1 1 one_pos).imp fun _ a => ⟨a.1, fun s hs => (a.2 s hs).1⟩
theorem gm_of_rc_of_forall_mem (h : IsUnramifiedContinuousRep X t B J ρ) {P : X.Au → Prop} (b : ∀ s ∈ J, P s) : AutomorphismCondition X P := gm_mono_germ (gm_mem_of_rc h) b
theorem tendsto_germFilter_one_iff : Tendsto ρ (automorphismGermFilter X) (𝓝 1) ↔ ∀ ε > 0, AutomorphismCondition X fun s => ∀ i j, ‖(ρ s - 1) i j‖ ≤ ε := by
  have : Tendsto ρ (automorphismGermFilter X) (𝓝 1) ↔ ∀ i j, Tendsto (fun s => ρ s i j) (automorphismGermFilter X) (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ_[p]) i j)) :=
    tendsto_pi_nhds.trans (forall_congr' fun i => tendsto_pi_nhds)
  simp only [this, Metric.nhds_basis_closedBall.tendsto_right_iff, gm_iff_eventually_germFilter, eventually_all, mem_closedBall_iff_norm, Matrix.sub_apply]
  exact ⟨fun h e he i j => h i j e he, fun h i j e he => h e he i j⟩
theorem tendsto_germFilter_one_of_rc (h : IsUnramifiedContinuousRep X t B J ρ) : Tendsto ρ (automorphismGermFilter X) (𝓝 1) := tendsto_germFilter_one_iff.2 fun e he => (h.2.2.2.2.2.1 e he).imp fun _ a => ⟨a.1, fun s hs => (a.2 s hs).2⟩
theorem rc_of_mul_tendsto_unramified (h : IsUnramifiedContinuousRep X t B J ρ) (a : ∀ s ∈ J, ∀ s' ∈ J, ρ' (s * s') = ρ' s * ρ' s') (o : ρ' 1 = 1) (b : Tendsto ρ' (automorphismGermFilter X) (𝓝 1))
    (u : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → ρ' s = 1) : IsUnramifiedContinuousRep X t B J ρ' :=
  ⟨h.1, h.2.1, h.2.2.1, o, a, fun e he => gm_and_germ (gm_mem_of_rc h) (tendsto_germFilter_one_iff.1 b e he), fun V hV s hs e => ⟨(h.2.2.2.2.2.2 V hV s hs e).1, u V hV s hs e⟩⟩
theorem rc_map_continuous_pair {τ : X.Au → Matrix (Fin k) (Fin k) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) (h' : IsUnramifiedContinuousRep X t B J ρ') (F : Matrix (Fin n) (Fin n) ℂ_[p] × Matrix (Fin m) (Fin m) ℂ_[p] → Matrix (Fin k) (Fin k) ℂ_[p])
    (hF : Continuous F) (o : F (1, 1) = 1) (e : ∀ s ∈ J, τ s = F (ρ s, ρ' s)) (a : ∀ s ∈ J, ∀ s' ∈ J, τ (s * s') = τ s * τ s') : IsUnramifiedContinuousRep X t B J τ := by
  refine rc_of_mul_tendsto_unramified h a (by rw [e 1 J.one_mem, h.2.2.2.1, h'.2.2.2.1, o]) ?_ fun V hV s hs q => ?_
  · refine Tendsto.congr' (gm_iff_eventually_germFilter.1 (gm_of_rc_of_forall_mem h fun s hs => (e s hs).symm)) ?_
    exact o ▸ (hF.tendsto _).comp ((tendsto_germFilter_one_of_rc h).prodMk_nhds (tendsto_germFilter_one_of_rc h'))
  · rw [e s (h.2.2.2.2.2.2 V hV s hs q).1, (h.2.2.2.2.2.2 V hV s hs q).2, (h'.2.2.2.2.2.2 V hV s hs q).2, o]
theorem rc_map_continuous (h : IsUnramifiedContinuousRep X t B J ρ) (F : Matrix (Fin n) (Fin n) ℂ_[p] → Matrix (Fin m) (Fin m) ℂ_[p])
    (hF : Continuous F) (o : F 1 = 1) (e : ∀ s ∈ J, ρ' s = F (ρ s)) (a : ∀ s ∈ J, ∀ s' ∈ J, ρ' (s * s') = ρ' s * ρ' s') : IsUnramifiedContinuousRep X t B J ρ' :=
  rc_map_continuous_pair h h (fun q => F q.1) (hF.comp continuous_fst) o e a
theorem rc_congr_on_subgroup (h : IsUnramifiedContinuousRep X t B J ρ) (e : ∀ s ∈ J, σ s = ρ s) : IsUnramifiedContinuousRep X t B J σ :=
  rc_map_continuous h id continuous_id rfl e fun s hs s' hs' => by rw [e s hs, e s' hs', e _ (mul_mem hs hs'), h.2.2.2.2.1 s hs s' hs']
theorem rc_of_eq_one (h : IsUnramifiedContinuousRep X t B J ρ) (e : ∀ s ∈ J, ρ' s = 1) : IsUnramifiedContinuousRep X t B J ρ' :=
  rc_map_continuous h (fun _ => 1) continuous_const rfl e fun s hs s' hs' => by rw [e s hs, e s' hs', e _ (mul_mem hs hs'), mul_one]
theorem rc_trivial_of_rc (h : IsUnramifiedContinuousRep X t B J ρ) : IsUnramifiedContinuousRep X t B J (n := 0) 1 := rc_of_eq_one h fun _ _ => rfl
theorem rc_of_le_subgroup (h : IsUnramifiedContinuousRep X t B J ρ) (h' : IsUnramifiedContinuousRep X t B J' ρ') (le : J' ≤ J) : IsUnramifiedContinuousRep X t B J' ρ :=
  rc_of_mul_tendsto_unramified h' (fun s hs s' hs' => h.2.2.2.2.1 s (le hs) s' (le hs')) h.2.2.2.1 (tendsto_germFilter_one_of_rc h) fun V hV s hs e => (h.2.2.2.2.2.2 V hV s hs e).2
theorem rc_inf (h : IsUnramifiedContinuousRep X t B J ρ) (h' : IsUnramifiedContinuousRep X t B J' ρ') : IsUnramifiedContinuousRep X t B (J ⊓ J') ρ :=
  ⟨h.1, h.2.1, inf_le_left.trans h.2.2.1, h.2.2.2.1, fun s hs s' hs' => h.2.2.2.2.1 s hs.1 s' hs'.1,
    fun e he => gm_and_germ (gm_and_germ (gm_mem_of_rc h) (gm_mem_of_rc h')) (tendsto_germFilter_one_iff.1 (tendsto_germFilter_one_of_rc h) e he),
    fun V hV s hs e => ⟨⟨(h.2.2.2.2.2.2 V hV s hs e).1, (h'.2.2.2.2.2.2 V hV s hs e).1⟩, (h.2.2.2.2.2.2 V hV s hs e).2⟩⟩
theorem rc_inf_fx (h : IsUnramifiedContinuousRep X t B J ρ) : IsUnramifiedContinuousRep X t B (J ⊓ X.PointwiseFixingSubgroup {t}) ρ :=
  ⟨h.1, h.2.1, inf_le_left.trans h.2.2.1, h.2.2.2.1, fun s hs s' hs' => h.2.2.2.2.1 s hs.1 s' hs'.1,
    fun e he => gm_and_germ (gm_and_germ (gm_mem_of_rc h) ⟨{t}, Set.finite_singleton t, fun _ hs => Fx_le_Fx_of_subset Set.subset_union_left hs⟩) (tendsto_germFilter_one_iff.1 (tendsto_germFilter_one_of_rc h) e he),
    fun V hV s hs e => ⟨⟨(h.2.2.2.2.2.2 V hV s hs e).1, Fx_le_Fx_of_subset (by simp) hs⟩, (h.2.2.2.2.2.2 V hV s hs e).2⟩⟩
theorem rc_subrepresentation (h : IsUnramifiedContinuousRep X t B J ρ) (L : Matrix (Fin m) (Fin n) ℂ_[p]) (R : Matrix (Fin n) (Fin m) ℂ_[p]) (o : L * R = 1) (e : ∀ s ∈ J, R * ρ' s = ρ s * R) : IsUnramifiedContinuousRep X t B J ρ' := by
  have q : ∀ s ∈ J, ρ' s = L * (ρ s * R) := fun s hs => by rw [← e s hs, ← Matrix.mul_assoc, o, Matrix.one_mul]
  refine rc_map_continuous h (fun A => L * (A * R)) (by fun_prop) (by simp [o]) q fun s hs s' hs' => ?_
  rw [q _ (mul_mem hs hs'), h.2.2.2.2.1 s hs s' hs', Matrix.mul_assoc, ← e s' hs', q s hs]; simp only [Matrix.mul_assoc]
theorem rc_quotient (h : IsUnramifiedContinuousRep X t B J ρ) (L : Matrix (Fin m) (Fin n) ℂ_[p]) (R : Matrix (Fin n) (Fin m) ℂ_[p]) (o : L * R = 1) (e : ∀ s ∈ J, L * ρ s = ρ' s * L) : IsUnramifiedContinuousRep X t B J ρ' := by
  have q : ∀ s ∈ J, ρ' s = L * ρ s * R := fun s hs => by rw [e s hs, Matrix.mul_assoc, o, Matrix.mul_one]
  refine rc_map_continuous h (fun A => L * A * R) (by fun_prop) (by simp [o]) q fun s hs s' hs' => ?_
  rw [q _ (mul_mem hs hs'), h.2.2.2.2.1 s hs s' hs', ← Matrix.mul_assoc, e s hs, q s' hs']; simp only [Matrix.mul_assoc]
theorem rc_conj₂ (h : IsUnramifiedContinuousRep X t B J ρ) {s : X.Au} (hs : s ∈ J) : IsUnramifiedContinuousRep X t B J fun g => ρ (s⁻¹ * g * s) :=
  rc_subrepresentation h (ρ s⁻¹) (ρ s) (by rw [← h.2.2.2.2.1 _ (inv_mem hs) _ hs, inv_mul_cancel, h.2.2.2.1]) fun g hg => by
    rw [← h.2.2.2.2.1 _ hs _ (mul_mem (mul_mem (inv_mem hs) hg) hs), ← h.2.2.2.2.1 _ hg _ hs]; congr 1; group
theorem cocycle_of_rc_affine (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) {s s' : X.Au} (hs : s ∈ J) (hs' : s' ∈ J) : ψ (s * s') = ψ s * ψ s' ∧ c (s * s') = c s + ψ s * c s' := by
  have := h.2.2.2.2.1 s hs s' hs'
  refine ⟨by simpa using congrFun (congrFun this 0) 0, ?_⟩
  have := congrFun (congrFun this 0) 1
  simp at this; rw [this, add_comm]
theorem rc_character_of_affine (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) : IsUnramifiedContinuousRep X t B J fun s => !![ψ s] :=
  rc_subrepresentation h !![1, 0] !![1; 0] (by ext i j; fin_cases i; fin_cases j; simp) fun s _ => by simpa using zero_fin_one_eq_vec
theorem rc_affine_coboundary (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s]) (a : ℂ_[p]) : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, a * (ψ s - 1); 0, 1] := by
  refine rc_map_continuous h (fun A => !![A 0 0, a * (A 0 0 - 1); 0, 1]) (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)
    (by simp [Matrix.one_fin_two]) (fun s _ => by simp) fun s hs s' hs' => ?_
  have : ψ (s * s') = ψ s * ψ s' := by simpa using congrFun (congrFun (h.2.2.2.2.1 s hs s' hs') 0) 0
  simp [this]; ring
theorem rc_affine_linear_combination (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) (h' : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c' s; 0, 1]) (a b : ℂ_[p]) : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, a * c s + b * c' s; 0, 1] := by
  refine rc_map_continuous_pair h h' (fun A => !![A.1 0 0, a * A.1 0 1 + b * A.2 0 1; 0, 1]) (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)
    (by simp [Matrix.one_fin_two]) (fun s _ => by simp) fun s hs s' hs' => ?_
  simp [(cocycle_of_rc_affine h hs hs').1, (cocycle_of_rc_affine h hs hs').2, (cocycle_of_rc_affine h' hs hs').2]; ring
theorem rc_affine_sum (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) (h' : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c' s; 0, 1]) : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s, c' s; 0, 1, 0; 0, 0, 1] := by
  refine rc_map_continuous_pair h h' (fun A => !![A.1 0 0, A.1 0 1, A.2 0 1; 0, 1, 0; 0, 0, 1]) (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)
    (by simp [Matrix.one_fin_three]) (fun s _ => by simp) fun s hs s' hs' => ?_
  simp [(cocycle_of_rc_affine h hs hs').1, (cocycle_of_rc_affine h hs hs').2, (cocycle_of_rc_affine h' hs hs').2, add_comm]
theorem rc_unipotent_two_of_lower_three (h : IsUnramifiedContinuousRep X t B J fun s => !![1, 0, c s; l s, 1, c' s; 0, 0, 1]) : IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) ∧ IsUnramifiedContinuousRep X t B J fun s => !![1, c s; 0, 1] :=
  ⟨rc_subrepresentation h !![0, 1, 0; 1, 0, 0] !![0, 1; 1, 0; 0, 0] (by simp [Matrix.one_fin_two]) fun s _ => by simpa using zero_fin_two_eq_vec,
   rc_quotient h !![1, 0, 0; 0, 0, 1] !![1, 0; 0, 0; 0, 1] (by simp [Matrix.one_fin_two]) fun s _ => by simp⟩
theorem rc_unipotent_two_of_upper_three (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s, c' s; 0, 1, c s; 0, 0, 1]) : IsUnramifiedContinuousRep X t B J (fun s => !![1, l s; 0, 1]) ∧ IsUnramifiedContinuousRep X t B J fun s => !![1, c s; 0, 1] :=
  ⟨rc_subrepresentation h !![1, 0, 0; 0, 1, 0] !![1, 0; 0, 1; 0, 0] (by simp [Matrix.one_fin_two]) fun s _ => by simpa using zero_fin_two_eq_vec,
   rc_quotient h !![0, 1, 0; 0, 0, 1] !![0, 0; 1, 0; 0, 1] (by simp [Matrix.one_fin_two]) fun s _ => by simp⟩
theorem hg_congr_germ (g : AutomorphismCondition X fun s => ρ s = σ s) {θ} (h : IsHiggsFieldAt X t ρ V θ) : IsHiggsFieldAt X t σ V θ := by
  obtain ⟨T, hT, g⟩ := g
  obtain ⟨c, M, W, S, d, η, D, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨c, M, W, S ∪ T, d, η, D, a1, a2, a3.union hT, a4, a5, a6, a7, fun s hs => ?_⟩
  rw [← g s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) hs)]
  exact a8 s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) hs)
theorem th_congr_germ (g : AutomorphismCondition X fun s => ρ s = σ s) : th X t ρ V = th X t σ V :=
  congrArg Classical.epsilon (funext fun _ => propext ⟨hg_congr_germ g, hg_congr_germ (gm_mono_germ g fun _ => Eq.symm)⟩)
theorem cr_congr_germ (g : AutomorphismCondition X fun s => ψ s = ψ' s ∧ c s = c' s) : cr X t ψ c V = cr X t ψ' c' V :=
  congrFun (congrFun (th_congr_germ (gm_mono_germ g fun s h => by simp only [h.1, h.2])) 0) 1
section
variable (hf : FieldNaturality) (hp : p ≠ 2) (hV : V ∈ X.PP t Bᶜ)
include hf hp hV
theorem intertwiner_mul_field_comm (h : IsUnramifiedContinuousRep X t B J ρ) (h' : IsUnramifiedContinuousRep X t B J ρ') (P : Matrix (Fin m) (Fin n) ℂ_[p]) (e : ∀ s ∈ J, P * ρ s = ρ' s * P) : P * th X t ρ V = th X t ρ' V * P :=
  (hf p X hp t B J n ρ h V hV).1 J m ρ' P h' (gm_of_rc_of_forall_mem h e)
theorem th_eq_zero_of_germ_one (h : IsUnramifiedContinuousRep X t B J ρ) (g : AutomorphismCondition X fun s => ρ' s = 1) : th X t ρ' V = 0 := by
  rw [th_congr_germ g, (hf p X hp t B J m _ (rc_of_eq_one h fun _ _ => rfl) V hV).2.2 0 0 (rc_of_eq_one h fun _ _ => by simp [Matrix.one_fin_two]) (gm_of_forall fun s => by simp), smul_zero]
theorem th_smul_mul_eq_mul_th (h : IsUnramifiedContinuousRep X t B J ρ) {s : X.Au} (hs : s ∈ J) (e : s t = t) : th X t ρ (s • V) * ρ s = ρ s * th X t ρ V := by
  have a := (hf p X hp t B J n ρ h V hV).2.1 s
  have b := h.2.2.1 hs
  simp only [chi_eq_one_of_mem_Fx_Cs b, res_eq_one_iff_fixes_Cs.2 b, one_smul, e, Units.val_one, map_one, matrix_map_one_smul_galois] at a
  rw [← a]
  refine (intertwiner_mul_field_comm hf hp (smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_iff.2 ⟨e, b⟩) hV) (rc_conj₂ h hs) h (ρ s) fun g hg => ?_).symm
  rw [← h.2.2.2.2.1 _ hs _ (mul_mem (mul_mem (inv_mem hs) hg) hs), ← h.2.2.2.2.1 _ hg _ hs]; congr 1; group
theorem th_conj_smul (h : IsUnramifiedContinuousRep X t B J ρ) {s : X.Au} (b : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (e : s t = t) : th X t (fun g => ρ (s⁻¹ * g * s)) (s • V) = th X t ρ V := by
  simpa only [chi_eq_one_of_mem_Fx_Cs b, res_eq_one_iff_fixes_Cs.2 b, one_smul, e, Units.val_one, map_one, matrix_map_one_smul_galois] using (hf p X hp t B J n ρ h V hV).2.1 s
theorem th_affine_eq (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) : th X t (fun s => !![ψ s, c s; 0, 1]) V = !![th X t (fun s => !![ψ s]) V 0 0, cr X t ψ c V; 0, 0] := by
  have a := intertwiner_mul_field_comm hf hp hV (rc_character_of_affine h) h !![1; 0] fun s _ => by simpa using zero_fin_one_eq_vec
  have b := intertwiner_mul_field_comm hf hp hV h (rc_of_eq_one (m := 1) h fun _ _ => rfl) !![0, 1] fun s _ => by simp
  rw [th_eq_zero_of_germ_one hf hp hV h (gm_of_forall fun _ => rfl)] at b
  ext i j; fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply] using (congrFun (congrFun a 0) 0).symm
  · rfl
  · simpa [Matrix.mul_apply] using congrFun (congrFun b 0) 0
  · simpa [Matrix.mul_apply] using congrFun (congrFun b 0) 1
theorem th_unipotent_eq (h : IsUnramifiedContinuousRep X t B J fun s => !![1, c s; 0, 1]) : th X t (fun s => !![1, c s; 0, 1]) V = !![0, cr X t 1 c V; 0, 0] := by
  rw [th_affine_eq hf hp hV (ψ := fun _ => 1) h, th_eq_zero_of_germ_one hf hp hV h (gm_of_forall fun _ => by ext i j; fin_cases i; fin_cases j; rfl)]; rfl
theorem cr_coboundary (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s]) (a : ℂ_[p]) : cr X t ψ (fun s => a * (ψ s - 1)) V = a * th X t (fun s => !![ψ s]) V 0 0 := by
  have b := intertwiner_mul_field_comm hf hp hV (rc_affine_coboundary h a) h !![1, a] fun s _ => by simp; ring
  rw [th_affine_eq hf hp hV (rc_affine_coboundary h a)] at b
  simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun b 0) 1
theorem cr_linear_combination (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c s; 0, 1]) (h' : IsUnramifiedContinuousRep X t B J fun s => !![ψ s, c' s; 0, 1]) (a b : ℂ_[p]) :
    cr X t ψ (fun s => a * c s + b * c' s) V = a * cr X t ψ c V + b * cr X t ψ c' V := by
  have k : ∀ x y : ℂ_[p], cr X t ψ (fun s => x * c s + y * c' s) V = th X t (fun s => !![ψ s, c s, c' s; 0, 1, 0; 0, 0, 1]) V 0 1 * x +
      th X t (fun s => !![ψ s, c s, c' s; 0, 1, 0; 0, 0, 1]) V 0 2 * y := fun x y => by
    have := intertwiner_mul_field_comm hf hp hV (rc_affine_linear_combination h h' x y) (rc_affine_sum h h') !![1, 0; 0, x; 0, y] fun s _ => by simp; ring
    simpa [Matrix.mul_apply, Fin.sum_univ_three, cr] using congrFun (congrFun this 0) 1
  have k1 := k 1 0
  have k2 := k 0 1
  simp only [one_mul, zero_mul, add_zero, zero_add, mul_one, mul_zero] at k1 k2
  rw [k, k1, k2]; ring
theorem th_character_exp (h : IsUnramifiedContinuousRep X t B J fun s => !![ψ s]) (h' : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (z : ℂ_[p]) (g : AutomorphismCondition X fun s => ψ s = exp (z * l s)) :
    th X t (fun s => !![ψ s]) V 0 0 = z * cr X t 1 l V := by
  rw [(hf p X hp t B J 1 _ h V hV).2.2 l (Matrix.diagonal fun _ => z) h' (gm_mono_germ g fun s e => ?_)]
  · simp [mul_comm]
  · rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, e]; ext i j; fin_cases i; fin_cases j; simp [mul_comm, exp_fin_one_apply]
theorem th_lower_unipotent_three (h : IsUnramifiedContinuousRep X t B J fun s => !![1, 0, c s; l s, 1, c' s; 0, 0, 1]) : th X t (fun s => !![1, 0, c s; l s, 1, c' s; 0, 0, 1]) V =
    !![0, 0, cr X t 1 c V; cr X t 1 l V, 0, th X t (fun s => !![1, 0, c s; l s, 1, c' s; 0, 0, 1]) V 1 2; 0, 0, 0] := by
  have a := intertwiner_mul_field_comm hf hp hV (rc_unipotent_two_of_lower_three h).1 h !![0, 1; 1, 0; 0, 0] fun s _ => by simpa using zero_fin_two_eq_vec
  have b := intertwiner_mul_field_comm hf hp hV h (rc_unipotent_two_of_lower_three h).2 !![1, 0, 0; 0, 0, 1] fun s _ => by simp
  rw [th_unipotent_eq hf hp hV (rc_unipotent_two_of_lower_three h).1] at a
  rw [th_unipotent_eq hf hp hV (rc_unipotent_two_of_lower_three h).2] at b
  generalize th X t (fun s => !![1, 0, c s; l s, 1, c' s; 0, 0, 1]) V = θ at *
  rw [Matrix.eta_fin_three θ] at a b ⊢
  simp at a b ⊢; tauto
theorem th_upper_unipotent_three (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s, c' s; 0, 1, c s; 0, 0, 1]) : th X t (fun s => !![1, l s, c' s; 0, 1, c s; 0, 0, 1]) V =
    !![0, cr X t 1 l V, th X t (fun s => !![1, l s, c' s; 0, 1, c s; 0, 0, 1]) V 0 2; 0, 0, cr X t 1 c V; 0, 0, 0] := by
  have a := intertwiner_mul_field_comm hf hp hV (rc_unipotent_two_of_upper_three h).1 h !![1, 0; 0, 1; 0, 0] fun s _ => by simpa using zero_fin_two_eq_vec
  have b := intertwiner_mul_field_comm hf hp hV h (rc_unipotent_two_of_upper_three h).2 !![0, 1, 0; 0, 0, 1] fun s _ => by simp
  rw [th_unipotent_eq hf hp hV (rc_unipotent_two_of_upper_three h).1] at a
  rw [th_unipotent_eq hf hp hV (rc_unipotent_two_of_upper_three h).2] at b
  generalize th X t (fun s => !![1, l s, c' s; 0, 1, c s; 0, 0, 1]) V = θ at *
  rw [Matrix.eta_fin_three θ] at a b ⊢
  simp at a b ⊢; tauto
end
end ProPGrothendieck.PadicSimpsonCocycles
