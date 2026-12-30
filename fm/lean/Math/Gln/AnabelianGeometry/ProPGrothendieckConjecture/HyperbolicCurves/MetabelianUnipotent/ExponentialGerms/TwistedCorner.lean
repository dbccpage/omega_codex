import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.ExponentialGerms.FieldContinuity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {ψ m m' c c' d d' e ψ' l : Q → ℂ_[p]}
  [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (A : Cu X Q) (hp : p ≠ 2) (V : A.P)
def Cu.g6n (ψ m : Q → ℂ_[p]) (V : A.P) : ℂ_[p] := A.representationField (fun u => !![ψ u, ψ u * m u; 0, ψ u]) V 0 1
include hp
theorem representationField_character (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : A.representationField (fun u => !![ψ u]) V = !![A.bz ψ (ψ - 1) V] := by
  have t := cr_coboundary fieldNaturality_holds hp V.2 (representation_comp_of_isContinuousMatrixRep A (isRep_character_matrix z) ⊤) 1
  simp only [one_mul] at t
  ext i j; fin_cases i; fin_cases j; exact t.symm
theorem representationField_cocycle (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : A.representationField (fun u => !![ψ u, c u; 0, 1]) V = !![A.bz ψ (ψ - 1) V, A.bz ψ c V; 0, 0] := by
  rw [← show _ = A.bz ψ (ψ - 1) V from congrFun (congrFun (representationField_character A hp V z) 0) 0]
  exact th_affine_eq fieldNaturality_holds hp V.2 (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z) ⊤)
theorem representationField_firstOrderCocycle (h : IsFirstOrderDeformation₂ ψ m c d) : A.representationField (fun u => !![ψ u, ψ u * m u, d u; 0, ψ u, c u; 0, 0, 1]) V =
    !![A.bz ψ (ψ - 1) V, A.g6n ψ m V, A.co ψ m c d V; 0, A.bz ψ (ψ - 1) V, A.bz ψ c V; 0, 0, 0] := by
  have a := representationField_intertwine A hp V (isRep_character_matrix h.1) (isRep_upperTriangular_three h) !![1; 0; 0] fun u => by ext i j; fin_cases i <;> fin_cases j <;> simp
  have b := representationField_intertwine A hp V (isRep_character_mul_unipotent h.1 h.2.1) (isRep_upperTriangular_three h) !![1, 0; 0, 1; 0, 0] fun u => by ext i j; fin_cases i <;> fin_cases j <;> simp
  have f := representationField_intertwine A hp V (isRep_upperTriangular_three h) (isRep_upperTriangular_cocycle h.1) !![0, 1, 0; 0, 0, 1] fun u => by simp
  rw [representationField_character A hp V h.1] at a
  rw [representationField_cocycle A hp V h.1] at f
  replace b := congrFun (congrFun b 0) 1
  change _ = !![_, _, A.representationField (fun u => !![ψ u, ψ u * m u, d u; 0, ψ u, c u; 0, 0, 1]) V 0 2; _, _, _; _, _, _]
  unfold Cu.g6n
  generalize A.representationField (fun u => !![ψ u, ψ u * m u, d u; 0, ψ u, c u; 0, 0, 1]) V = θ at *
  rw [Matrix.eta_fin_three θ] at a f ⊢
  simp [Matrix.mul_apply, Fin.sum_univ_three] at a b f ⊢; tauto
theorem corner_smul_add (a : ℂ_[p]) (h : IsFirstOrderDeformation₂ ψ m c d) (h' : IsFirstOrderDeformation₂ ψ m c' d') : A.co ψ m (a • c + c') (a • d + d') V = a * A.co ψ m c d V + A.co ψ m c' d' V := by
  have k : ∀ (x y : ℂ_[p]) e f, IsFirstOrderDeformation₂ ψ m e f → (∀ u, e u = x * c u + y * c' u ∧ f u = x * d u + y * d' u) → A.co ψ m e f V =
      A.representationField (fun u => !![ψ u, ψ u * m u, d u, d' u; 0, ψ u, c u, c' u; 0, 0, 1, 0; 0, 0, 0, 1]) V 0 2 * x +
      A.representationField (fun u => !![ψ u, ψ u * m u, d u, d' u; 0, ψ u, c u, c' u; 0, 0, 1, 0; 0, 0, 0, 1]) V 0 3 * y := fun x y e f o w => by
    have := representationField_intertwine A hp V (isRep_upperTriangular_three o) (isRep_upperTriangular_four h h') !![1, 0, 0; 0, 1, 0; 0, 0, x; 0, 0, y] fun u => by simp [w u, mul_comm]
    replace := congrFun (congrFun this 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] at this
    exact this
  rw [k a 1 _ _ (firstOrderCocycle_smul_add a h h') (by simp), k 1 0 _ _ h (by simp), k 0 1 _ _ h' (by simp)]; ring
theorem corner_smul_direction (a : ℂ_[p]) (h : IsFirstOrderDeformation₂ ψ m c d) : A.co ψ (a • m) c (a • d) V = a * A.co ψ m c d V := by
  have := representationField_intertwine A hp V (isRep_upperTriangular_three h) (isRep_upperTriangular_three (firstOrderCocycle_smul_direction a h)) !![a, 0, 0; 0, 1, 0; 0, 0, 1] fun u => by simp [mul_comm, mul_left_comm]
  replace := (congrFun (congrFun this 0) 2).symm
  simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  exact this
theorem corner_zero_eq_form (h : IsFirstOrderDeformation₂ ψ m 0 e) : A.co ψ m 0 e V = A.bz ψ e V := by
  have := representationField_intertwine A hp V (isRep_upperTriangular_cocycle (cocycle_of_firstOrderCocycle_zero h)) (isRep_upperTriangular_three h) !![1, 0; 0, 0; 0, 1] fun u => by ext i j; fin_cases i <;> fin_cases j <;> simp
  replace := (congrFun (congrFun this 0) 1).symm
  simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  exact this
theorem corner_coboundary (h : IsFirstOrderDeformation₂ ψ m (ψ - 1) d) (o : ∀ u, d u = ψ u * m u) : A.co ψ m (ψ - 1) d V = A.g6n ψ m V := by
  have := representationField_intertwine A hp V (isRep_upperTriangular_three h) (isRep_character_mul_unipotent h.1 h.2.1) !![1, 0, 0; 0, 1, 1] fun u => by simp [o]
  replace := congrFun (congrFun this 0) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  exact this
theorem corner_congr_direction (h : IsFirstOrderDeformation₂ ψ m c d) (h' : IsFirstOrderDeformation₂ ψ m' c d) : A.co ψ m c d V = A.co ψ m' c d V := by
  by_cases o : c = 0
  · subst o; rw [corner_zero_eq_form A hp V h, corner_zero_eq_form A hp V h']
  obtain ⟨b, o⟩ := Function.ne_iff.1 o
  rw [show m = m' from funext fun a => mul_left_cancel₀ (right_ne_zero_of_mul_eq_one (dp_inv h.1 (q := a) trivial).1) (mul_right_cancel₀ o (add_left_cancel ((h.2.2.2 a b).symm.trans (h'.2.2.2 a b))))]
theorem corner_galois_equivariant [T2Space Q] (h : IsFirstOrderDeformation₂ ψ m c d) (h' : IsFirstOrderDeformation₂ ψ' m' c' d') {s g : X.Au} {κ : MulAut Q} (ga : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t) (hg : g ∈ A.J) (e : s • V.1 = g • V.1)
    (o : ∀ u, ψ' (κ u) = X.res s • ψ u ∧ c' (κ u) = X.res s • c u ∧ d' (κ u) = X.res s • d u) (b : A.bz ψ (ψ - 1) V = 0) (b' : A.g6n ψ m V = 0) (b'' : A.bz ψ' c' V = 0) :
    cyclotomicScalar (X.res s) * ψ' (A.π g) * A.co ψ' m' c' d' V = X.res s • A.co ψ m c d V := by
  have ci : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) ga.1
  have r : ∀ a : ℂ_[p], X.res s • a = galoisExtendCompletion (X.res s) a := fun _ => rfl
  have D : IsFirstOrderDeformation₂ ψ' ((galoisExtendCompletion (X.res s) ∘ m) ∘ κ.symm) c' d' := ⟨h'.1, d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion h.2.1 _) _ ci (by simp)) (by simp), h'.2.2.1, fun a b => by
    obtain ⟨a, rfl⟩ := κ.surjective a
    obtain ⟨b, rfl⟩ := κ.surjective b
    rw [← map_mul, (o _).2.2]; simp only [o, r, h.2.2.2, map_add, map_mul, Function.comp_apply, κ.symm_apply_apply]⟩
  have k := representationField_galois_equivariant A hp V (isRep_upperTriangular_three h) (isRep_upperTriangular_three D) ga st hg e fun u => by ext i j; fin_cases i <;> fin_cases j <;> simp [o, r]
  rw [representationField_firstOrderCocycle A hp V h, representationField_firstOrderCocycle A hp V D, b, b', b''] at k
  rw [corner_congr_direction A hp V h' D]
  simpa [Matrix.mul_apply, Fin.sum_univ_three, r, mul_assoc] using congrFun (congrFun k 0) 2
theorem tendsto_corner_of_tendstoUniformly {I : Type} {𝓕 : Filter I} {Ψ μ γ δ : I → Q → ℂ_[p]} (h : ∀ᶠ a in 𝓕, IsFirstOrderDeformation₂ (Ψ a) (μ a) (γ a) (δ a)) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 d) (t1 : TendstoUniformly Ψ 1 𝓕)
    (t2 : TendstoUniformly (Ψ * μ) 0 𝓕) (t3 : TendstoUniformly γ c 𝓕) (t4 : TendstoUniformly δ d 𝓕) : Tendsto (fun a => A.co (Ψ a) (μ a) (γ a) (δ a) V) 𝓕 (𝓝 (A.bz 1 d V)) := by
  have D : IsFirstOrderDeformation₂ 1 0 c 0 := ⟨z, d1_zero _, continuous_const, by simp⟩
  have e := corner_smul_add A hp V 1 D (firstOrderCocycle_zero_of_cocycle z' (d1_zero _))
  have e' := corner_smul_direction A hp V 0 D
  have D' := firstOrderCocycle_smul_add 1 D (firstOrderCocycle_zero_of_cocycle z' (d1_zero _))
  simp only [one_smul, add_zero, zero_add, smul_zero, zero_mul] at e e' D'
  rw [e', corner_zero_eq_form A hp V (firstOrderCocycle_zero_of_cocycle z' (d1_zero _)), mul_zero, zero_add] at e
  have k : ∀ a : ℂ_[p], TendstoUniformly (fun (_ : I) (_ : Q) => a) (fun _ => a) 𝓕 := fun a => tendsto_const_nhds.tendstoUniformly_const
  rw [← e]
  refine tendsto_representationField A hp V (isRep_upperTriangular_three D') (h.mono fun _ => isRep_upperTriangular_three) (fun i j => ?_) 0 2
  fin_cases i <;> fin_cases j
  exacts [t1, by simp; exact t2, t4, k 0, t1, t3, k 0, k 0, k 1]
omit hp [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [TopologicalSpace Q] [Group Q] in
theorem tendstoUniformly_of_norm_sub_le {I : Type} {𝓕 : Filter I} {f : I → Q → ℂ_[p]} {b : I → ℝ} (t : Tendsto b 𝓕 (𝓝 0)) (h : ∀ᶠ a in 𝓕, ∀ u, ‖f a u - e u‖ ≤ b a) : TendstoUniformly f e 𝓕 :=
  Metric.tendstoUniformly_iff.2 fun ε o => (h.and (t.eventually (eventually_lt_nhds o))).mono fun a w u => by rw [dist_comm, dist_eq_norm]; exact (w.1 u).trans_lt w.2
omit hp [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [TopologicalSpace Q] [Group Q] in
theorem tendstoUniformly_exp_differenceQuotient (a : ∀ u, ‖m u‖ ≤ 1) (b : ∀ u, ‖ψ u‖ ≤ 1) : TendstoUniformly (fun (y : ℂ_[p]) u => y⁻¹ * (ψ u * NormedSpace.exp (y * m u) - ψ u)) (ψ * m) (𝓝[≠] 0) := by
  obtain ⟨G, G1, G2⟩ := p3_exp (p := p)
  refine Metric.tendstoUniformly_iff.2 fun ε o => ?_
  obtain ⟨δ, d0, H⟩ := Metric.tendsto_nhds_nhds.1 G1 ε o
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 d0)] with y y0 y1 u
  refine lt_of_le_of_lt ?_ (H (x := y * m u) (by simpa using (mul_le_of_le_one_right (norm_nonneg y) (a u)).trans_lt (by simpa using y1)))
  rw [dist_comm, dist_eq_norm, dist_eq_norm, eq_add_of_sub_eq (G2 _), show y⁻¹ * (ψ u * (y * m u * G (y * m u) + 1) - ψ u) - (ψ * m) u = ψ u * m u * (G (y * m u) - 1) from by
    have : y ≠ 0 := y0
    simp only [Pi.mul_apply]; field_simp; ring, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using norm_mul_le_mul_of_le_of_le (b u) (a u))
theorem twistedForm_smul_add (a : ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c') : A.bz ψ (a • c + c') V = a * A.bz ψ c V + A.bz ψ c' V := by
  have := cr_linear_combination fieldNaturality_holds hp V.2 (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z) ⊤) (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z') ⊤) a 1
  simp only [one_mul] at this
  exact this
theorem form_coboundary_exp_eq (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (y : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (o : ∀ u, ψ u = NormedSpace.exp (l u)) : A.bz ψ (ψ - 1) V = A.bz 1 l V := by
  have := th_character_exp fieldNaturality_holds hp V.2 (representation_comp_of_isContinuousMatrixRep A (isRep_character_matrix z) ⊤) (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle y) ⊤) 1 (gm_of_forall fun s => by rw [one_mul, o])
  rw [one_mul] at this
  exact (congrFun (congrFun (representationField_character A hp V z) 0) 0).symm.trans this
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [TopologicalSpace Q] [Group Q] in
theorem norm_exp_sub_one_and_norm_exp_le {y : ℂ_[p]} (h : ‖y‖ ≤ (p : ℝ)⁻¹) : ‖NormedSpace.exp y - 1‖ = ‖y‖ ∧ ‖NormedSpace.exp y‖ ≤ 1 := by
  have := exp_norm ex_holds₂ hp norm_one.le h
  exact ⟨this, by simpa using ultrametric_norm_add_le_of_le_of_le (this.trans_le (h.trans (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)))) norm_one.le⟩
theorem twistedDirection_eq_form_of_exp (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (y : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (b : ∀ u, ‖l u‖ ≤ (p : ℝ)⁻¹) (o : ∀ u, ψ u = NormedSpace.exp (l u)) (w : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) : A.g6n ψ m V = A.bz 1 m V := by
  have D : ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → IsFirstOrderDeformation₂ ψ m (ψ - 1) (ψ * m) := fun m w => ⟨cocycle_character_sub_one₂ z, w, (cocycle_continuous_and_map_mul z).1.mul (cocycle_continuous_and_map_mul w).2.1, fun u v => by simp [(cocycle_continuous_and_map_mul z).2.2.2.2.1, (cocycle_continuous_and_map_mul w).2.2.2.2.2]; ring⟩
  have n : ∀ u, ‖ψ u‖ ≤ 1 := fun u => o u ▸ (norm_exp_sub_one_and_norm_exp_le hp (b u)).2
  suffices H : ∀ m, IsBoundedHom ⊤ m → A.g6n ψ m V = A.bz 1 m V by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn w.2.1
    obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max B 0)
    have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
    have w' := d1_lin t⁻¹ w (d1_zero _)
    have e1 := twistedForm_smul_add A hp V t⁻¹ w (d1_zero _)
    have e2 := twistedForm_smul_add A hp V 1 (d1_zero _) (d1_zero _)
    rw [one_smul, add_zero, one_mul, left_eq_add] at e2
    rw [← H _ ⟨w', fun u m => by simpa [inv_mul_le_one₀ t0] using (hB u m).trans ((le_max_left _ _).trans ht.le)⟩, e2, add_zero, add_zero,
      ← corner_coboundary A hp V (firstOrderCocycle_smul_direction _ (D m w)) (fun u => by simp [mul_left_comm]), corner_smul_direction A hp V _ (D m w), corner_coboundary A hp V (D m w) fun _ => rfl] at e1
    exact mul_left_cancel₀ (inv_ne_zero (norm_pos_iff.1 t0)) e1
  intro m w
  have E : ∀ᶠ t : ℂ_[p] in 𝓝[≠] 0, t ≠ 0 ∧ ‖t‖ < (p : ℝ)⁻¹ := Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (by simpa [Metric.ball] using Metric.ball_mem_nhds (0 : ℂ_[p]) (k2_p0 (p := p))))
  have Z : ∀ t : ℂ_[p], ‖t‖ < (p : ℝ)⁻¹ → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (fun u => ψ u * NormedSpace.exp (t * m u)) 0 := fun t h =>
    (k2_pt hp w ⟨ψ, dp_z0 z, fun _ a => (a trivial).elim⟩ h).elim fun φ a => d1_mono le_rfl φ.2.1 fun u v => (a u v).symm
  have R := fun t h => isRep_upperTriangular_two_characters (e := fun u => t⁻¹ * (ψ u * NormedSpace.exp (t * m u) - ψ u)) (Z t h) (dp_z0 z) (continuous_const.mul ((cocycle_continuous_and_map_mul (Z t h)).1.sub (cocycle_continuous_and_map_mul z).1)) fun u v => by
    rw [(cocycle_continuous_and_map_mul (Z t h)).2.2.2.2.1, (cocycle_continuous_and_map_mul z).2.2.2.2.1]; ring
  refine tendsto_nhds_unique (tendsto_representationField A hp V (isRep_character_mul_unipotent z w.1) (E.mono fun t h => R t h.2) (fun i j => ?_) 0 1) (tendsto_const_nhds.congr' (E.mono fun t h => ?_))
  · fin_cases i <;> fin_cases j
    · refine tendstoUniformly_of_norm_sub_le (tendsto_nhdsWithin_of_tendsto_nhds tendsto_norm_zero) (E.mono fun t h u => ?_)
      have := norm_mul_le_mul_of_le_of_le (n u) (((norm_exp_sub_one_and_norm_exp_le hp (norm_mul_line_le_inv w h.2 (u := u) trivial)).1.trans (norm_mul _ _)).trans_le (mul_le_of_le_one_right (norm_nonneg t) (w.2 u trivial)))
      rwa [one_mul, mul_sub, mul_one] at this
    · exact tendstoUniformly_exp_differenceQuotient (fun u => w.2 u trivial) n
    · exact tendsto_const_nhds.tendstoUniformly_const
    · exact tendstoUniformly_of_norm_sub_le tendsto_const_nhds (.of_forall fun _ _ => by simp)
  have a := representationField_intertwine A hp V (R t h.2) (isRep_character_matrix (Z t h.2)) !![t, 1] fun u => by simp [h.1, mul_comm]
  have a' := representationField_intertwine A hp V (R t h.2) (isRep_character_matrix z) !![0, 1] fun u => by simp
  rw [representationField_character A hp V (Z t h.2), form_coboundary_exp_eq A hp V (Z t h.2) (d1_lin t w.1 y) fun u => by
    rw [o, mul_comm]; exact (((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ _ (norm_mul_line_le_inv w h.2 trivial) (b u)).2.2 (.all _ _)).symm, twistedForm_smul_add A hp V t w.1 y] at a
  rw [representationField_character A hp V z, form_coboundary_exp_eq A hp V z y o] at a'
  replace a := congrFun (congrFun a 0) 1
  replace a' := congrFun (congrFun a' 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at a a'
  simp at a a'
  exact mul_left_cancel₀ h.1 (by linear_combination a' - a)
end ProPGrothendieck.HyperbolicCurves
