import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.BoundedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {n k : ℕ} {ψ m m' c c' d d' e ψ' : Q → ℂ_[p]}
def isContinuousMatrixRep (ρ : Q → Matrix (Fin n) (Fin n) ℂ_[p]) : Prop := Continuous ρ ∧ ρ 1 = 1 ∧ ∀ a b, ρ (a * b) = ρ a * ρ b
theorem cocycle_continuous_and_map_mul (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : Continuous ψ ∧ Continuous c ∧ ψ 1 = 1 ∧ c 1 = 0 ∧ (∀ a b, ψ (a * b) = ψ a * ψ b) ∧ ∀ a b, c (a * b) = c a + ψ a * c b :=
  ⟨continuousOn_univ.1 z.1, continuousOn_univ.1 z.2.1, z.2.2.1, dp_one z, fun a b => (z.2.2.2 a trivial b trivial).1, fun a b => (z.2.2.2 a trivial b trivial).2⟩
theorem firstOrderCocycle_apply_one (h : IsFirstOrderDeformation₂ ψ m c d) : d 1 = 0 := by simpa [h.1.2.2.1, dp_one h.2.1] using h.2.2.2 1 1
theorem isRep_character_matrix (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : isContinuousMatrixRep fun u => !![ψ u] := by
  obtain ⟨a, -, b, -, f, -⟩ := cocycle_continuous_and_map_mul z
  exact ⟨continuous_matrix fun i j => by fin_cases i; fin_cases j; exact a, by ext i j; fin_cases i; fin_cases j; exact b, fun u v => by simp [f]⟩
theorem isRep_upperTriangular_two_characters (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ 0) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ' 0) (a : Continuous e) (b : ∀ u v, e (u * v) = ψ u * e v + e u * ψ' v) : isContinuousMatrixRep fun u => !![ψ u, e u; 0, ψ' u] := by
  obtain ⟨a1, -, b1, -, f1, -⟩ := cocycle_continuous_and_map_mul z
  obtain ⟨a2, -, b2, -, f2, -⟩ := cocycle_continuous_and_map_mul z'
  have : e 1 = 0 := by simpa [b1, b2] using b 1 1
  exact ⟨continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop, by simp [b1, b2, this, Matrix.one_fin_two], fun u v => by simp [f1, f2, b]⟩
theorem isRep_upperTriangular_cocycle (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : isContinuousMatrixRep fun u => !![ψ u, c u; 0, 1] := isRep_upperTriangular_two_characters (ψ' := 1) (dp_z0 z) (d1_zero _) (cocycle_continuous_and_map_mul z).2.1 fun u v => by simp [(cocycle_continuous_and_map_mul z).2.2.2.2.2, add_comm]
theorem isRep_character_mul_unipotent (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (y : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) : isContinuousMatrixRep fun u => !![ψ u, ψ u * m u; 0, ψ u] :=
  isRep_upperTriangular_two_characters (dp_z0 z) (dp_z0 z) ((cocycle_continuous_and_map_mul z).1.mul (cocycle_continuous_and_map_mul y).2.1) fun u v => by simp [(cocycle_continuous_and_map_mul z).2.2.2.2.1, (cocycle_continuous_and_map_mul y).2.2.2.2.2]; ring
theorem isRep_upperTriangular_four (h : IsFirstOrderDeformation₂ ψ m c d) (h' : IsFirstOrderDeformation₂ ψ m c' d') : isContinuousMatrixRep fun u => !![ψ u, ψ u * m u, d u, d' u; 0, ψ u, c u, c' u; 0, 0, 1, 0; 0, 0, 0, 1] := by
  obtain ⟨a1, a2, b1, b2, f1, f2⟩ := cocycle_continuous_and_map_mul h.1
  obtain ⟨-, a3, -, b3, -, f3⟩ := cocycle_continuous_and_map_mul h.2.1
  obtain ⟨-, a4, -, b4, -, f4⟩ := cocycle_continuous_and_map_mul h'.1
  have a5 := h.2.2.1
  have a6 := h'.2.2.1
  refine ⟨continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop, ?_, fun u v => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [b1, b2, b3, b4, firstOrderCocycle_apply_one h, firstOrderCocycle_apply_one h']
  · ext i j; fin_cases i <;> fin_cases j <;> simp [f1, f2, f3, f4, h.2.2.2, h'.2.2.2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
theorem isRep_upperTriangular_three (h : IsFirstOrderDeformation₂ ψ m c d) : isContinuousMatrixRep fun u => !![ψ u, ψ u * m u, d u; 0, ψ u, c u; 0, 0, 1] := by
  obtain ⟨a1, a2, b1, b2, f1, f2⟩ := cocycle_continuous_and_map_mul h.1
  obtain ⟨-, a3, -, b3, -, f3⟩ := cocycle_continuous_and_map_mul h.2.1
  have a5 := h.2.2.1
  refine ⟨continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop, ?_, fun u v => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [b1, b2, b3, firstOrderCocycle_apply_one h]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [f1, f2, f3, h.2.2.2, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
theorem firstOrderCocycle_smul_add (a : ℂ_[p]) (h : IsFirstOrderDeformation₂ ψ m c d) (h' : IsFirstOrderDeformation₂ ψ m c' d') : IsFirstOrderDeformation₂ ψ m (a • c + c') (a • d + d') :=
  ⟨d1_lin a h.1 h'.1, h.2.1, (h.2.2.1.const_smul a).add h'.2.2.1, fun u v => by simp [h.2.2.2, h'.2.2.2]; ring⟩
theorem firstOrderCocycle_smul_direction (a : ℂ_[p]) (h : IsFirstOrderDeformation₂ ψ m c d) : IsFirstOrderDeformation₂ ψ (a • m) c (a • d) :=
  ⟨h.1, by simpa using d1_lin a h.2.1 (d1_zero _), h.2.2.1.const_smul a, fun u v => by simp [h.2.2.2]; ring⟩
theorem firstOrderCocycle_zero_of_cocycle (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ e) (y : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) : IsFirstOrderDeformation₂ ψ m 0 e := ⟨dp_z0 z, y, (cocycle_continuous_and_map_mul z).2.1, fun u v => by simp [(cocycle_continuous_and_map_mul z).2.2.2.2.2]⟩
theorem cocycle_of_firstOrderCocycle_zero (h : IsFirstOrderDeformation₂ ψ m 0 e) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ e := ⟨h.1.1, h.2.2.1.continuousOn, h.1.2.2.1, fun u a v b => ⟨(h.1.2.2.2 u a v b).1, by simp [h.2.2.2]⟩⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (A : Cu X Q) (hp : p ≠ 2) (V : A.P)
  {ρ σ : Q → Matrix (Fin n) (Fin n) ℂ_[p]} {ρ' : Q → Matrix (Fin k) (Fin k) ℂ_[p]}
abbrev Cu.representationField (ρ : Q → Matrix (Fin n) (Fin n) ℂ_[p]) (V : A.P) : Matrix (Fin n) (Fin n) ℂ_[p] := th X A.t (fun s => ρ (A.π s)) V
theorem representation_comp_of_isContinuousMatrixRep (h : isContinuousMatrixRep ρ) (O : OpenSubgroup Q) : IsUnramifiedContinuousRep X A.t A.B (co_sub A.mp O.toSubgroup) fun s => ρ (A.π s) := co_rc A.mp O h.1.continuousOn h.2.1 fun a _ b _ => h.2.2 a b
include hp
theorem representationField_intertwine (h : isContinuousMatrixRep ρ) (h' : isContinuousMatrixRep ρ') (P : Matrix (Fin k) (Fin n) ℂ_[p]) (e : ∀ u, P * ρ u = ρ' u * P) : P * A.representationField ρ V = A.representationField ρ' V * P :=
  intertwiner_mul_field_comm fieldNaturality_holds hp V.2 (representation_comp_of_isContinuousMatrixRep A h ⊤) (representation_comp_of_isContinuousMatrixRep A h' ⊤) P fun _ _ => e _
theorem representationField_galois_equivariant (h : isContinuousMatrixRep ρ) (h' : isContinuousMatrixRep σ) {s g : X.Au} {κ : MulAut Q} (ga : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t) (hg : g ∈ A.J) (e : s • V.1 = g • V.1) (o : ∀ u, σ (κ u) = (ρ u).map (X.res s • ·)) :
    cyclotomicScalar (X.res s) • (σ (A.π g) * A.representationField σ V) = (A.representationField ρ V).map (X.res s • ·) * σ (A.π g) := by
  have r := representation_comp_of_isContinuousMatrixRep A h' ⊤
  have k := (fieldNaturality_holds p X hp _ _ _ n _ (representation_comp_of_isContinuousMatrixRep A h ⊤) V.1 V.2).2.1 s
  rw [st, e, th_congr_germ (σ := fun s => σ (A.π s)) (gm_of_rc_of_forall_mem r fun a m => by
    have q := (ga.2 _ (ga.2 a m.1).2.1).2.2
    rw [show s * (s⁻¹ * a * s) * s⁻¹ = a by group] at q
    rw [q, o])] at k
  rw [← k, ← th_smul_mul_eq_mul_th fieldNaturality_holds hp V.2 r ⟨hg, trivial⟩ (mem_Fx_singleton_iff.1 (A.mp.ft hg)), Matrix.smul_mul]
  rfl
theorem tendsto_representationField {I : Type} {𝓕 : Filter I} {τ : I → Q → Matrix (Fin n) (Fin n) ℂ_[p]} (h : isContinuousMatrixRep ρ) (h' : ∀ᶠ a in 𝓕, isContinuousMatrixRep (τ a))
    (t : ∀ i j, TendstoUniformly (fun a u => τ a u i j) (fun u => ρ u i j) 𝓕) (i j : Fin n) : Tendsto (fun a => A.representationField (τ a) V i j) 𝓕 (𝓝 (A.representationField ρ V i j)) := by
  obtain ⟨ε, ε0, H⟩ := smallRepresentationBound_holds p X hp
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ⋂ i, ⋂ j, {u | ‖(ρ u - 1) i j‖ < ε})
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt (((h.1.sub continuous_const).matrix_elem i j).norm) continuous_const) (by simp [h.2.1, ε0])
  obtain ⟨M, H⟩ := H A.t A.B (co_sub A.mp N.toSubgroup) (n + n) (fun _ a => A.mp.ft a.1) V V.2
  refine Metric.tendsto_nhds.2 fun δ δ0 => ?_
  obtain ⟨y, y0, y1⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min one_pos (show 0 < δ / (|M| + 1) by positivity))
  have y2 := norm_pos_iff.1 y0
  filter_upwards [h', eventually_all.2 fun i => eventually_all.2 fun j => Metric.tendstoUniformly_iff.1 (t i j) _ (mul_pos y0 ε0)] with a r w
  let E := finSumFinEquiv (m := n) (n := n)
  have R : isContinuousMatrixRep fun u => (Matrix.fromBlocks (τ a u) (y⁻¹ • (τ a u - ρ u)) 0 (ρ u)).submatrix E.symm E.symm :=
    ⟨(r.1.matrix_fromBlocks ((r.1.sub h.1).const_smul y⁻¹) continuous_const h.1).matrix_submatrix _ _, by simp [r.2.1, h.2.1], fun u v => by
      simp [Matrix.fromBlocks_multiply, r.2.2, h.2.2, mul_sub, sub_mul, smul_sub]⟩
  have a1 := representationField_intertwine A hp V R r ((Matrix.fromCols (y • 1) 1).submatrix id E.symm) fun u => by
    rw [Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromBlocks, ← Matrix.submatrix_id_id (τ a u), ← Equiv.coe_refl, Matrix.submatrix_mul_equiv, Matrix.mul_fromCols]
    simp [smul_smul, y2]
  have a2 := representationField_intertwine A hp V R h ((Matrix.fromCols 0 1).submatrix id E.symm) fun u => by
    rw [Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromBlocks, ← Matrix.submatrix_id_id (ρ u), ← Equiv.coe_refl, Matrix.submatrix_mul_equiv, Matrix.mul_fromCols]
    simp
  have b := H _ (representation_comp_of_isContinuousMatrixRep A R N.toOpenSubgroup) (fun s m i j => by
    have w1 : ∀ i j, ‖(ρ (A.π s) - 1) i j‖ ≤ ε := fun i j => le_of_lt (Set.mem_iInter.1 (Set.mem_iInter.1 (hN m.2) i) j)
    have w2 : ∀ i j, ‖(τ a (A.π s) - ρ (A.π s)) i j‖ ≤ ‖y‖ * ε := fun i j => by simpa [dist_eq_norm, norm_sub_rev] using (w i j (A.π s)).le
    rw [← Matrix.submatrix_one_equiv E.symm, ← Matrix.fromBlocks_one, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
    rcases E.symm i with i | i <;> rcases E.symm j with j | j
    · simpa using ultrametric_norm_add_le_of_le_of_le ((w2 i j).trans (mul_le_of_le_one_left ε0.le (y1.le.trans (min_le_left _ _)))) (w1 i j)
    · simpa [inv_mul_le_iff₀ y0] using w2 i j
    · simpa using ε0.le
    · exact w1 i j) (E (.inl i)) (E (.inr j))
  replace a1 := congrFun (congrFun a1 i) (E (.inr j))
  replace a2 := congrFun (congrFun a2 i) (E (.inr j))
  simp only [Matrix.mul_apply, ← E.sum_comp, Fintype.sum_sum_type] at a1 a2
  simp [Matrix.one_apply] at a1 a2
  rw [dist_eq_norm, ← a1, ← a2, add_sub_cancel_right, norm_mul]
  refine (mul_le_mul_of_nonneg_left (b.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) y0.le).trans_lt ?_
  exact (lt_div_iff₀ (by positivity)).1 (y1.trans_le (min_le_right _ _))
end ProPGrothendieck.HyperbolicCurves
