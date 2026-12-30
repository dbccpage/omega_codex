import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.RankOneComponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicWeakApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.TwistCentralCharacter
variable {k : Type} [Field k] [NumberField k]

theorem approx (hb : AdeleComponentProperties k) (hs : St_sa) (S : Finset (Pl k)) (a M : (Ad k)ˣ) (ε : ℝ) (hε : 0 < ε) :
    ∃ ξ : kˣ, ‖pinf (a * Units.map (algebraMap k (Ad k)).toMonoidHom ξ).val - 1‖ ≤ ε ∧
      ∀ v ∈ S, ‖pv v (a * Units.map (algebraMap k (Ad k)).toMonoidHom ξ).val - 1‖ < ‖pv v M.val‖ := by
  have hu : ∀ (u : (Ad k)ˣ) (v : Pl k), 0 < ‖pv v u.val‖ := fun u v => by
    rw [norm_pos_iff]; exact (u.isUnit.map (pv v)).ne_zero
  obtain ⟨c, hc, hcS⟩ := pos_lb S (fun v => ‖pv v M.val‖ / ‖pv v a.val‖) fun v _ => div_pos (hu M v) (hu a v)
  have hA : 0 < ‖pinf a.val‖ + 1 := by positivity
  obtain ⟨ξ, h1, h2⟩ := weak_approximation_adele hb hs S (a⁻¹).val (min ε (1 / 2) / (‖pinf a.val‖ + 1)) c
    (div_pos (lt_min hε (by norm_num)) hA) hc
  have h3 : ‖pinf (a.val * algebraMap k (Ad k) ξ) - 1‖ ≤ min ε (1 / 2) := by
    have e : pinf (a.val * algebraMap k (Ad k) ξ) - 1 = -(pinf a.val * (pinf (a⁻¹).val - mixedEmbedding k ξ)) := by
      rw [mul_sub, ← map_mul, Units.mul_inv, map_one, map_mul, (hb.alg ξ).1]; ring
    rw [e, norm_neg]
    calc _ ≤ ‖pinf a.val‖ * ‖pinf (a⁻¹).val - mixedEmbedding k ξ‖ := norm_mul_le _ _
      _ ≤ (‖pinf a.val‖ + 1) * (min ε (1 / 2) / (‖pinf a.val‖ + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  have hξ : ξ ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero, map_zero, zero_sub, norm_neg, norm_one] at h3
    have := h3.trans (min_le_right _ _)
    norm_num at this
  refine ⟨Units.mk0 ξ hξ, h3.trans (min_le_left _ _), fun v hv => ?_⟩
  have e : pv v (a.val * algebraMap k (Ad k) ξ) - 1 = -(pv v a.val * (pv v (a⁻¹).val - algebraMap k _ ξ)) := by
    rw [mul_sub, ← map_mul, Units.mul_inv, map_one, map_mul, (hb.alg ξ).2.1]; ring
  show ‖pv v (a.val * algebraMap k (Ad k) ξ) - 1‖ < _
  rw [e, norm_neg, norm_mul]
  calc _ < ‖pv v a.val‖ * c := by gcongr; exacts [hu a v, h2 v hv]
    _ ≤ ‖pv v a.val‖ * (‖pv v M.val‖ / ‖pv v a.val‖) := by gcongr; exact hcS v hv
    _ = _ := by have := (hu a v).ne'; field_simp

theorem close (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k 1) (hs : St_sa) (χ : (Ad k)ˣ →* ℂ) (S : Finset (Pl k)) (hχ : IsChar χ)
    (hS : ∀ v ∉ S, IsUnramifiedWithValueAt χ v 1) (a : (Ad k)ˣ) (δ : ℝ) (hδ : 0 < δ) : ‖χ a - 1‖ < δ := by
  have hcont : Continuous (ph χ) := hχ.cont.comp GeneralLinearGroup.continuous_det
  have hU : ph χ ⁻¹' Metric.ball 1 δ ∈ 𝓝 (1 : G k 1) :=
    hcont.continuousAt.preimage_mem_nhds (by rw [map_one]; exact Metric.ball_mem_nhds _ hδ)
  obtain ⟨ε, M, hε, hM, hN⟩ := hc.nhd' _ hU
  obtain ⟨ξ, h1, h2⟩ := approx hb hs S a M ε hε
  set a' := a * Units.map (algebraMap k (Ad k)).toMonoidHom ξ with ha'
  have hχa : χ a = ph χ (blockScalarDiagonal 1 a') := by
    show _ = χ (GeneralLinearGroup.det (blockScalarDiagonal 1 a' : G k 1))
    rw [det_dia_one₃, ha', map_mul, hχ.triv, mul_one]
  have hfin : ∀ᶠ v in cofinite, ‖pv v a'.val‖ = 1 ∧ ‖pv v a'.val - 1‖ ≤ ‖pv v M.val‖ := by
    filter_upwards [unit_ae hb a', unit_ae hb M] with v h3 h4
    refine ⟨h3, ?_⟩
    rw [h4, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [h3, norm_neg, norm_one, max_self]
  have hfin' : {v | ¬(‖pv v a'.val‖ = 1 ∧ ‖pv v a'.val - 1‖ ≤ ‖pv v M.val‖)}.Finite := hfin
  set T := hfin'.toFinset with hT
  have hTm : ∀ v, v ∉ T → ‖pv v a'.val‖ = 1 ∧ ‖pv v a'.val - 1‖ ≤ ‖pv v M.val‖ := fun v hv => by
    by_contra hn; exact hv (by rw [hT, Set.Finite.mem_toFinset]; exact hn)
  have hST : ∀ v ∈ T, v ∉ S := fun v hv hvS => by
    rw [hT, Set.Finite.mem_toFinset] at hv
    refine hv ⟨?_, (h2 v hvS).le⟩
    have hlt : ‖pv v a'.val - 1‖ < 1 := (h2 v hvS).trans_le (hM.2.1 v)
    have : pv v a'.val = 1 + (pv v a'.val - 1) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne'), norm_one,
      max_eq_left hlt.le]
  have hKO : ∀ v, (if v ∈ T then 1 else gv v (blockScalarDiagonal 1 a' : G k 1)) ∈ KO v 1 := fun v => by
    split_ifs with hv
    · exact one_mem _
    · exact ko1 hc v _ (by rw [localPart_diagOne_apply]; exact (hTm v hv).1)
  obtain ⟨h', hi, hv'⟩ := hc.ex (glInfiniteComponent (blockScalarDiagonal 1 a' : G k 1)) (fun v => if v ∈ T then 1 else gv v (blockScalarDiagonal 1 a' : G k 1))
    (Eventually.of_forall hKO)
  have hnear : Near Set.univ ε M h' := by
    refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨by rw [hv']; exact hKO v, fun i j => ?_⟩⟩
    · rw [hi, norm_matrix_fin_one, Matrix.sub_apply, infinitePart_diagOne_apply, Matrix.one_apply_eq]; exact h1
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hv']
      split_ifs with hv
      · simp
      · rw [Matrix.sub_apply, localPart_diagOne_apply, Matrix.one_apply_eq]; exact (hTm v hv).2
  have hb1 : ph χ (h'⁻¹ * blockScalarDiagonal 1 a') = 1 := by
    refine fin_supp hc χ T (fun v hv y => character_finiteEmbedding_rank_one_eq_one χ v (hS v (hST v hv)) y) _ ?_ fun v hv => ?_
    · rw [map_mul, map_inv, hi]; simp
    · rw [map_mul, map_inv, hv', if_neg hv]; simp
  have hfac : ph χ (blockScalarDiagonal 1 a') = ph χ h' := by
    have : (blockScalarDiagonal 1 a' : G k 1) = h' * (h'⁻¹ * blockScalarDiagonal 1 a') := by group
    rw [this, map_mul, hb1, mul_one]
  have := hN h' hnear
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
  rw [hχa, hfac]; exact this

theorem main : TwistsAndConjugates.UniformiserAndDetCompatibility → St_bas → St_cmp → St_sa → CharacterWeakApproximation := by
  intro _ hb hc hs k _ _ χ S hχ hS
  ext a
  have h : ‖χ a - 1‖ ≤ 0 := le_of_forall_pos_lt_add fun δ hδ => by
    rw [zero_add]; exact close (hb k) (hc k 1) hs χ S hχ hS a δ hδ
  rw [MonoidHom.one_apply]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

end GeneralLinearForms.Proofs₂.AdelicWeakApproximation
