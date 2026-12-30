import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.LowerBoundCommutation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}

theorem extensionEmbedding_diagonal_mul_eq_diagonal (hm : St_mat) (X : Ext k k') (h : m ≤ n) (t : Fin m → (Ad k)ˣ) (t' : Fin n → (Ad k')ˣ)
    (ht : ∀ i, t' (Fin.castLE h i) = X.ιu (t i)) : X.j h (dg t) * tau m t' = dg t' := by
  have e1 : X.j h (dg t) = up h (dg fun i => X.ιu (t i)) := by
    show up h (GeneralLinearGroup.map X.ι (dg t)) = _
    rw [((hm (Ad k) m).map (Ad k') X.ι).2.2.1 t]; rfl
  rw [e1]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul]
  change ((up h (dg fun i => X.ιu (t i))).val *
      diagonal (fun a => (((if a.val < m then 1 else t' a : (Ad k')ˣ)) : Ad k')) : Matrix (Fin n) (Fin n) (Ad k')) i j =
    diagonal (fun a => ((t' a : (Ad k')ˣ) : Ad k')) i j
  rw [mul_diagonal, ((hm (Ad k') n).up m h _).2.2.2.2 i j]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < m
    · have e2 : Fin.castLE h ⟨i.val, hi⟩ = i := Fin.ext rfl
      have := ht ⟨i.val, hi⟩; rw [e2] at this
      rw [dif_pos ⟨hi, hi⟩]; simp [dg, hi, this]
    · rw [dif_neg (fun e => hi e.1)]; simp [hi]
  · rw [diagonal_apply_ne _ hij]
    by_cases e : i.val < m ∧ j.val < m
    · have : (⟨i.val, e.1⟩ : Fin m) ≠ ⟨j.val, e.2⟩ := fun e' => hij (Fin.ext (by simpa using congrArg Fin.val e'))
      rw [dif_pos e]; simp [dg, diagonal_apply_ne _ this]
    · rw [dif_neg e]; simp [hij]

theorem co_lev (hco : St_co1) {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {N : ℕ} (c : K) (S : Set (Pl K)) (M : (Ad K)ˣ)
    (w : AdelicBoundedContinuous K N) (hw : Lev S M w) (g y : G K N) (hy : Near S 0 M y) : co c 0 w (g * y) = co c 0 w g := by
  rw [← (hco K N c).rt 0 w y g]
  congr 1; funext x; exact hw y x hy

theorem off_diagonalGL_mul_extensionEmbedding (hm : St_mat) (hcmp : St_cmp) (hext : ExtensionEmbeddingPropertiesHold) (X : Ext k k') (h : m ≤ n) (S : Set (Pl k))
    (t' : Fin n → (Ad k')ˣ) (ht : ∀ i, ∀ w ∈ placesOver₉ k' S, pv w (t' i).val = 1) (g : GL (Fin m) (EE k)) :
    Off S (dg t' * X.j h (jE g)) := by
  intro w hw
  have e1 : gv w (dg t' : G k' n) = 1 := map_diagonalGL_eq_one hm (pv w) t' fun i => ht i w hw
  rw [map_mul, e1, (hext k k' X m n h).fin w (w.under (𝓞 k)) rfl, ((hcmp k m).jE g).2, map_one, map_one, one_mul]

theorem lev_mono (hext : ExtensionEmbeddingPropertiesHold) (X : Ext k k') (S : Set (Pl k)) (M M₁ : (Ad k)ˣ) (hle : IsIntegralAdele₂ (M * M₁⁻¹).val)
    (w : AdelicBoundedContinuous k' n) (hw : Lev Set.univ (X.ιu M₁) w) : Lev (placesOver₉ k' S) (X.ιu M) w := by
  intro y g hy
  refine hw y g ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans ?_⟩⟩
  have hv' : ‖pv (u.under (𝓞 k)) M.val‖ ≤ ‖pv (u.under (𝓞 k)) M₁.val‖ := by
    have e : M.val = (M * M₁⁻¹).val * M₁.val := by simp
    rw [e, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hle _)
  exact ((hext k k' X 0 0 le_rfl).le u M.val M₁.val).2 hv'

theorem low_of_cont (f : GL (Fin m) (EE k) → ℂ) (hf : ContinuousAt f 1) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ g : GL (Fin m) (EE k), ‖g.val - 1‖ ≤ ε' → ‖f 1‖ / 2 ≤ ‖f g‖ := by
  by_cases h0 : f 1 = 0
  · exact ⟨1, one_pos, fun g _ => by rw [h0, norm_zero, zero_div]; exact norm_nonneg _⟩
  have hr : 0 < ‖f 1‖ / 2 := by have := norm_pos_iff.2 h0; linarith
  have hU : f ⁻¹' Metric.ball (f 1) (‖f 1‖ / 2) ∈ 𝓝 (1 : GL (Fin m) (EE k)) :=
    hf.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have hV := Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds hU
  rw [Units.val_one] at hV
  obtain ⟨r, hr0, hb⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r / 2, by linarith, fun g hg => ?_⟩
  have : g.val ∈ Metric.ball (1 : Matrix (Fin m) (Fin m) (EE k)) r := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  obtain ⟨u, hu, hug⟩ := hb this
  have := Units.ext hug; subst this
  have h2 : ‖f u - f 1‖ < ‖f 1‖ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have h3 := norm_sub_norm_le (f 1) (f u)
  rw [norm_sub_rev] at h2
  linarith

end GeneralLinearForms.Proofs₂.TestFunctionLowerBound
