import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.ConeInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet

namespace GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem isClosed_maximalCompact (hc : St_cmp) (u : Pl k) : IsClosed (KO u m : Set (GL (Fin m) (u.adicCompletion k))) := by
  have : (KO u m : Set (GL (Fin m) (u.adicCompletion k))) = ⋂ a : Fin m, ⋂ b : Fin m, ({y | ‖y.val a b‖ ≤ 1} ∩ {y | ‖(y⁻¹).val a b‖ ≤ 1}) := by
    ext y
    simp only [SetLike.mem_coe, (hc k m).ko u y, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rfl
  rw [this]
  refine isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_
  · exact isClosed_le (continuous_norm.comp (Units.continuous_val.matrix_elem a b)) continuous_const
  · exact isClosed_le (continuous_norm.comp ((Units.continuous_val.comp continuous_inv).matrix_elem a b)) continuous_const

theorem B0_meas (hc : St_cmp) : MeasurableSet (B0 k m) := by
  have : B0 k m = {y | ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2} ∩ ⋂ u, (gv u) ⁻¹' (KO u m : Set (GL (Fin m) (u.adicCompletion k))) := by
    ext y; simp [B0]
  rw [this]
  refine IsClosed.measurableSet (IsClosed.inter ?_ (isClosed_iInter fun u => (isClosed_maximalCompact hc u).preimage ((hc k m).cont.2.2 u)))
  exact isClosed_le (continuous_norm.comp ((Units.continuous_val.comp (hc k m).cont.1).sub continuous_const)) continuous_const

variable [AdeleTopologyProperties k]

theorem compactMean_congr (hc : St_cmp) (u : Pl k) {f g : GL (Fin m) (u.adicCompletion k) → ℂ} (h : ∀ κ ∈ KO u m, f κ = g κ) : mK u f = mK u g := by
  unfold mK
  rw [setIntegral_congr_fun (B0_meas hc) fun y hy => h _ (hy.2 u)]

theorem compactMean_mul_left (hc : St_cmp) (u : Pl k) {d : GL (Fin m) (u.adicCompletion k)} (hd : d ∈ KO u m) (f : GL (Fin m) (u.adicCompletion k) → ℂ) :
    mK u (fun κ => f (d * κ)) = mK u f := by
  unfold mK
  congr 1
  have hpre : (fun y => finitePlaceEmbedding u d * y) ⁻¹' B0 k m = B0 k m := by
    ext y
    simp only [B0, Set.mem_preimage, Set.mem_ofPred_eq, map_mul, ((hc k m).jF u d).1, one_mul]
    refine and_congr_right fun _ => forall_congr' fun w => ?_
    by_cases hw : w = u
    · subst hw; rw [((hc k m).jF w d).2.1]; exact Subgroup.mul_mem_cancel_left _ hd
    · rw [((hc k m).jF u d).2.2 w hw, one_mul]
  have := (measurePreserving_mul_left (Measure.haar : Measure (G k m)) (finitePlaceEmbedding u d)).setIntegral_preimage_emb (measurableEmbedding_mulLeft _)
    (fun y => f (gv u y)) (B0 k m)
  rw [hpre] at this
  rw [← this]
  simp only [map_mul, ((hc k m).jF u d).2.1]

theorem compactMean_mul_const (u : Pl k) (f : GL (Fin m) (u.adicCompletion k) → ℂ) (z : ℂ) : mK u (fun κ => f κ * z) = mK u f * z := by
  unfold mK
  rw [integral_mul_const]; ring

theorem compactMean_eq_zero (hc : St_cmp) (u : Pl k) {f : GL (Fin m) (u.adicCompletion k) → ℂ} (h : ∀ κ ∈ KO u m, f κ = 0) : mK u f = 0 := by
  rw [compactMean_congr hc u (g := fun _ => 0) h]; simp [mK]

theorem compactMean_eq_zero_of_eigenvalue_ne_one (hc : St_cmp) (u : Pl k) {d : GL (Fin m) (u.adicCompletion k)} (hd : d ∈ KO u m) {f : GL (Fin m) (u.adicCompletion k) → ℂ} {z : ℂ}
    (hz : z ≠ 1) (h : ∀ κ ∈ KO u m, f (d * κ) = f κ * z) : mK u f = 0 := by
  have h1 := compactMean_mul_left hc u hd f
  rw [compactMean_congr hc u h, compactMean_mul_const] at h1
  have : mK u f * (z - 1) = 0 := by rw [mul_sub, h1]; ring
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hz)

def ex (l : Fin m → ℤ) : Fin (m + 1) → ℤ := fun j => if h : j.val < m then l ⟨j, h⟩ else 0

theorem box_fin (m : ℕ) (D : ℤ) : {l : Fin m → ℤ | ∀ a b : Fin (m + 1), a.val + 1 = b.val → |ex l a - ex l b| ≤ D}.Finite := by
  by_cases hD : 0 ≤ D
  · refine (Set.finite_Icc (fun _ : Fin m => -(m * D)) (fun _ => m * D)).subset fun l hl => ?_
    have key : ∀ j : ℕ, ∀ a : Fin (m + 1), a.val + j = m → |ex l a| ≤ j * D := by
      intro j
      induction j with
      | zero => intro a ha; simp [ex, show ¬ a.val < m by omega]
      | succ j ih =>
        intro a ha
        have h1 := hl a ⟨a.val + 1, by omega⟩ rfl
        have h2 := ih ⟨a.val + 1, by omega⟩ (by simp <;> omega)
        have h3 := abs_sub_abs_le_abs_sub (ex l a) (ex l ⟨a.val + 1, by omega⟩)
        push_cast; linarith
    have : ∀ a : Fin m, |l a| ≤ m * D := fun a => by
      have h := key (m - a.val) ⟨a.val, by omega⟩ (by simp <;> omega)
      have e : ex l ⟨a.val, by omega⟩ = l a := by simp [ex]
      rw [e] at h
      refine h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hD)
    exact ⟨fun a => (abs_le.1 (this a)).1, fun a => (abs_le.1 (this a)).2⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Set.toFinite _
    · refine Set.Finite.subset Set.finite_empty fun l hl => ?_
      have := hl ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
      exact hD ((abs_nonneg _).trans this)

end GeneralLinearForms.Proofs₂.TorusLaurentExpansion
