import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Convergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicGroupComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem usub {K : Type} [NormedField K] [IsUltrametricDist K] (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem trunc (B : AdeleComponentProperties k) {x : Finset (Pl k) → Ad k} {x0 : Ad k} (h0 : ∀ T, pinf (x T) = pinf x0)
    (h1 : ∀ T w, w ∈ T → pv w (x T) = pv w x0) (h2 : ∀ T w, w ∉ T → ‖pv w (x T) - pv w x0‖ ≤ 1) :
    Tendsto x atTop (𝓝 x0) := by
  refine tend_ad B fun ε hε N hN => ?_
  have hfin := Filter.eventually_cofinite.1 (B.ae (algebraMap k (Ad k) (N : k)⁻¹))
  filter_upwards [Filter.eventually_ge_atTop hfin.toFinset] with T hT
  refine small B hN _ ?_ fun w => ?_
  · rw [map_sub, h0, sub_self, norm_zero, zero_mul]; exact hε.le
  · by_cases hw : w ∈ T
    · rw [map_sub, h1 T w hw, sub_self, norm_zero, zero_mul]; exact zero_le_one
    · have hw' : ‖pv w (algebraMap k (Ad k) (N : k)⁻¹)‖ ≤ 1 := by
        by_contra hc; exact hw (hT (hfin.mem_toFinset.2 hc))
      rw [(B.alg _).2.1 w] at hw'
      rw [map_sub]; exact mul_le_one₀ (h2 T w hw) (norm_nonneg _) hw'

theorem f_lev (B : AdeleComponentProperties k) (S : Set (Pl k)) (M : (Ad k)ˣ) (φ : G k n → ℂ) (hφ : Continuous φ)
    (hS : ∀ v ∈ S, Lev {v} M φ) : Lev S M φ := by
  intro y g hy
  have hy1 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
  have hz : ∀ T : Finset (Pl k), ∃ z : G k n, glInfiniteComponent z = 1 ∧ ∀ w, gv w z = if w ∈ T then gv w y else 1 := fun T =>
    f_ex B 1 _ (Eventually.of_forall fun w => by split_ifs; exacts [(hy.2.2 w).1, one_mem _])
  choose z hz0 hzv using hz
  have nearv : ∀ v, Near {v} 0 M (finitePlaceEmbedding v (gv v y) : G k n) := fun v => by
    refine ⟨?_, fun w hw => (components_finiteEmbeddingGL B v _).2.2 w hw, fun w => ?_⟩
    · rw [(components_finiteEmbeddingGL B v _).1, Units.val_one, sub_self, norm_zero]
    · by_cases hw : w = v
      · subst hw; rw [(components_finiteEmbeddingGL B w _).2.1]; exact hy.2.2 w
      · rw [(components_finiteEmbeddingGL B v _).2.2 w hw]; exact ⟨one_mem _, fun a b => by simp⟩
  have step : ∀ T : Finset (Pl k), φ (g * z T) = φ g := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : z ∅ = 1 := adelicGL_ext_components B (by rw [hz0, map_one]) fun w => by rw [hzv, map_one]; simp
      rw [this, mul_one]
    | insert a T ha ih =>
      have e : z (insert a T) = z T * finitePlaceEmbedding a (gv a y) := adelicGL_ext_components B (by rw [hz0, map_mul, hz0, (components_finiteEmbeddingGL B a _).1, mul_one])
        fun w => by
          rw [map_mul, hzv, hzv]
          by_cases hw : w = a
          · subst hw; rw [(components_finiteEmbeddingGL B w _).2.1, if_pos (Finset.mem_insert_self _ _), if_neg ha, one_mul]
          · rw [(components_finiteEmbeddingGL B a _).2.2 w hw, mul_one]; simp [Finset.mem_insert, hw]
      rw [e, ← mul_assoc]
      by_cases haS : a ∈ S
      · rw [hS a haS _ _ (nearv a), ih]
      · rw [hy.2.1 a haS, map_one, mul_one, ih]
  have e1 : ∀ w : Pl k, (1 : GL (Fin n) (w.adicCompletion k)).inv = 1 := fun w => rfl
  have e2 : (1 : GL (Fin n) (EE k)).inv = 1 := rfl
  have tend : Tendsto z atTop (𝓝 y) := by
    refine tend_G (fun a b => trunc B (fun T => ?_) (fun T w hw => ?_) (fun T w hw => ?_))
      (fun a b => trunc B (fun T => ?_) (fun T w hw => ?_) (fun T w hw => ?_))
    · rw [← infiniteComponent_val_apply, ← infiniteComponent_val_apply, hz0, hy1]
    · rw [← localComponent_val_apply₂, ← localComponent_val_apply₂, hzv, if_pos hw]
    · rw [← localComponent_val_apply₂, ← localComponent_val_apply₂, hzv, if_neg hw, Units.val_one]
      exact (usub _ _).trans (max_le (one_le a b) ((mem_integralGL_iff_norm_entries_le_one₂ B w _).1 (hy.2.2 w).1 a b).1)
    · rw [← ginf_inv_apply_eq_pinf, ← ginf_inv_apply_eq_pinf, hz0, hy1]
    · rw [← localComponent_inv_apply, ← localComponent_inv_apply, hzv, if_pos hw]
    · rw [← localComponent_inv_apply, ← localComponent_inv_apply, hzv, if_neg hw, e1]
      exact (usub _ _).trans (max_le (one_le a b) ((mem_integralGL_iff_norm_entries_le_one₂ B w _).1 (hy.2.2 w).1 a b).2)
  have t1 : Tendsto (fun T => φ (g * z T)) atTop (𝓝 (φ (g * y))) := (hφ.tendsto _).comp (tendsto_const_nhds.mul tend)
  simp only [step] at t1
  exact (tendsto_nhds_unique t1 tendsto_const_nhds)

end GeneralLinearForms.Proofs₂.AdelicGroupComponents
