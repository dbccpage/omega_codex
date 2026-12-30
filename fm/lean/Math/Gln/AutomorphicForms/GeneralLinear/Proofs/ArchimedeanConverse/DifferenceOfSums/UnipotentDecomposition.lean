import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.DifferenceOfSums.CongruenceConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem low {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ≤ f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ε, h0, h⟩ := ih
    refine ⟨min ε (f a), lt_min h0 (hf a), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

theorem exists_rational_approximation (hcru : StrongApproximationOffPlace) (hb : AdelicAnalysis.AdeleComponentProperties k) (hc : AdelicAnalysis.AdelicGLComponentProperties k n) {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1)
    (T : Finset (Pl k)) (M : (Ad k)ˣ) (u : Pl k) (y : G k n) (t₀ : k) (δ : ℝ) (hu : u ∉ T) (hδ : 0 < δ) :
    ∃ t : k, ‖pinf (algebraMap k (Ad k) t)‖ ≤ δ ∧ (∀ v ∈ T, ‖cv v (t - t₀)‖ ≤ ‖pv v M.val‖) ∧
      ∀ v ∉ T, v ≠ u → (gv v y)⁻¹ * x01 n (cv v t) * gv v y ∈ KO v n := by
  have hfin : {v : Pl k | ¬ gv v y ∈ KO v n}.Finite := hc.ae y
  let B : Pl k → ℝ := fun v => 1 + ‖(fun a b => (gv v y)⁻¹.val a b : Fin n → Fin n → v.adicCompletion k)‖ + ‖(fun a b => (gv v y).val a b : Fin n → Fin n → v.adicCompletion k)‖
  have hB : ∀ v, 0 < B v := fun v => by positivity
  have hM : ∀ v, 0 < ‖pv v M.val‖ := fun v => norm_pos_iff.2 ((M.map (pv v).toMonoidHom).ne_zero)
  obtain ⟨ε₀, hε₀, hlow⟩ := low ((T ∪ hfin.toFinset).erase u) (fun v => min ‖pv v M.val‖ (B v * B v)⁻¹)
    (fun v => lt_min (hM v) (inv_pos.2 (mul_pos (hB v) (hB v))))
  obtain ⟨t, a1, a2, a3⟩ := hcru k ((T ∪ hfin.toFinset).erase u) u (fun v => if v ∈ T then cv v t₀ else 0) (min δ ε₀) (lt_min hδ hε₀)
    (Finset.notMem_erase _ _)
  refine ⟨t, a1.trans (min_le_left _ _), fun v hv => ?_, fun v hv hvu => ?_⟩
  · have hS : v ∈ (T ∪ hfin.toFinset).erase u := Finset.mem_erase.2 ⟨fun e => hu (e ▸ hv), Finset.mem_union_left _ hv⟩
    have := a2 v hS
    simp only [if_pos hv] at this
    have e : cv v (t - t₀) = cv v t - cv v t₀ := by simp [ArchimedeanConverse.cv, map_sub]
    rw [e]
    exact this.trans ((min_le_right _ _).trans ((hlow v hS).trans (min_le_left _ _)))
  · by_cases hk : gv v y ∈ KO v n
    · have hS : v ∉ (T ∪ hfin.toFinset).erase u := by
        intro h
        rcases Finset.mem_union.1 (Finset.mem_erase.1 h).2 with h | h
        · exact hv h
        · exact (hfin.mem_toFinset.1 h) hk
      exact (KO v n).mul_mem ((KO v n).mul_mem ((KO v n).inv_mem hk) (elementaryUnipotent_mem_maximalCompact hb hc h0 h1 v _ (a3 v hS hvu))) hk
    · have hS : v ∈ (T ∪ hfin.toFinset).erase u := Finset.mem_erase.2 ⟨hvu, Finset.mem_union_right _ (hfin.mem_toFinset.2 hk)⟩
      have h2 := a2 v hS
      simp only [if_neg hv, sub_zero] at h2
      have h3 : ‖cv v t‖ ≤ (B v * B v)⁻¹ := h2.trans ((min_le_right _ _).trans ((hlow v hS).trans (min_le_right _ _)))
      refine conj_elementaryUnipotent_mem_maximalCompact hb hc h0 h1 v _ _ fun a b => ?_
      have p1 : ‖(gv v y)⁻¹.val a i0‖ ≤ B v := by
        have q1 := norm_le_pi_norm ((fun a b => (gv v y)⁻¹.val a b : Fin n → Fin n → v.adicCompletion k) a) i0
        have q2 := norm_le_pi_norm (fun a b => (gv v y)⁻¹.val a b : Fin n → Fin n → v.adicCompletion k) a
        have q3 := norm_nonneg (fun a b => (gv v y).val a b : Fin n → Fin n → v.adicCompletion k)
        show _ ≤ 1 + _ + _
        linarith
      have p2 : ‖(gv v y).val i1 b‖ ≤ B v := by
        have q1 := norm_le_pi_norm ((fun a b => (gv v y).val a b : Fin n → Fin n → v.adicCompletion k) i1) b
        have q2 := norm_le_pi_norm (fun a b => (gv v y).val a b : Fin n → Fin n → v.adicCompletion k) i1
        have q3 := norm_nonneg (fun a b => (gv v y)⁻¹.val a b : Fin n → Fin n → v.adicCompletion k)
        show _ ≤ 1 + _ + _
        linarith
      rw [norm_mul, norm_mul]
      calc _ ≤ B v * (B v * B v)⁻¹ * B v := by
            have := (hB v).le
            gcongr
        _ = 1 := by have := (hB v).ne'; field_simp

theorem dec (hc : AdelicAnalysis.AdelicGLComponentProperties k n) (T : Finset (Pl k)) (u : Pl k) (y : G k n) (t : k)
    (hK : ∀ v ∉ T, v ≠ u → (gv v y)⁻¹ * x01 n (cv v t) * gv v y ∈ KO v n) :
    ∃ κ : G k n, glInfiniteComponent κ = 1 ∧ (∀ v ∉ T, gv v κ ∈ KO v n) ∧
      rat (x01 n t) * y = jE (x01 n (pinf (algebraMap k (Ad k) t))) * y * κ * finitePlaceEmbedding u ((gv u y)⁻¹ * x01 n (cv u t) * gv u y) := by
  have hf : ∀ v ∉ T, (if v = u then 1 else (gv v y)⁻¹ * x01 n (cv v t) * gv v y) ∈ KO v n := fun v hv => by
    split_ifs with h
    · exact (KO v n).one_mem
    · exact hK v hv h
  obtain ⟨κ, k1, k2⟩ := hc.ex 1 (fun v => if v = u then 1 else (gv v y)⁻¹ * x01 n (cv v t) * gv v y) (by
    rw [Filter.eventually_cofinite]
    exact T.finite_toSet.subset fun v hv => by
      by_contra h
      exact hv (hf v h))
  refine ⟨κ, k1, fun v hv => by rw [k2]; exact hf v hv, ?_⟩
  generalize hs : (gv u y)⁻¹ * x01 n (ArchimedeanConverse.cv u t) * gv u y = s
  refine hc.ext _ _ ?_ fun v => ?_
  · simp only [map_mul, k1, (hc.jE _).1, (hc.jF u _).1, ginf_rat_x01_eq_x01_pinf, mul_one]
  · simp only [map_mul, k2, (hc.jE _).2, gv_rat_x01_eq_x01_cv, one_mul]
    by_cases h : v = u
    · subst h
      rw [if_pos rfl, (hc.jF v _).2.1, ← hs]; simp [mul_assoc]
    · rw [if_neg h, (hc.jF u _).2.2 v h]; simp [mul_assoc]

end GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart
