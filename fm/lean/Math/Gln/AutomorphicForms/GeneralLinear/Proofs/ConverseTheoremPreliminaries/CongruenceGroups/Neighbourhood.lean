import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.Ultrametric

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {K : Type} [NormedField K] {n : ℕ}

theorem uni_one : Uni (1 : GL (Fin n) K) := by
  intro a b _
  simp [Matrix.one_apply]

theorem uni_mul (hM : MatApi K n) {x y : GL (Fin n) K} (hx : Uni x) (hy : Uni y) : Uni (x * y) :=
  ((hM.z0 _).1).2 ((hM.qs 0).2.1 x y ((hM.z0 _).1.1 hx) ((hM.z0 _).1.1 hy))

theorem dec (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (hM : MatApi K n) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (j : ℕ) :
    ∀ x : GL (Fin n) K, IsCongruentToOne ε x → ∃ u b : GL (Fin n) K, IsCongruentToOne ε u ∧ IsCongruentToOne ε b ∧ Uni u ∧ x = u * b ∧
      ∀ a c : Fin n, a < c → n ≤ c.val + j → b.val a c = 0 := by
  induction j with
  | zero =>
    intro x hx
    exact ⟨1, x, kg_one_of_nonneg h0, hx, uni_one, (one_mul _).symm, fun a c _ h => absurd c.2 (by omega)⟩
  | succ j ih =>
    intro x hx
    obtain ⟨u, b, hu1, hb, hU, e, hz⟩ := ih x hx
    by_cases hj : j < n
    · let c0 : Fin n := ⟨n - j - 1, by omega⟩
      let N : Matrix (Fin n) (Fin n) K := of fun a c => if a < c0 ∧ c = c0 then b.val a c0 / b.val c0 c0 else 0
      have hN : ∀ a c, N a c = if a < c0 ∧ c = c0 then b.val a c0 / b.val c0 c0 else 0 := fun _ _ => rfl
      have hNA : ∀ (A : Matrix (Fin n) (Fin n) K) a c, (N * A) a c = N a c0 * A c0 c := by
        intro A a c
        rw [Matrix.mul_apply, Finset.sum_eq_single c0]
        · intro d _ hd; rw [hN, if_neg (fun h => hd h.2), zero_mul]
        · simp
      have hNN : N * N = 0 := by
        ext a c
        rw [hNA, hN c0 c, if_neg (fun h => lt_irrefl _ h.1), mul_zero]; rfl
      let u' : GL (Fin n) K := ⟨1 + N, 1 - N, by rw [add_mul, mul_sub, mul_sub, hNN]; simp,
        by rw [sub_mul, mul_add, mul_add, hNN]; simp⟩
      have d1 : ‖b.val c0 c0‖ = 1 := by
        refine norm_one_of hu (lt_of_le_of_lt ?_ h1)
        have := hb c0 c0
        simpa using this
      have d0 : b.val c0 c0 ≠ 0 := fun h => by rw [h, norm_zero] at d1; exact zero_ne_one d1
      have k' : IsCongruentToOne ε u' := by
        intro a c
        have : u'.val - 1 = N := by simp [u']
        rw [this, hN]
        split_ifs with h
        · rw [norm_div, d1, div_one]
          have := hb a c0
          rwa [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt h.1), sub_zero] at this
        · simpa using h0
      have U' : Uni u' := by
        intro a c hca
        change (1 + N) a c = _
        rw [Matrix.add_apply, hN, if_neg (fun h => absurd (h.2 ▸ hca) (not_le.2 h.1)), add_zero, Matrix.one_apply]
      refine ⟨u * u', u'⁻¹ * b, kg_mul_of_ultrametric hu h0 h1.le hu1 k', kg_mul_of_ultrametric hu h0 h1.le (kg_inv_of_ultrametric hu h0 h1 k') hb, uni_mul hM hU U',
        by rw [e]; group, fun a c hac hc => ?_⟩
      change ((1 - N) * b.val) a c = 0
      rw [sub_mul, one_mul, Matrix.sub_apply, hNA, hN]
      by_cases hcc : c = c0
      · subst hcc
        rw [if_pos ⟨hac, rfl⟩, div_mul_cancel₀ _ d0, sub_self]
      · have hlt : c0 < c := by
          rw [Fin.lt_def]
          have : c.val ≠ c0.val := fun h => hcc (Fin.ext h)
          have h3 : c0.val = n - j - 1 := rfl
          omega
        have h3 : c0.val = n - j - 1 := rfl
        have h4 : n ≤ c.val + j := by rw [Fin.lt_def] at hlt; omega
        rw [hz a c hac h4, hz c0 c hlt h4, mul_zero, sub_zero]
    · exact ⟨u, b, hu1, hb, hU, e, fun a c hac _ => hz a c hac (by omega)⟩

theorem pi_nhd (V : Set (Fin n → Fin n → K)) (z : Fin n → Fin n → K) (hV : V ∈ 𝓝 z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Fin n → Fin n → K, (∀ a b, ‖A a b - z a b‖ ≤ ε) → A ∈ V := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨δ / 2, half_pos hδ, fun A hA => hb ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro a
  rw [dist_pi_lt_iff hδ]
  intro b
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hA a b) (half_lt_self hδ)

theorem mat_nhd (V : Set (Matrix (Fin n) (Fin n) K)) (hV : V ∈ 𝓝 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Matrix (Fin n) (Fin n) K, (∀ a b, ‖(A - 1) a b‖ ≤ ε) → A ∈ V :=
  pi_nhd V (1 : Matrix (Fin n) (Fin n) K) hV

theorem gl_nhd (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (U : Set (GL (Fin n) K)) (hU : U ∈ 𝓝 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ x, IsCongruentToOne ε x → x ∈ U := by
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hs⟩ := hU
  have e1 : Units.embedProduct (Matrix (Fin n) (Fin n) K) 1 = (1, MulOpposite.op 1) := rfl
  rw [e1, nhds_prod_eq, mem_prod_iff] at hV
  obtain ⟨V1, h1, V2, h2, h12⟩ := hV
  obtain ⟨ε1, p1, q1⟩ := mat_nhd V1 h1
  obtain ⟨ε2, p2, q2⟩ := mat_nhd (MulOpposite.op ⁻¹' V2) (MulOpposite.continuous_op.tendsto 1 h2)
  have hp : 0 < min (min ε1 ε2) (1 / 2) := lt_min (lt_min p1 p2) (by norm_num)
  have hl : min (min ε1 ε2) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨min (min ε1 ε2) (1 / 2), hp, hl, fun x hx => hs (h12 ⟨?_, ?_⟩)⟩
  · exact q1 _ fun a b => (hx a b).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact q2 _ fun a b => (kg_inv_of_ultrametric hu hp.le hl hx a b).trans ((min_le_left _ _).trans (min_le_right _ _))

theorem setOf_kg_mem_nhds_one {ε : ℝ} (h0 : 0 < ε) : {x : GL (Fin n) K | IsCongruentToOne ε x} ∈ 𝓝 1 := by
  have hc : ∀ a b : Fin n, Continuous fun x : GL (Fin n) K => ‖(x.val - 1) a b‖ := fun a b =>
    continuous_norm.comp (((Units.continuous_val.sub continuous_const).matrix_elem a b))
  have : {x : GL (Fin n) K | ∀ a b, ‖(x.val - 1) a b‖ < ε} ∈ 𝓝 1 := by
    refine IsOpen.mem_nhds ?_ (fun a b => by simpa using h0)
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_lt (hc a b) continuous_const
  exact mem_of_superset this fun x hx a b => (hx a b).le
end GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods
