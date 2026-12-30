import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.AdelicInclusion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactAveragingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

theorem fin_idx {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K N : Subgroup G) {C V : Set G}
    (hC : IsCompact C) (hK : ∀ x ∈ K, x ∈ C) (hV : V ∈ 𝓝 (1 : G)) (h : ∀ x ∈ K, x ∈ V → x ∈ N) :
    Finite (K ⧸ N.subgroupOf K) := by
  obtain ⟨W, hW1, hWV⟩ : ∃ W ∈ 𝓝 (1 : G), ∀ a ∈ W, ∀ b ∈ W, a⁻¹ * b ∈ V := by
    have hc : Continuous fun p : G × G => p.1⁻¹ * p.2 := continuous_fst.inv.mul continuous_snd
    have h1 : Tendsto (fun p : G × G => p.1⁻¹ * p.2) (𝓝 ((1 : G), (1 : G))) (𝓝 1) := by
      simpa using hc.tendsto ((1 : G), (1 : G))
    have h2 := h1 hV
    rw [nhds_prod_eq] at h2
    obtain ⟨W1, h1', W2, h2', hsub⟩ := Filter.mem_prod_iff.1 h2
    exact ⟨W1 ∩ W2, inter_mem h1' h2', fun a ha b hb => hsub (Set.mk_mem_prod ha.1 hb.2)⟩
  obtain ⟨t, _, ht⟩ := hC.elim_nhds_subcover (fun x => {y | x⁻¹ * y ∈ W}) fun x _ => by
    have hc : Continuous fun y : G => x⁻¹ * y := continuous_const.mul continuous_id
    have := hc.tendsto x
    rw [inv_mul_cancel] at this
    exact this hW1
  have ex : ∀ q : K ⧸ N.subgroupOf K, ∃ x : t, (x : G)⁻¹ * ((q.out : K) : G) ∈ W := fun q => by
    have := ht (hK _ (q.out : K).2)
    simp only [Set.mem_iUnion] at this
    obtain ⟨x, hx, hxw⟩ := this
    exact ⟨⟨x, hx⟩, hxw⟩
  choose f hf using ex
  refine Finite.of_injective f fun q q' e => ?_
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq, Subgroup.mem_subgroupOf]
  refine h _ (q.out⁻¹ * q'.out : K).2 ?_
  have := hWV _ (hf q) _ (e ▸ hf q')
  simpa [mul_assoc] using this

theorem mean_eq {H : Type} [Group H] (K N : Subgroup H) [Fintype (K ⧸ N.subgroupOf K)] (φ : H → ℂ)
    (hφ : ∀ x ∈ K, ∀ n ∈ N, φ (x * n) = φ x) (x : H) (hx : x ∈ K) :
    ∑ q : K ⧸ N.subgroupOf K, φ (x * ((q.out : K) : H)) = ∑ q : K ⧸ N.subgroupOf K, φ ((q.out : K) : H) := by
  rw [← Equiv.sum_comp (MulAction.toPerm (⟨x, hx⟩ : K)) fun q : K ⧸ N.subgroupOf K => φ ((q.out : K) : H)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : (((⟨x, hx⟩ : K) • q).out : K ⧸ N.subgroupOf K) = (((⟨x, hx⟩ : K) * q.out : K) : K ⧸ N.subgroupOf K) := by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
  have h2 := hφ _ ((⟨x, hx⟩ : K) • q).out.2 _ h1
  simp only [MulAction.toPerm_apply]
  rw [← h2]
  congr 1
  simp

theorem act_sum {H ι : Type} [Group H] (s : Finset ι) (y : ι → H) (w : ι → ℂ) (F : H → ℂ) (g : H) :
    act (∑ i ∈ s, Finsupp.single (y i) (w i)) F g = ∑ i ∈ s, w i * F (g * y i) := by
  unfold act
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (zero_mul _)

theorem supp_sum {H ι : Type} [Group H] (s : Finset ι) (y : ι → H) (w : ι → ℂ) {z : H}
    (hz : z ∈ (∑ i ∈ s, Finsupp.single (y i) (w i)).support) : ∃ i ∈ s, z = y i := by
  have := Finsupp.support_finsetSum hz
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 this
  exact ⟨i, hi, Finset.mem_singleton.1 (Finsupp.support_single_subset h)⟩

theorem blk {R : Type} [CommRing R] {m : ℕ} (hM : St_mat) (h0 : 0 < m) {h : GL (Fin m) R} {b η : GL (Fin (m + 1)) R}
    (hb : Uni b) (e : up m.le_succ h = b * η) : ∃ (n a : GL (Fin m) R) (x : Fin m → R), Uni n ∧ h = n * a ∧
      η = col m x * up m.le_succ a ∧ sup 0 b = sup 0 n - lastEntry x := by
  have A := hM R (m + 1)
  have A' := hM R m
  have q1 : IsUnipotentFromRow m (up m.le_succ h : GL (Fin (m + 1)) R) := ((A.up m m.le_succ h).2.1 m le_rfl).2 (A'.z0 h).2.2.2.2.1
  have qb : IsUnipotentFromRow m b := GeneralLinearForms.Proofs₂.MirabolicTowerExpansion.mirabolic_zs A ((A.z0 b).2.1.1 hb)
  have qη : IsUnipotentFromRow m η := by
    have : η = b⁻¹ * up m.le_succ h := by rw [e, inv_mul_cancel_left]
    rw [this]; exact (A.qs m).2.1 _ _ ((A.qs m).2.2 _ qb) q1
  obtain ⟨y, a, hy, rfl⟩ := (A.qz m m.le_succ η).1 qη
  obtain ⟨x, y', hy', rfl⟩ := A.zc m y hy
  obtain rfl : y' = 1 := (A.z0 y').2.2.2.1.1 hy'
  rw [one_mul] at e hy ⊢
  have e2 : up m.le_succ (h * a⁻¹) = b * col m x := by
    rw [map_mul, map_inv, e]; group
  have un : Uni (h * a⁻¹) := by
    have u1 : Uni (b * col m x) := (A.z0 _).2.1.2 ((A.zs 0).2.1 _ _ ((A.z0 b).2.1.1 hb)
      ((A.z0 _).2.1.1 hy.1))
    rw [← e2] at u1
    exact (A'.z0 _).1.2 (((A.up m m.le_succ _).2.1 0 (Nat.zero_le _)).1 ((A.z0 _).1.1 u1))
  refine ⟨h * a⁻¹, a, x, un, by group, rfl, ?_⟩
  have e3 := A.sup 0 b (col m x) hb hy.1
  rw [← e2, (A.up m m.le_succ _).2.2.2.1 0, (A.col m x 0).2.2 0, if_pos ⟨h0, Nat.lt_succ_self m⟩] at e3
  rw [e3]; ring

end GeneralLinearForms.Proofs₂.CompactAveragingTheorem
