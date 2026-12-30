import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology MeasureTheory Polynomial Matrix
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.DimCore

theorem gen_mono {h h' : ℕ} (le : h ≤ h') {a : Multiset ℂ} (g : Gen h' a) : Gen h a :=
  fun n α e κ h0 hs hb => g n α e κ h0 hs fun i => (hb i).trans (by exact_mod_cast le)

theorem exists_list {a : Multiset ℂ} {d : ℕ} (h : a.card = d) : ∃ x : Fin d → ℂ, Finset.univ.val.map x = a := by
  subst h
  induction a using Quotient.inductionOn with
  | _ l => exact ⟨l.get, by
    show Finset.univ.val.map l.get = (l : Multiset ℂ)
    rw [Fin.univ_val_map, List.ofFn_get]⟩

def val (d r : ℕ) (p : (Fin d → Fin r) × (Fin r → Metric.closedBall (0 : ℂ) 1)) : Fin (d + 1) → ℂ :=
  fun j => ∏ i, (((j : ℕ) : ℂ) - (p.2 (p.1 i) : ℂ))

theorem val_closed (d r : ℕ) : IsClosed (Set.range (val d r)) := by
  have : Set.range (val d r) = ⋃ f, Set.range fun y => val d r (f, y) := by
    ext z
    simp only [Set.mem_range, Set.mem_iUnion, Prod.exists]
  rw [this]
  refine isClosed_iUnion_of_finite fun f => (isCompact_range ?_).isClosed
  unfold val
  fun_prop

theorem mem_val {d r : ℕ} {a : Multiset ℂ} (h : a.card = d) (h1 : ∀ z ∈ a, ‖z‖ = 1) :
    (fun j : Fin (d + 1) => ((a.map fun z => X - C z).prod).eval ((j : ℕ) : ℂ)) ∈ Set.range (val d r) ↔ a.toFinset.card ≤ r := by
  have ev (x : Fin d → ℂ) (t : ℂ) : (((Finset.univ.val.map x).map fun z => X - C z).prod).eval t = ∏ i, (t - x i) := by
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod, eval_prod]
    simp
  constructor
  · rintro ⟨⟨f, y⟩, e⟩
    have e1 : ((Finset.univ.val.map fun i => (y (f i) : ℂ)).map fun z => X - C z).prod = (a.map fun z => X - C z).prod := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun j : Fin (d + 1) => ((j : ℕ) : ℂ))
        (fun i j hij => Fin.ext (Nat.cast_injective hij)) (fun j => ?_) ?_
      · rw [ev]
        exact congrFun e j
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, natDegree_multiset_prod_X_sub_C_eq_card, h]
        simp
    have e2 := congrArg roots e1
    rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at e2
    have s : a.toFinset ⊆ Finset.univ.image fun k => (y k : ℂ) := fun z hz => by
      rw [Multiset.mem_toFinset, ← e2] at hz
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (Finset.card_le_card s).trans (Finset.card_image_le.trans (by simp))
  · intro le
    obtain ⟨x, hx⟩ := exists_list h
    obtain ⟨e⟩ : Nonempty (a.toFinset ↪ Fin r) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe, Fintype.card_fin])
    have mem (i) : x i ∈ a.toFinset := Multiset.mem_toFinset.2 (hx ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    refine ⟨(fun i => e ⟨x i, mem i⟩, Function.extend e (fun z => ⟨z.1, by
      rw [mem_closedBall_zero_iff, h1 _ (Multiset.mem_toFinset.1 z.2)]⟩) fun _ => ⟨0, by simp⟩), funext fun j => ?_⟩
    have e0 := ev x ((j : ℕ) : ℂ)
    rw [hx] at e0
    refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) e0.symm
    simp only [e.injective.extend_apply]

variable {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}

theorem card_eig (ρ : URep G d) (g : G) : (eig ρ g).card = d := by
  simp [eig, IsAlgClosed.card_roots_eq_natDegree]

open scoped Matrix.Norms.L2Operator in
theorem norm_eig (ρ : URep G d) (g : G) : ∀ z ∈ eig ρ g, ‖z‖ = 1 := fun _ hz =>
  spectrum.norm_eq_one_of_unitary (𝕜 := ℂ) (ρ g).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz))

theorem charpoly_conj (ρ : URep G d) (g h : G) : (ρ (h * g * h⁻¹)).val.charpoly = (ρ g).val.charpoly := by
  have e : (ρ h⁻¹).val * (ρ (h * g)).val = (ρ g).val := by
    rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]
  rw [map_mul, Submonoid.coe_mul, charpoly_mul_comm, e]

theorem class_fn (ρ : URep G d) {r : ℕ} (hr : 0 < r) :
    ∃ D : C(G, ℝ), (∀ g h, D (h * g * h⁻¹) = D g) ∧ (∀ g, 0 ≤ D g) ∧ ∀ g, D g = 0 ↔ (eig ρ g).toFinset.card ≤ r := by
  have c : Continuous fun g (j : Fin (d + 1)) => (ρ g).val.charpoly.eval ((j : ℕ) : ℂ) := by
    refine continuous_pi fun j => ?_
    simp only [Matrix.eval_charpoly]
    exact (continuous_const.sub (continuous_subtype_val.comp ρ.continuous)).matrix_det
  refine ⟨⟨fun g => Metric.infDist (fun j : Fin (d + 1) => (ρ g).val.charpoly.eval ((j : ℕ) : ℂ)) (Set.range (val d r)),
    (Metric.continuous_infDist_pt _).comp c⟩, fun g h => ?_, fun g => Metric.infDist_nonneg, fun g => ?_⟩
  · simp only [ContinuousMap.coe_mk, charpoly_conj]
  · rw [← mem_val (card_eig ρ g) (norm_eig ρ g), eig,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic _) IsAlgClosed.card_roots_eq_natDegree]
    exact ((val_closed d r).mem_iff_infDist_zero ⟨_, (fun _ => ⟨0, hr⟩, fun _ => ⟨0, by simp⟩), rfl⟩).symm

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

theorem card_eigenvalues_le_of_integral_eq_zero (ρ : URep G d) {r : ℕ} (hr : 0 < r) (H : ∀ F : C(G, ℝ), (∀ g h, F (h * g * h⁻¹) = F g) →
    (∀ g, (eig ρ g).toFinset.card ≤ r → F g = 0) → ∫ g, F g ∂μ = 0) (g : G) : (eig ρ g).toFinset.card ≤ r := by
  obtain ⟨D, h1, h2, h3⟩ := class_fn ρ hr
  have i : Integrable D μ := D.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have := (integral_eq_zero_iff_of_nonneg h2 i).1 (H D h1 fun g => (h3 g).2)
  exact (h3 g).1 (congrFun (Measure.eq_of_ae_eq this D.continuous continuous_const) g)

theorem majorant (σ : URep G d) (hd : 2 ≤ d) {ε : ℝ} (h : μ.real {g | ¬(eig σ g).Nodup} < ε) :
    ∃ F : C(G, ℝ), (∀ g h, F (h * g * h⁻¹) = F g) ∧ (∀ g, 0 ≤ F g ∧ F g ≤ 1) ∧ (∀ g, ¬(eig σ g).Nodup → F g = 1) ∧ ∫ g, F g ∂μ ≤ ε := by
  obtain ⟨D, h1, h2, h3⟩ := class_fn σ (r := d - 1) (by omega)
  have z (g) : D g = 0 ↔ ¬(eig σ g).Nodup := by
    have := Multiset.toFinset_card_le (eig σ g)
    rw [h3, ← Multiset.toFinset_card_eq_card_iff_nodup]
    rw [card_eig] at this ⊢
    omega
  have ms : MeasurableSet {g | ¬(eig σ g).Nodup} := by
    simp only [← z]
    exact (isClosed_eq D.continuous continuous_const).measurableSet
  have c (k : ℕ) : Continuous fun g => (1 + D g)⁻¹ ^ k :=
    ((continuous_const.add D.continuous).inv₀ fun g => (add_pos_of_pos_of_nonneg one_pos (h2 g)).ne').pow k
  have b (k : ℕ) (g) : 0 ≤ (1 + D g)⁻¹ ^ k ∧ (1 + D g)⁻¹ ^ k ≤ 1 := by
    have := h2 g
    exact ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
  have t := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun k g => (1 + D g)⁻¹ ^ k)
    (f := Set.indicator {g | ¬(eig σ g).Nodup} 1) (fun _ => 1) (fun k => (c k).aestronglyMeasurable) (integrable_const _)
    (fun k => .of_forall fun g => by rw [Real.norm_of_nonneg (b k g).1]; exact (b k g).2) (.of_forall fun g => by
      by_cases hg : D g = 0
      · rw [Set.indicator_of_mem (show g ∈ {g | ¬(eig σ g).Nodup} from (z g).1 hg)]
        simp [hg]
      · rw [Set.indicator_of_notMem (show g ∉ {g | ¬(eig σ g).Nodup} from mt (z g).2 hg)]
        have := (h2 g).lt_of_ne' hg
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)))
  rw [integral_indicator_one ms] at t
  obtain ⟨k, hk⟩ := (t.eventually (gt_mem_nhds h)).exists
  refine ⟨⟨_, c k⟩, fun g h => ?_, b k, fun g hg => ?_, hk.le⟩
  · simp only [ContinuousMap.coe_mk, h1]
  · simp [(z g).2 hg]

theorem eq_of_nodup {a c : Multiset ℂ} (n : a.Nodup) (s : a ⊆ c) (e : a.card = c.card) : a = c :=
  Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset n).2 s) e.ge

end UnramifiedPlaces.PotentialAutomorphy.DimCore
