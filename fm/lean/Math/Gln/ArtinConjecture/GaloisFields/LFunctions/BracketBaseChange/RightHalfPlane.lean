import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z Polynomial Pointwise
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
open ArtinGalois.ZZ

theorem eqOn_countable {U Z : Set ℂ} {f g : ℂ → ℂ} (hU : IsOpen U) (hZ : Z.Countable) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : ∀ z ∉ Z, f z = g z) : Set.EqOn f g U :=
  (Set.EqOn.of_subset_closure (fun z hz => h z hz.2) hf hg Set.inter_subset_left
    ((hZ.dense_compl ℝ).open_subset_closure_inter hU))

theorem half_open (c : ℝ) : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re

theorem small_right {q : ℕ} (hq : 1 < q) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → ‖(q : ℂ) ^ (-(s + a))‖ < ε := by
  have h := tendsto_rpow_atBot_of_base_gt_one (q : ℝ) (by exact_mod_cast hq)
  obtain ⟨b, hb⟩ := eventually_atBot.1 (h.eventually (eventually_lt_nhds hε))
  refine ⟨-a - b, fun s hs => ?_⟩
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  exact hb _ (by simp; linarith)

theorem poly_ne_zero_near {H : ℂ[X]} (h : H.eval 0 ≠ 0) : ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → H.eval t ≠ 0 := by
  obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.1 (H.continuous.continuousAt.eventually_ne h)
  exact ⟨ε, hε, fun t ht => h' (by simpa [dist_zero_right] using ht)⟩

theorem poly_ne_zero_far {H : ℂ[X]} (h : H ≠ 0) : ∃ R > 0, ∀ t : ℂ, R < ‖t‖ → H.eval t ≠ 0 := by
  obtain ⟨R, hR⟩ := (H.roots.toFinset.finite_toSet.image norm).bddAbove
  refine ⟨max R 1, by positivity, fun t ht he => ?_⟩
  have := hR ⟨t, by simp [mem_roots h, IsRoot, he], rfl⟩
  linarith [le_max_left R 1]

theorem inverse_LFactor_eq_polynomial_eval {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (Φ : x.W) :
    ∃ H : ℂ[X], H.eval 0 = 1 ∧ ∀ s, V.WeilDeligneLFactorInv Φ s = H.eval ((x.q : ℂ) ^ (-s)) := by
  obtain ⟨H, hH⟩ := Form.FC.exists_poly V Φ 1
  refine ⟨H, by rw [hH, zero_mul, zero_smul]; exact (congrArg (LinearMap.det (M := V.inertiaInvariantsKerMonodromy) (A := ℂ)) (sub_zero (1 : Module.End ℂ V.inertiaInvariantsKerMonodromy))).trans LinearMap.det_id, fun s => ?_⟩
  rw [Form.FC.linv_eq_det_one_sub_frobenius, hH, mul_one]

theorem inverse_LFactor_entire_ne_zero_far {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (Φ : x.W) :
    Continuous (V.WeilDeligneLFactorInv Φ) ∧ (∀ a : ℝ, ∃ c : ℝ, ∀ s : ℂ, c < s.re → V.WeilDeligneLFactorInv Φ (s + a) ≠ 0) ∧
      ∀ a : ℝ, ∃ c : ℝ, ∀ s : ℂ, c < s.re → V.WeilDeligneLFactorInv Φ (1 - (s + a)) ≠ 0 := by
  obtain ⟨H, h0, hH⟩ := inverse_LFactor_eq_polynomial_eval V Φ
  have hq := Form.FC.one_lt_q x
  refine ⟨?_, fun a => ?_, fun a => ?_⟩
  · rw [show V.WeilDeligneLFactorInv Φ = fun s => H.eval ((x.q : ℂ) ^ (-s)) from funext hH]
    exact H.continuous.comp (continuous_neg.const_cpow (.inl (Form.FC.q_ne x)))
  · obtain ⟨ε, hε, he⟩ := poly_ne_zero_near (H := H) (by simp [h0])
    obtain ⟨c, hc⟩ := small_right hq hε a
    exact ⟨c, fun s hs => hH _ ▸ he _ (hc s hs)⟩
  · obtain ⟨R, hR, he⟩ := poly_ne_zero_far (H := H) (fun e => by simp [e] at h0)
    obtain ⟨c, hc⟩ := small_right hq (inv_pos.2 hR) (a - 1)
    refine ⟨c, fun s hs => hH _ ▸ he _ ?_⟩
    have := hc s hs
    rw [show -(1 - (s + a)) = -(-(s + ((a - 1 : ℝ) : ℂ))) by push_cast; ring, Complex.cpow_neg, norm_inv]
    exact (lt_inv_comm₀ hR (norm_pos_iff.2 fun e => Form.FC.q_ne x (Complex.cpow_eq_zero_iff _ _ |>.1 e).1)).2 this

theorem euler_eval_zero (π : Form) (w : RamanujanSelberg.Pl π.K) : (π.euler w).eval 0 = 1 := by
  obtain ⟨V, hV⟩ := π.exists_isPar w
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  rw [hV.eval_euler hΦ, zero_mul, zero_smul]
  exact (congrArg (LinearMap.det (M := V.inertiaInvariantsKerMonodromy) (A := ℂ)) (sub_zero (1 : Module.End ℂ V.inertiaInvariantsKerMonodromy))).trans LinearMap.det_id

theorem euler_right (π : Form) (w : RamanujanSelberg.Pl π.K) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) ≠ 0 := by
  obtain ⟨ε, hε, he⟩ := poly_ne_zero_near (H := π.euler w) (by simp [euler_eval_zero])
  obtain ⟨c, hc⟩ := small_right (Form.FC.one_lt_q (LocalCorrespondence.lf w)) hε 0
  exact ⟨c, fun s hs => he _ (by simpa using hc s hs)⟩

theorem totallyComplex_of_le₂ {p : ℕ} [Fact p.Prime] (B : Base p) {π : Form} (h : π.G ≤ B.E) : IsOverTotallyComplexField π := fun g hg => by
  have hn : B.E.Normal := Subgroup.normal_of_index_eq_two B.index
  exact B.imaginary (by simpa [mul_assoc] using hn.conj_mem _ (h hg) g⁻¹)

theorem gamma_right (LW : LocWell) {π : Form} (htc : IsOverTotallyComplexField π) (w : RamanujanSelberg.Pl π.K) :
    ∃ c : ℝ, ContinuousOn (π.gamma w) {s : ℂ | c < s.re} ∧ ∀ s : ℂ, c < s.re → π.gamma w s ≠ 0 := by
  obtain ⟨V, V', Φ, -, -, -, -, -, -, hγ, a, m, ha, he⟩ := LW.1 π w htc
  obtain ⟨kV, nV, -⟩ := inverse_LFactor_entire_ne_zero_far V Φ
  obtain ⟨kV', -, nV'⟩ := inverse_LFactor_entire_ne_zero_far V' Φ
  obtain ⟨c₁, h₁⟩ := nV π.x
  obtain ⟨c₂, h₂⟩ := nV' π.x
  have hq0 : ((LocalCorrespondence.lf w).q : ℂ) ≠ 0 := Form.FC.q_ne _
  refine ⟨max c₁ c₂, ?_, fun s hs => ?_⟩
  · refine ContinuousOn.congr ?_ fun s _ => (hγ s).trans (by rw [he])
    refine ContinuousOn.div ?_ (kV'.comp (by fun_prop)).continuousOn fun s hs => h₂ s (le_max_right c₁ c₂ |>.trans_lt hs)
    exact ((continuous_const.mul ((continuous_const.mul continuous_id).neg.const_cpow (.inl hq0))).mul
      (kV.comp (by fun_prop))).continuousOn
  · rw [hγ, he]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ha ?_) (h₁ s (le_max_left c₁ c₂ |>.trans_lt hs)))
      (h₂ s (le_max_right c₁ c₂ |>.trans_lt hs))
    simp [Complex.cpow_eq_zero_iff, hq0]

theorem common_bound {ι : Type*} (s : Finset ι) {P : ι → ℂ → Prop} (h : ∀ i ∈ s, ∃ c : ℝ, ∀ z : ℂ, c < z.re → P i z) :
    ∃ c : ℝ, ∀ z : ℂ, c < z.re → ∀ i ∈ s, P i z := by
  choose! c hc using h
  obtain ⟨b, hb⟩ := (s.finite_toSet.image c).bddAbove
  exact ⟨b, fun z hz i hi => hc i hi z ((hb ⟨i, hi, rfl⟩).trans_lt hz)⟩

theorem gamma_identity (LW : LocWell) {ι κ : Type*} (a : Finset ι) (b : Finset κ) (ρ : ι → Form) (σ : κ → Form)
    (v : ∀ i, RamanujanSelberg.Pl (ρ i).K) (w : ∀ k, RamanujanSelberg.Pl (σ k).K) (hρ : ∀ i, IsOverTotallyComplexField (ρ i)) (hσ : ∀ k, IsOverTotallyComplexField (σ k)) (u : ℂ) {Z : Set ℂ}
    (hZ : Z.Countable) (h : ∀ z ∉ Z, ∏ i ∈ a, (ρ i).gamma (v i) z = u * ∏ k ∈ b, (σ k).gamma (w k) z) :
    ∃ c : ℝ, ∀ z : ℂ, c < z.re → ∏ i ∈ a, (ρ i).gamma (v i) z = u * ∏ k ∈ b, (σ k).gamma (w k) z := by
  choose ca hca hca' using fun i => gamma_right LW (hρ i) (v i)
  choose cb hcb hcb' using fun k => gamma_right LW (hσ k) (w k)
  obtain ⟨A, hA⟩ := (a.finite_toSet.image ca).bddAbove
  obtain ⟨B, hB⟩ := (b.finite_toSet.image cb).bddAbove
  refine ⟨max A B, fun z hz => eqOn_countable (half_open (max A B)) hZ ?_ ?_ h hz⟩
  · exact continuousOn_finset_prod _ fun i hi => (hca i).mono fun s hs =>
      ((hA ⟨i, hi, rfl⟩).trans (le_max_left _ _)).trans_lt hs
  · exact continuousOn_const.mul (continuousOn_finset_prod _ fun k hk => (hcb k).mono fun s hs =>
      ((hB ⟨k, hk, rfl⟩).trans (le_max_right _ _)).trans_lt hs)

end ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
