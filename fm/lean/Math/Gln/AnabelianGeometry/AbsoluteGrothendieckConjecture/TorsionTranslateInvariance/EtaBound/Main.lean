import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex

namespace AbsoluteGrothendieck.W72.Eta
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem et_level {t : ℝ} (ht : 0 < t) : ∃ k : ℕ, (∀ a : ℤ_[p], ‖a‖ ≤ t → (p : ℤ_[p]) ^ k ∣ a) ∧
    (p : ℝ) ^ (-(k : ℝ)) ≤ p * t := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_cases h1 : t ≤ 1
  · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one ht h1 (inv_pos.mpr (by positivity : (0 : ℝ) < p))
      (inv_lt_one_of_one_lt₀ hp)
    refine ⟨k, fun a ha => ?_, ?_⟩
    · rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
      refine ha.trans (hk2.trans (le_of_eq ?_))
      rw [zpow_neg, zpow_natCast, inv_pow]
    · rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
      rw [pow_succ, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at hk1
      linarith
  · refine ⟨0, fun a _ => by simp, ?_⟩
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero]
    nlinarith

variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'}

theorem et_diff (s : Step z z') {μ : ℝ} (hμ : 0 ≤ μ) (hc : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ)
    (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  classical
  have h1 : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, Pt.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [h1, Pt.β, ← Finset.sum_add_sum_compl (Finset.univ.map s.ι), add_sub_cancel_left]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun l hl => ?_
  rw [norm_mul, et_θ_norm, one_mul, z'.G.io_norm]
  exact et_form_le _ _ hμ (hc l (by simpa using hl))

theorem et_ev (hC : ClassesOfPoint p) {x : z.G.CC} (hx : z.Cl x) :
    ∃ x0, isAlgebraicOverSubfield z.G.FF x0 ∧ ∀ σ : z.G.De, σ.1 x0 = x0 → σ ∈ et_St z x := by
  obtain ⟨-, -, -, -, L, x0, F, hL, -, h, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  exact ⟨x0, ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩, fun σ hσ => (h σ).mp (et_fix z.G hL σ hσ)⟩

theorem et_ev' (hC : ClassesOfPoint p) {x : z.G.CC} (hx : z.Cl x) : z.G.HoldsOnOpenGaussSubgroup (· ∈ et_St z x) := by
  obtain ⟨x0, h1, h2⟩ := et_ev hC hx
  exact ⟨{x0}, fun s hs => Finset.mem_singleton.mp hs ▸ h1, fun σ hσ => h2 σ (hσ _ (Finset.mem_singleton_self _))⟩

theorem et_bound (hC : ClassesOfPoint p) (hF : EtaBoundByIndex p) {x : z.G.CC} (hx : z.Cl x) (i : Fin M.h)
    (l : Fin (M.d + 1)) : ‖z.eta x i l‖ ≤ (p : ℝ) ^ (9 * (M.R : ℝ)) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc, hc'⟩ := (hC X M z).2.1
  obtain ⟨f, hf⟩ := et_orbit z hC hx
  have hi : (et_St z x).index ≤ M.R := by simpa using et_idx _ f hf
  have := hF.2 _ _ z.G (et_St z x) (z.P x) 0 (et_ev' hC hx) ((hC X M z).2.2.2.2.2.2.2.2 x hx).1
    (fun σ hσ τ hτ => et_P_mul z (et_inj z hc hc') hσ hτ) (fun σ _ i => by simp) i l
  refine this.trans (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
  have : ((et_St z x).index : ℝ) ≤ M.R := by exact_mod_cast hi
  simp only [Nat.cast_zero, sub_zero]
  linarith

theorem eta_main (p : ℕ) [Fact p.Prime] : EtaBoundReduction p := by
  classical
  intro hH hN hF hC X M M' z
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc, hc'⟩ := (hC X M z).2.1
  refine ⟨(p : ℝ) ^ (9 * ((M'.R * M.R : ℕ) : ℝ)) * p / c, (p : ℝ) ^ (9 * (M'.R : ℝ)), by positivity, ?_⟩
  intro z' s μ hμ hl x' κ hx' hκ hd
  obtain ⟨c1, hc1, hc1'⟩ := (hC X M' z').2.1
  obtain ⟨⟨π0, hπ0⟩, hN2⟩ := hN _ _ M.h z.G z'.G 1 (fun l k => if l = s.ι k then 1 else 0) s.φ s.φ_norm
    (fun a => (s.mapCompEmbedding a).trans (congrArg z'.G.io (one_smul (padicAbsGaloisGroup p) a).symm)) (fun k => by simp [s.φ_θ, apply_ite z'.G.io])
  have hG : z.G.IsContinuousHomOnOpenSubgroup (z.P κ) := ((hC X M z).2.2.2.2.2.2.2.2 κ hκ).1
  have hG' : z'.G.IsContinuousHomOnOpenSubgroup (z'.P x') := ((hC X M' z').2.2.2.2.2.2.2.2 x' hx').1
  obtain ⟨hP0, hP0'⟩ := hN2 π0 hπ0 _ hG
  have hmul : ∀ a b, π0 (a * b) = π0 a * π0 b := fun a b => Subtype.ext (RingEquiv.ext fun y =>
    s.φ.injective (by
      show _ = s.φ ((π0 a).1 ((π0 b).1 y))
      rw [hπ0, hπ0, hπ0]; rfl))
  let π1 : z'.G.De →* z.G.De := MonoidHom.mk' π0 hmul
  let W : Subgroup z'.G.De := et_St z' x' ⊓ (et_St z κ).comap π1
  have hW : W.index ≤ M'.R * M.R := by
    obtain ⟨f, hf⟩ := et_orbit z hC hκ
    obtain ⟨f', hf'⟩ := et_orbit z' hC hx'
    have := et_idx W (fun τ => (f' τ, f (π1 τ))) fun a b hab =>
      ⟨hf' a b (congrArg Prod.fst hab), by
        show π1 (a⁻¹ * b) ∈ et_St z κ
        rw [map_mul, map_inv]; exact hf _ _ (congrArg Prod.snd hab)⟩
    simpa using this
  have hEv : z'.G.HoldsOnOpenGaussSubgroup (· ∈ W) := by
    refine et_ev_and z'.G (et_ev' hC hx') ?_
    obtain ⟨x0, ⟨q, hq0, hq1, hq2⟩, h2⟩ := et_ev hC hκ
    refine ⟨{s.φ x0}, fun y hy => Finset.mem_singleton.mp hy ▸ ⟨q.map s.φ, Polynomial.map_ne_zero hq0,
      fun n => ?_, ?_⟩, fun τ hτ => h2 _ (s.φ.injective ?_)⟩
    · rw [Polynomial.coeff_map]
      exact gaussField_map_mem_subfield z.G z'.G s.φ s.φ_norm s.mapCompEmbedding (fun j => s.φ_θ j ▸ et_θ_mem z'.G _) (hq1 n)
    · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hq2, map_zero]
    · exact (hπ0 τ x0).trans (hτ _ (Finset.mem_singleton_self _))
  obtain ⟨hA, hA'⟩ := ((hH _ _ z'.G).2.1 _ hG').2.2.2.1 _ s.π
  obtain ⟨hB, hB'⟩ := ((hH _ _ z'.G).2.1 _ hP0).2.2.2.1 _ (-LinearMap.id)
  obtain ⟨hQ, hQ'⟩ := ((hH _ _ z'.G).2.1 _ hA).2.2.1 _ hB
  obtain ⟨k, hk, hk'⟩ := et_level (p := p) (div_pos hμ hc)
  have hb := hF.2 _ _ z'.G W _ k hEv hQ (fun σ hσ τ hτ => by
      simp only [Pi.add_apply, LinearMap.neg_apply, LinearMap.id_apply]
      rw [et_P_mul z' (et_inj z' hc1 hc1') hσ.1 hτ.1, hmul, et_P_mul z (et_inj z hc hc') (σ := π0 σ) (τ := π0 τ) hσ.2 hτ.2, map_add]
      abel)
    (fun τ hτ i => by
      refine hk _ ((norm_le_pi_norm _ i).trans ?_)
      rw [le_div_iff₀ hc, mul_comm]
      refine (hc' _).trans ?_
      simp only [Pi.add_apply, LinearMap.neg_apply, LinearMap.id_apply]
      have e1 : z.β (z.P κ (π0 τ)) = (π0 τ).1 κ - κ := et_P z hτ.2
      rw [← s.φ_norm, ← sub_eq_add_neg, et_sub, e1, map_sub, map_sub, hπ0]
      have e2 := et_diff s hμ.le hl (z'.P x' τ)
      rw [et_P z' hτ.1] at e2
      have e3 : ‖τ.1 (x' - s.φ κ)‖ ≤ μ := (τ.2.1 _).trans_le hd
      have e4 : s.φ (z.β (s.π (z'.P x' τ))) - (τ.1 (s.φ κ) - s.φ κ) =
          -(τ.1 x' - x' - s.φ (z.β (s.π (z'.P x' τ)))) + (τ.1 (x' - s.φ κ) + -(x' - s.φ κ)) := by
        rw [map_sub]; ring
      rw [e4]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) ?_)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e3 (by rwa [norm_neg])))
  have hchi : chi p (1 : padicAbsGaloisGroup p) = 1 := by simp [chi]
  have key : ∀ i l, ‖s.πC (fun i' => z'.eta x' i' l) i -
      ∑ k, s.φ (z.eta κ i k) * z'.G.io (if l = s.ι k then 1 else 0)‖ ≤
      (p : ℝ) ^ (9 * ((M'.R * M.R : ℕ) : ℝ)) * p / c * μ := by
    intro i l
    have h1 := hb i l
    have h2 := hP0' i l
    rw [hchi, map_one, one_mul] at h2
    have h3 : z'.G.hy (fun σ => (-LinearMap.id : M.B →ₗ[ℤ_[p]] M.B) (z.P κ (π0 σ))) i l =
        - z'.G.hy (fun τ => z.P κ (π0 τ)) i l := by
      rw [hB' i l]
      simp [Pi.single_apply, apply_ite z'.G.zp]
    rw [hQ', Pi.add_apply, Pi.add_apply, hA', h3, h2, ← sub_eq_add_neg] at h1
    refine h1.trans ?_
    have h4 : (W.index : ℝ) ≤ ((M'.R * M.R : ℕ) : ℝ) := by exact_mod_cast hW
    calc (p : ℝ) ^ (9 * ((W.index : ℝ) - 1) - k) ≤ (p : ℝ) ^ (9 * ((M'.R * M.R : ℕ) : ℝ) + -(k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)
      _ ≤ (p : ℝ) ^ (9 * ((M'.R * M.R : ℕ) : ℝ)) * (p * (μ / c)) := by
          rw [Real.rpow_add (by positivity)]
          exact mul_le_mul_of_nonneg_left hk' (by positivity)
      _ = _ := by ring
  refine ⟨fun i j => ?_, fun i l hl' => ?_, fun i l => et_bound hC hF hx' i l⟩
  · simpa [apply_ite z'.G.io] using key i (s.ι j)
  · have h0 : ∀ k, l ≠ s.ι k := fun k h => hl' ⟨k, h.symm⟩
    simpa [h0] using key i l
end
end AbsoluteGrothendieck.W72.Eta
