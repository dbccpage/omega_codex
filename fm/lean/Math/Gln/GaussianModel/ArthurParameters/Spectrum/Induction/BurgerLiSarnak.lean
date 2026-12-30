import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.BorelSection

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArthurParameters.Spectrum.Induce
open MeasureTheory Filter Arithmetic
open scoped ENNReal
variable {G : Type} [Group G] [MeasurableSpace G]

structure IsWeight (Λ : Subgroup G) (w : G → ℝ≥0∞) : Prop where
  measurable : Measurable w
  sum (g) : ∑' γ : Λ, w (g * γ) = 1

variable {Γ Λ J : Subgroup G} {w F : G → ℝ≥0∞}

theorem IsWeight.tsum_mul (h : IsWeight Λ w) (le : Λ ≤ Γ) (inv : ∀ g, ∀ γ ∈ Λ, F (g * γ) = F g) (g) :
    ∑' γ : Γ, w (g * γ) * F (g * γ) = ∑' q : Γ ⧸ Λ.subgroupOf Γ, F (g * q.out) := by
  let f (p : (Γ ⧸ Λ.subgroupOf Γ) × Λ) : Γ := p.1.out * Subgroup.inclusion le p.2
  have mk (p) : QuotientGroup.mk (f p) = p.1 := (QuotientGroup.mk_mul_of_mem _ (by exact p.2.2)).trans p.1.out_eq'
  have bij : f.Bijective := by
    refine ⟨fun p q e => ?_, fun γ => ⟨(γ, ⟨_, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (γ : Γ ⧸ Λ.subgroupOf Γ).out_eq')⟩), by exact mul_inv_cancel_left _ γ⟩⟩
    have : p.1 = q.1 := by rw [← mk, e, mk]
    exact Prod.ext this (by simpa [f, this] using e)
  rw [← (Equiv.ofBijective f bij).tsum_eq, ENNReal.tsum_prod']
  simp [f, ← mul_assoc, inv, ENNReal.tsum_mul_right, h.sum]

theorem IsWeight.lintegral [MeasurableMul G] [Countable Λ] (h : IsWeight Λ w) (ν : Measure G) [ν.IsMulRightInvariant] {u} (m : Measurable u) :
    ∫⁻ g, w g * ∑' γ : Λ, u (g * γ) ∂ν = ∫⁻ g, u g ∂ν := by
  have := h.measurable
  conv_rhs => enter [2, g]; rw [← one_mul (u g), ← h.sum g, ← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun _ => Measurable.aemeasurable (by fun_prop), lintegral_tsum fun _ => Measurable.aemeasurable (by fun_prop), ← (Equiv.inv Λ).tsum_eq]
  exact tsum_congr fun γ => (lintegral_mul_right_eq_self _ γ.1).symm.trans (by simp)

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]

theorem exists_weight (closed : IsClosed (Λ : Set G)) : ∃ w, IsWeight Λ w := by
  classical
  obtain ⟨r, m, h⟩ := exists_retraction closed
  exact ⟨fun g => if r g = 1 then 1 else 0, .ite (m (.singleton 1)) measurable_const measurable_const, by simp [h, mul_eq_one_iff_eq_inv']⟩

variable [DiscreteTopology Γ] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))

theorem lintegral_cover_le (compact : IsCompact (J : Set G)) (le : Λ ≤ Γ) (h : IsWeight Λ w) {I : Type} [Fintype I] (z : I → ℂ) (a : I → G) {c}
    (bound : ∀ φ : G ⧸ Γ → ℂ, Measurable φ → (∀ k ∈ J, ∀ ω, φ (k • ω) = φ ω) →
      ∫⁻ ω, ‖∑ i, z i * φ (a i • ω)‖ₑ ^ 2 ∂μ ≤ c * ∫⁻ ω, ‖φ ω‖ₑ ^ 2 ∂μ)
    {θ : G → G} (mθ : Measurable θ) (θJ : ∀ k ∈ J, ∀ g, θ (k * g) = θ g) (θa : ∀ i g, θ (a i * g) = θ g)
    (sep : ∀ g, ∀ γ ∈ Γ, θ (g * γ) = θ g ↔ γ ∈ Λ)
    {Φ : G → ℂ} (mΦ : Measurable Φ) (left : ∀ k ∈ J, ∀ g, Φ (k * g) = Φ g) (right : ∀ g, ∀ γ ∈ Λ, Φ (g * γ) = Φ g) :
    ∫⁻ g, w g * ‖∑ i, z i * Φ (a i * g)‖ₑ ^ 2 ∂lift μ ≤ c * ∫⁻ g, w g * ‖Φ g‖ₑ ^ 2 ∂lift μ := by
  classical
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have mw := h.measurable
  obtain ⟨p, mp, pJ, above, onto⟩ : ∃ p : ℕ → G ⧸ Γ → G, (∀ n, Measurable (p n)) ∧ (∀ k ∈ J, ∀ n ω, p n (k • ω) = p n ω) ∧
      (∀ n (g : G), ∃ k ∈ J, ∃ γ : Γ, p n g = k * (g * γ)) ∧ ∀ g : G, ∃ n, θ (p n g) = θ g := by
    obtain ⟨s, ms, mem, inv⟩ := exists_doubleCoset_section compact (Subgroup.isClosed_of_discreteTopology (U := Γ))
    obtain ⟨e, surj⟩ := exists_surjective_nat Γ
    have eq (g : G) : s (sec Γ g) = s g := by simpa using inv g 1 (one_mem _) _ (QuotientGroup.eq.1 (mk_sec (g : G ⧸ Γ)).symm)
    refine ⟨fun n ω => s (sec Γ ω) * e n, fun n => by fun_prop, fun k m n => Quotient.ind fun g => ?_, fun n g => ?_, fun g => ?_⟩
    · exact congrArg (· * _) ((eq (k * g)).trans (by simpa [eq] using inv g k m 1 (one_mem _)))
    all_goals obtain ⟨k, m, γ, r, f⟩ := mem g
    · exact ⟨k, m, ⟨γ, r⟩ * e n, by simp [eq, f, mul_assoc]⟩
    · exact (surj ⟨γ, r⟩⁻¹).imp fun n q => by simp [eq, f, q, θJ k m]
  obtain ⟨code, mc, inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated G
  let col (m : ℕ) (g : G) (j : Fin m) := code (θ g) j
  have mcol (m κ) : MeasurableSet {g | col m g = κ} := (show Measurable (col m) by fun_prop) (.singleton κ)
  have fine (g g') : ∀ᶠ m in atTop, col m g = col m g' → θ g = θ g' := by
    by_cases e : θ g = θ g'
    · simp [e]
    obtain ⟨j, ne⟩ := Function.ne_iff.1 (inj.ne e)
    exact (eventually_gt_atTop j).mono fun m lt e => (ne (congrFun e ⟨j, lt⟩)).elim
  have pick (m κ) : ∃ t : G ⧸ Γ → G, Measurable t ∧ (∀ k ∈ J, ∀ ω, t (k • ω) = t ω) ∧
      ∀ ω, ∃ N, t ω = p N ω ∧ ∀ n, col m (p n ω) = κ → N ≤ n ∧ col m (p N ω) = κ := by
    have ex (ω) : ∃ N, ∀ n, col m (p n ω) = κ → col m (p N ω) = κ := (em (∃ n, col m (p n ω) = κ)).elim
      (·.imp fun _ e _ _ => e) fun no => ⟨0, fun n e => (no ⟨n, e⟩).elim⟩
    have meas (n) : Measurable fun ω => col m (p n ω) = κ := measurableSet_setOfPred.1 (mp n (mcol m κ))
    exact ⟨fun ω => p (Nat.find (ex ω)) ω, .find mp (fun N => measurableSet_setOfPred.2 (.forall fun n => (meas n).imp (meas N))) ex,
      fun k m ω => by simp only [pJ k m], fun ω => ⟨_, rfl, fun n e => ⟨Nat.find_le fun _ _ => e, Nat.find_spec (ex ω) n e⟩⟩⟩
  choose t mt tJ N tN first using pick
  let φ (m κ ω) := {g | col m g = κ}.indicator Φ (t m κ ω)
  have mφ (m κ) : Measurable (φ m κ) := (mΦ.indicator (mcol m κ)).comp (mt m κ)
  have recover (g : G) : ∀ᶠ m in atTop, φ m (col m g) g = Φ g := by
    obtain ⟨n, e⟩ := onto g
    filter_upwards [(Set.finite_Iic n).eventually_all.2 fun n _ => fine (p n g) g] with m f
    obtain ⟨l, c⟩ := first m (col m g) g n (by simp only [col, e])
    obtain ⟨k, hk, γ, eq⟩ := above (N m (col m g) g) g
    have same := f _ l c
    rw [eq, θJ k hk, sep g γ γ.2] at same
    exact (Set.indicator_of_mem (by rwa [tN]) _).trans (by rw [tN, eq, left k hk, right _ _ same])
  have small (m ω) : ∑ κ, ‖φ m κ ω‖ₑ ^ 2 ≤ ∑' q : Γ ⧸ Λ.subgroupOf Γ, ‖Φ (ω.out * q.out)‖ₑ ^ 2 := by
    trans ∑ κ, ∑' q : Γ ⧸ Λ.subgroupOf Γ, if col m (ω.out * q.out) = κ then ‖Φ (ω.out * q.out)‖ₑ ^ 2 else 0
    swap; · simp [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_le_sum fun κ _ => ?_
    obtain ⟨k, hk, γ, eq⟩ := above (N m κ ω) ω.out
    obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf Γ) γ
    rw [QuotientGroup.out_eq'] at eq
    refine le_trans ?_ (ENNReal.le_tsum (γ : Γ ⧸ Λ.subgroupOf Γ))
    simp only [φ, tN, eq, e, Set.indicator_apply, Set.mem_ofPred_eq, col, θJ k hk, left k hk, Subgroup.coe_mul, ← mul_assoc ω.out,
      right _ δ δ.2, (sep _ δ δ.1.2).2 δ.2]
    split_ifs <;> simp
  have large (ω : G ⧸ Γ) : ∑' q : Γ ⧸ Λ.subgroupOf Γ, ‖∑ i, z i * Φ (a i * (ω.out * q.out))‖ₑ ^ 2 ≤
      liminf (fun m => ∑ κ, ‖∑ i, z i * φ m κ (a i • ω)‖ₑ ^ 2) atTop := by
    refine ENNReal.summable.tsum_le_of_sum_le fun S => le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [S.eventually_all.2 fun q _ => S.eventually_all.2 fun r _ => fine (ω.out * q.out) (ω.out * r.out),
      S.eventually_all.2 fun q _ => eventually_all.2 fun i => recover (a i * (ω.out * q.out))] with m f e
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (S.image fun q => col m (ω.out * q.out)).subset_univ)
    rw [Finset.sum_image fun q hq r hr e => ?_]
    · refine (Finset.sum_congr rfl fun q hq => ?_).le
      have eq (i : I) : (↑(a i * (ω.out * q.out)) : G ⧸ Γ) = a i • ω :=
        congrArg (a i • ·) ((QuotientGroup.mk_mul_of_mem ω.out q.out.2).trans ω.out_eq')
      simp only [← e q hq, eq, col, θa]
    · rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq]
      exact (sep (ω.out * q.out) _ (q.out⁻¹ * r.out).2).1 (by simpa [mul_assoc] using (f q hq r hr e).symm)
  have inv (m κ k) (hk : k ∈ J) (ω) : φ m κ (k • ω) = φ m κ ω := by simp only [φ, tJ m κ k hk]
  clear_value φ
  rw [lintegral_lift μ (by fun_prop), lintegral_lift μ (by fun_prop)]
  simp only [h.tsum_mul le (F := fun g => ‖Φ g‖ₑ ^ 2) (by simp +contextual [right]),
    h.tsum_mul le (F := fun g => ‖∑ i, z i * Φ (a i * g)‖ₑ ^ 2) (by simp +contextual [← mul_assoc, right])]
  refine (lintegral_mono large).trans ((lintegral_liminf_le fun _ => by fun_prop).trans (liminf_le_of_frequently_le' (.of_forall fun m => ?_)))
  grw [← lintegral_mono (small m), lintegral_finsetSum _ (by fun_prop), lintegral_finsetSum _ (by fun_prop), Finset.mul_sum]
  exact Finset.sum_le_sum fun κ _ => bound _ (mφ m κ) (inv m κ)

end ArthurParameters.Spectrum.Induce
