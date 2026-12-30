import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.Scales
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ChoiceOfPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.ResiduesModPrimePowers

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open PeriodBoundJetGap (Fld)

section
variable {b : Base} {F : Fld} {H H' : ℕ → ℝ}
instance instCountableInterFilterWinMost_abelianVarieties : CountableInterFilter (Most b F H) := by unfold Most; infer_instance
instance {𝒬} : CountableInterFilter (U.mo b F H 𝒬) := by unfold U.mo; infer_instance
theorem most_anti (C : ℝ) (h : ∀ᶠ j in (b.U : Filter ℕ), 0 ≤ H j ∧ H j ≤ C * H' j) : Most b F H' ≤ Most b F H :=
  le_countableGenerate_iff_of_countableInterFilter.2 fun _ ⟨f, ⟨p, C', k⟩, e⟩ => .basic ⟨f, ⟨p, |C'| * C, by
    filter_upwards [h, k] with j h k Q
    exact (k Q).trans ((mul_le_mul (le_abs_self _) h.2 h.1 (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩, e⟩
theorem Bud.nn (h : Bud b H) (j) : 1 ≤ H j := (one_le_pow₀ (b.ge j)).trans (h j)
end
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
namespace Cx
variable (c : Cx A T x)
instance (X) : CountableInterFilter (c.mo X) := by unfold mo; infer_instance
theorem rank (j) : Module.finrank ℚ (c.F.L j) = 2 := MumfordTateTateForms.VJ.rank_two (c.gi j)
abbrev hb (H : ℕ → ℕ) (j : ℕ) : ℝ := max (c.b.H₀ j ^ 2) (H j)
theorem heightBound_growthCondition (H : ℕ → ℕ) : Bud c.b (c.hb H) := fun _ => le_max_left _ _
theorem bd_eq (H : ℕ → ℕ) : ∀ᶠ j in c.UU, c.hb H j = (max (c.τ j ^ 4) (H j) : ℕ) := c.H₀_sq.mono fun j h => by rw [hb, h, Nat.cast_max]
theorem isClosed_boundCone (H ι) : IsClosed (c.HeightIndexedElementSet H ι) := c.g.toGlobalLocalConeSystem.closed _ _
theorem isCone_boundCone (H ι) : IsClosedUnderAddSmul (c.HeightIndexedElementSet H ι) := c.g.toGlobalLocalConeSystem.cn _ _ (c.heightBound_growthCondition H)
variable {c} {H H' X : ℕ → ℕ}
theorem boundCone_subset {G : ℕ → ℝ} (b : Bud c.b G) (C : ℝ) (h : ∀ᶠ j in c.UU, H j ≤ C * G j) (ι) : c.HeightIndexedElementSet H ι ⊆ c.g.toGlobalLocalConeSystem.K G ι :=
  c.g.toGlobalLocalConeSystem.mono _ _ _ (max C 1) (c.heightBound_growthCondition H) b (h.mono fun j h => have := zero_le_one.trans (Bud.nn b j)
    max_le ((b j).trans (le_mul_of_one_le_left this (le_max_right _ _))) (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) this)))
theorem heightIndexedElementSet_mono (C : ℕ) (h : ∀ᶠ j in c.UU, H j ≤ C * H' j) (ι) : c.HeightIndexedElementSet H ι ⊆ c.HeightIndexedElementSet H' ι := boundCone_subset (c.heightBound_growthCondition H') C (h.mono fun _ h =>
  le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))) ι
theorem boundCone_of_tendsto {S : Sight c.b c.F} (h : Tendsto (fun j => (H j : ℝ) / S.et j) c.UU (𝓝 0)) (ι) : c.HeightIndexedElementSet H ι ⊆ c.g.toGlobalLocalConeSystem.K S.et ι :=
  boundCone_subset S.bud 1 ((h.eventually (gt_mem_nhds one_pos)).mono fun j h => ((div_lt_iff₀ (one_pos.trans_le (Bud.nn S.bud j))).1 h).le) ι
theorem eventually_log_logScale_bounds (c : Cx A T x) : ∀ᶠ j in c.UU, 0 < Real.log (c.lg j) ∧ Real.log (c.lg j) ≤ c.τ j := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.tendsto_logScale_atTop₂.eventually_gt_atTop 1] with j h p using ⟨Real.log_pos p, by linarith [Real.log_le_sub_one_of_pos (one_pos.trans p), h.2]⟩
theorem placeFilter_or_monomial_le {G : ℕ → ℝ} (C : ℝ) (h : ∀ᶠ j in c.UU, 0 ≤ G j ∧ G j * c.τ j ≤ C * X j) : c.mo X ≤ Most c.b c.F G := inf_le_left.trans (most_anti (C / 4) (by
  filter_upwards [h, c.eventually_log_logScale_bounds] with j h p
  refine ⟨h.1, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ p.1]
  linarith [mul_le_mul_of_nonneg_left p.2 h.1, h.2]))
theorem placeFilter_le_most_bound (C : ℕ) (q : ∀ᶠ j in c.UU, c.Q j ≤ X j) (h : ∀ᶠ j in c.UU, H j * c.τ j ≤ C * X j) : c.mo X ≤ Most c.b c.F (c.hb H) := placeFilter_or_monomial_le (C + 1 : ℕ) (by
  filter_upwards [h, q, c.bd_eq H, (c.τ_Q (4 + 1)).lt] with j h q e p
  rw [e]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  norm_cast
  rw [← Nat.mul_max_mul_right, ← pow_succ, add_mul]; omega)
theorem most_le (C : ℕ) (h : ∀ᶠ j in c.UU, H j ≤ C * c.D j) : c.most ≤ Most c.b c.F (c.hb H) := placeFilter_le_most_bound C (.of_forall fun _ => le_rfl) (by
  filter_upwards [h, (c.D_Q (show 1 < 3 by omega)).lt] with j h p
  rw [pow_one] at p
  exact (Nat.mul_le_mul_right _ h).trans (mul_assoc C _ _ ▸ Nat.mul_le_mul_left _ p.le))
theorem mostP_le (h : ∀ᶠ j in c.UU, H j ≤ c.Q j ^ (4 * k + 1)) : c.mostP ≤ Most c.b c.F (c.hb H) := placeFilter_le_most_bound 1 (.of_forall fun _ => Nat.le_self_pow (by omega) _) (by
  filter_upwards [h, (c.τ_Q 1).lt] with j h p
  rw [pow_one] at p
  rw [one_mul]; exact Nat.mul_le_mul h p.le)
theorem mo_in : ∀ᶠ v in c.mo X, ∀ᶠ j in c.UU, (v j).p ∈ pr4 (X j) := mem_inf_of_right (mem_principal_self _)
theorem most_in : ∀ᶠ v in c.most, c.IsContextWindow v := mo_in
theorem card_k {j} (v : Plc (c.F.L j)) (h : v.p.1 % 4 = 1) : Nat.card v.k = v.p.1 := MumfordTateTateForms.VJ.res_card (c.gi j) v.p.2 h v.max v.mem
theorem int_k {j} (v : Plc (c.F.L j)) (h : v.p.1 % 4 = 1) (y : v.k) : (∃ a : ℤ, y = a) ∧ y ^ v.p.1 = y := by
  obtain ⟨y, rfl⟩ : ∃ z, v.ρ z = y := Ideal.Quotient.mk_surjective y
  exact ⟨(MumfordTateTateForms.VJ.res_int (c.gi j) v.p.2 h v.max v.mem y).imp fun a e => (Ideal.Quotient.eq.2 e).trans (map_intCast v.ρ a),
    (map_pow v.ρ _ _).symm.trans (Ideal.Quotient.eq.2 (MumfordTateTateForms.VJ.res_pow (c.gi j) v.p.2 h v.max v.mem y))⟩
theorem pick (Z : ℕ → Set Nat.Primes) (C : ℝ) (q : ∀ᶠ j in c.UU, c.Q j ≤ X j)
    (h : ∀ᶠ j in c.UU, Z j ⊆ pr4 (X j) ∧ X j ≤ C * Real.log (X j) * (Z j).ncard) : ∃ᶠ v in c.mo X, ∀ᶠ j in c.UU, (v j).p ∈ Z j := by
  refine frequently_inf_principal.2 (((cone_selection c.b c.F (fun j => max 1 (4 * X j / Real.log (c.lg j))) (fun j => {v | v.p ∈ Z j}) (fun _ => le_max_left _ _) fun C' => ?_).filter_mono
    (most_anti 1 (c.eventually_log_logScale_bounds.mono fun j p => ⟨by have := p.1; positivity, by simp⟩))).mono fun v a => ⟨by filter_upwards [a, h] with j a h using h.1 a, a⟩)
  filter_upwards [h, q, c.eventually_log_logScale_bounds, (c.τ_Q 1).lt, (Real.tendsto_log_atTop.comp c.tendsto_logScale_atTop₂).eventually_ge_atTop (8 * |C| * |C'|)] with j h q p t g
  choose I h₁ h₂ h₃ using fun p : Z j => MumfordTateTateForms.VJ.ex_place (c.gi j) p.1.2 (mem_pr4.1 (h.1 p.2)).2
  have := (Finset.finite_toSet _).subset h.1 |>.fintype
  let f : Z j → Plc (c.F.L j) := fun p => ⟨p.1, I p, h₁ p, h₂ p, h₃ p⟩
  refine ⟨Finset.univ.image f, fun v m => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 m; exact p.2
  have x1 : (c.τ j : ℝ) < X j := by exact_mod_cast (pow_one (c.τ j) ▸ t).trans_le q
  have x0 : (0 : ℝ) < X j := (p.1.trans_le p.2).trans x1
  have w : Real.log (X j) * (Z j).ncard ≤ 2 * ∑ v ∈ Finset.univ.image f, v.wt := by
    rw [Finset.sum_image fun _ _ _ _ e => Subtype.ext (congrArg Plc.p e), Set.ncard_eq_toFinset_card', Set.toFinset_card, mul_comm, ← nsmul_eq_mul, Finset.mul_sum]
    refine Finset.card_nsmul_le_sum _ _ _ fun p _ => ?_
    rw [Plc.wt, card_k _ (mem_pr4.1 (h.1 p.2)).2, c.rank, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
    exact Real.log_le_log x0 (Nat.cast_le.2 (mem_pr4.1 (h.1 p.2)).1.1)
  have s0 := Finset.sum_nonneg (s := Finset.univ.image f) fun v _ => v.wt_nonneg
  have w' := h.2.trans ((mul_assoc _ _ _).trans_le (mul_le_mul (le_abs_self C) w (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)))
  rw [max_eq_right ((one_le_div p.1).2 (by linarith [p.2])), ← mul_div_assoc, div_le_iff₀ p.1]
  rw [Function.comp] at g
  linarith [mul_le_mul_of_nonneg_left g s0, mul_le_mul (le_abs_self C') w' x0.le (abs_nonneg _)]
theorem mostPlaces_neBot (h : X = c.Q ∨ X = fun j => c.Q j ^ (4 * k + 2)) : (c.mo X).NeBot := (frequently_true_iff_neBot _).1 ((pick (fun j => pr4 (X j)) c.C
  (.of_forall fun _ => by rcases h with rfl | rfl; exacts [le_rfl, Nat.le_self_pow (by omega) _])
  (c.num.mono fun j p => ⟨le_rfl, Set.ncard_coe_finset _ ▸ (p.2.2.2.2.2.2 _ (h.imp (congrFun · j) (congrFun · j))).1⟩)).mono fun _ _ => trivial)
instance : c.most.NeBot := mostPlaces_neBot (.inl rfl)
instance : c.mostP.NeBot := mostPlaces_neBot (.inr rfl)
theorem red_iso (h : c.mo X ≤ Most c.b c.F (c.hb H)) {ι} {y y'} (a : y ∈ c.HeightIndexedElementSet H ι) (a' : y' ∈ c.HeightIndexedElementSet H ι) : ∀ᶠ v in c.mo X, dist (c.red v y) (c.red v y') = dist y y' :=
  h (c.g.toGlobalLocalConeSystem.red_iso _ _ (c.heightBound_growthCondition H) _ a _ a')
theorem eq_of_red [(c.mo X).NeBot] (h : c.mo X ≤ Most c.b c.F (c.hb H)) {ι} {y y'} (a : y ∈ c.HeightIndexedElementSet H ι) (a' : y' ∈ c.HeightIndexedElementSet H ι) (e : ∀ᶠ v in c.mo X, c.red v y = c.red v y') : y = y' := by
  obtain ⟨v, d, e⟩ := ((red_iso h a a').and e).exists
  rwa [e, dist_self, eq_comm, dist_eq_zero] at d

theorem sight {et r : ℕ → ℝ} (h : ∀ᶠ j in c.UU, (c.τ j : ℝ) ^ 4 ≤ et j ∧ 0 < r j) (s : Tendsto (fun j => et j / r j) c.UU (𝓝 0)) :
    ∃ S : Sight c.b c.F, (∀ j y, S.σ j y = c.σ j) ∧ ∀ᶠ j in c.UU, S.et j = et j ∧ S.r j = r j := by
  have e : ∀ᶠ j in c.UU, max (c.b.H₀ j ^ 2) (et j) = et j ∧ max (max (c.b.H₀ j ^ 2) (et j)) (r j) = r j := by
    filter_upwards [h, c.H₀_sq, s.eventually (gt_mem_nhds one_pos)] with j h e p
    rw [max_eq_right (e.trans_le (by exact_mod_cast h.1))]
    exact ⟨rfl, max_eq_right ((div_lt_one h.2).1 p).le⟩
  exact ⟨{ r := _, et := _, bud := fun _ => le_max_left _ _, le := fun _ => le_max_left _ _, small := s.congr' (e.mono fun j e => by beta_reduce; rw [e.2, e.1])
           P := fun _ => Unit, σ := fun j _ => c.σ j, places := fun j => ⟨fun _ => MumfordTateTateForms.VJ.not_real (c.gi j) _, fun _ _ _ => rfl⟩
           all := fun j => by simp [c.rank] }, fun _ _ => rfl, e⟩
theorem exists_sight_eventually_eq {et r : ℕ → ℕ} (h : ∀ᶠ j in c.UU, c.τ j ^ 4 ≤ et j) (s : IsSmallAgainst c.UU et r) : ∃ S, c.SightCondition et r S ∧ ∀ᶠ j in c.UU, S.et j = et j ∧ S.r j = r j :=
  (sight (by filter_upwards [h, s.lt] with j h s using ⟨by exact_mod_cast h, Nat.cast_pos.2 (by omega)⟩) s.lim).imp fun _ h => ⟨⟨h.1, h.2.mono fun _ h => ⟨h.1.ge, h.2.le⟩⟩, h.2⟩
theorem τ_D₁ (h : 4 ≤ c.C) : ∀ᶠ j in c.UU, c.τ j ^ 4 ≤ c.D₁ j := c.τ_pos.mono fun _ p => Nat.pow_le_pow_right p h
theorem sg₁_ex (h : 4 ≤ c.C) : ∃ S, c.Sg₁ S := (exists_sight_eventually_eq (by
  filter_upwards [τ_D₁ h, (littleO_ratio_pow_mul_of_lt (c := c) two_pos).lt] with j a b using a.trans (by simpa using b.le)) (littleO_ratio_pow_mul_of_lt (show 2 < 3 by omega))).imp fun _ h => h.1
theorem unique_P (S : Sight c.b c.F) (j) : Nonempty (Unique (S.P j)) := card_eq_one_iff_nonempty_unique.1 (by have := S.all j; rw [c.rank] at this; omega)
theorem slow_ex {ν ρ' : ℕ → ℝ} {p : Sight c.b c.F → Prop} (h : Slow c.σ ν p) (t : Tendsto ρ' c.UU atTop) (b : ∀ᶠ j in c.UU, (c.τ j : ℝ) ^ 4 ≤ ν j) : ∃ S, p S ∧ (∀ j y, S.σ j y = c.σ j) ∧
    Tendsto (fun j => ν j / S.et j) c.UU (𝓝 0) ∧ ∀ᶠ j in c.UU, S.r j ≤ ρ' j * ν j := by
  obtain ⟨ρ, t', h⟩ := h
  have u := Real.tendsto_sqrt_atTop.comp (tendsto_atTop.2 fun a => ((t.eventually_ge_atTop a).and (t'.eventually_ge_atTop a)).mono fun _ h => le_min h.1 h.2)
  set s := Real.sqrt ∘ fun j => min (ρ' j) (ρ j)
  have p : ∀ᶠ j in c.UU, 1 ≤ s j ∧ 0 < ν j := by
    filter_upwards [u.eventually_ge_atTop 1, b, c.τ_pos] with j a b p using ⟨a, lt_of_lt_of_le (by positivity) b⟩
  obtain ⟨S, a, e⟩ := sight (c := c) (et := fun j => s j * ν j) (r := fun j => s j * s j * ν j)
    (by filter_upwards [p, b] with j ⟨p, q⟩ b using ⟨b.trans (le_mul_of_one_le_left q.le p), by positivity⟩)
    (u.inv_tendsto_atTop.congr' (p.mono fun j ⟨p, q⟩ => by simp only [Pi.inv_apply]; field_simp))
  have d : Tendsto (fun j => ν j / S.et j) c.UU (𝓝 0) := u.inv_tendsto_atTop.congr' ((p.and e).mono fun j ⟨⟨p, q⟩, e⟩ => by simp only [Pi.inv_apply, e.1]; field_simp)
  have r : ∀ᶠ j in c.UU, S.r j ≤ ρ' j * ν j ∧ S.r j ≤ ρ j * ν j := (p.and e).mono fun j ⟨⟨p, q⟩, e⟩ => by
    rw [e.2, show s j * s j = _ from Real.mul_self_sqrt (Real.sqrt_pos.1 (one_pos.trans_le p)).le]
    exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) q.le, mul_le_mul_of_nonneg_right (min_le_right _ _) q.le⟩
  exact ⟨S, h S a d (r.mono fun _ r => r.2), a, d, r.mono fun _ r => r.1⟩
theorem Wide.eventually_pow_four_le_of_wide {a : MonomialBoxLevel c.b c.V} (w : Wide a) (h : 4 ≤ c.C) : ∀ᶠ j in c.UU, (c.τ j : ℝ) ^ 4 ≤ a.n j := by
  filter_upwards [w.1, τ_D₁ h] with j a b using by unfold MonomialBoxLevel.n; exact_mod_cast b.trans a.1
end Cx

end JetModuleSystems.S
