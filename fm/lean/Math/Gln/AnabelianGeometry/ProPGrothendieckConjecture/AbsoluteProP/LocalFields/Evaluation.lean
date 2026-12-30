import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.TameKernelMaps

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Multiplicative Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {l : ℕ} [NeZero l]
theorem s2_ev (k : ℕ) (v : ZMod l → ℤ_[p]) : ∀ᶠ u in 𝓝 v, ∃ a, u - v = (p : ℤ_[p]) ^ k • a := by
  filter_upwards [Metric.closedBall_mem_nhds v (zpow_pos (Nat.cast_pos.2 hp.out.pos : (0 : ℝ) < p) (-k : ℤ))] with u h
  choose a e using fun c => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 ((norm_le_pi_norm (u - v) c).trans (mem_closedBall_iff_norm.1 h)))
  exact ⟨a, funext e⟩
omit [NeZero l] in
theorem s2_lim {M : Set (ZMod l → ℤ_[p])} (c : IsClosed M) {v} (h : ∀ k : ℕ, ∃ a : ZMod l → ℤ_[p], v - (p : ℤ_[p]) ^ k • a ∈ M) : v ∈ M := by
  choose a ha using h
  have t : Tendsto (fun k => (p : ℤ_[p]) ^ k • a k) atTop (𝓝 0) := tendsto_pi_nhds.2 fun c => squeeze_zero_norm (a := fun k => ‖(p : ℤ_[p])‖ ^ k)
    (fun k => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)))
  exact c.mem_of_tendsto (sub_zero v ▸ (tendsto_const_nhds (x := v)).sub t :) (.of_forall ha)
theorem s2_sh (M : Submodule ℤ_[p] (ZMod l → ℤ_[p])) (u : ℤ_[p]ˣ) (hu : u.1 = l) (sM : ∀ x ∈ M, (fun c => x (c - 1)) ∈ M) {v : ZMod l → ℤ_[p]} (h : ∑ c, v c = 0) (s1 : (fun c => v (c - 1)) - v ∈ M) : v ∈ M := by
  have s2 : ∀ i : ℕ, (fun c => v (c - i)) - v ∈ M := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      convert M.add_mem (sM _ ih) s1 using 1
      funext c
      simp [sub_sub, add_comm]
  convert M.smul_mem (-u⁻¹.1) (M.sum_mem fun (a : ZMod l) (_ : a ∈ Finset.univ) => s2 a.val) using 1
  funext c
  simp [show ∑ a, v (c - a) = 0 from ((Equiv.subLeft c).sum_comp v).trans h, ← hu]
theorem s2_of (l1 : L1) (l4 : L4) (bu : BU) (tm : TM) : S2 := by
  intro p hp G hG U hU oU nU l _ θ κ w hl hd lθ hw tw h
  obtain ⟨nW, nN, cO, -, kW, tN, ⟨u, hu⟩, -, M, hM, cM, sM⟩ := exists_closed_lattice_stable_twisted_shift l1 l4 bu hG hU oU nU hl hd lθ h _ rfl
  have A : ∀ x : G, x.1 ∈ ProPResidual₃ p U → θ x = 1 → κ x ∈ M := fun x a b => by
    have : ∀ k : ℕ, ∃ a : ZMod l → ℤ_[p], κ x - (p : ℤ_[p]) ^ k • a ∈ M := fun k => by
      let M' := M ⊔ LinearMap.range ((p : ℤ_[p]) ^ k • LinearMap.id)
      have := eq_one_of_trivial_on_wildInertia tm hG oU cO lθ (MonoidHom.mk' (fun y => ofAdd (M'.mkQ (κ y))) fun y z => by rw [Subgroup.coe_mul, s2_add h (kW y.2.1) y.2.2, map_add]; rfl)
        (((IsLocallyConstant.iff_eventually_eq (fun v => ofAdd (M'.mkQ v))).2 fun v => (s2_ev k v).mono fun u ⟨a, e⟩ => (Submodule.Quotient.eq _).2 (Submodule.mem_sup_right ⟨a, e.symm⟩)).comp_continuous
          (h.1.comp continuous_subtype_val)) (fun y => ⟨k, toAdd.injective (by
            rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right ⟨κ y, rfl⟩))⟩)
        (fun y m => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (hM.ge ⟨y, ⟨m, y.2.1⟩, rfl⟩))) ⟨x, a, b⟩
      obtain ⟨y, m, _, ⟨a, rfl⟩, e⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
      exact ⟨a, (eq_sub_of_add_eq e : y = κ x - _) ▸ m⟩
    exact s2_lim cM this
  have cw := mem_cyclotomicCharacterKernel_iff.1 (kW hw)
  have sh : ∀ (a : ZMod l) (v : ZMod l → ℤ_[p]), ∑ c, v (c - a) = ∑ c, v c := fun a v => (Equiv.subRight a).sum_comp v
  let v : ZMod l → ℤ_[p] := fun c => u⁻¹.1 * ∑ i ∈ Finset.range l, κ (w ^ i) c
  have sv : ∑ c, v c = 0 := by rw [← Finset.mul_sum, Finset.sum_comm]; simp [h.2.1]
  let κ' : G → ZMod l → ℤ_[p] := fun g c => κ g c + (ch g.1 * v (c - (θ g).toAdd) - v c)
  have h' : IsNontrivialSumZeroCocycle θ κ' := ⟨h.1.add (continuous_pi fun c => ((s2_cc.comp continuous_subtype_val).mul (lθ.comp fun a => v (c - a.toAdd)).continuous).sub continuous_const),
    fun g => by simp [κ', Finset.sum_add_distrib, ← Finset.mul_sum, sh, sv, h.2.1], fun g g' c => by simp only [κ', h.2.2.1, Subgroup.coe_mul, s2_mul, map_mul, toAdd_mul, sub_sub]; ring, fun x => by
      obtain ⟨g, c, e⟩ := h.2.2.2 (x - v)
      exact ⟨g, c, fun a => e (by simp only [κ', Pi.sub_apply] at a ⊢; linear_combination a)⟩⟩
  have e : ∀ x : G, x.1 ∈ ProPResidual₃ p U → θ x = 1 → κ' x = κ x := fun x a b => funext fun c => by simp [κ', mem_cyclotomicCharacterKernel_iff.1 (kW a), b]
  have mw : κ' w ∈ M := by
    convert M.smul_mem u⁻¹.1 (A (w ^ l) (pow_mem hw l) (toAdd.injective (by simp))) using 1
    funext c
    have := Finset.sum_range_sub (fun i => κ (w ^ i) c) l
    simp only [pow_succ', h.2.2.1, cw, tw, pow_zero, s2_one h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hu, one_mul, Pi.zero_apply] at this
    simp only [κ', cw, tw, v, Pi.smul_apply, smul_eq_mul]
    linear_combination u⁻¹.1 * this - κ w c * u.inv_mul
  clear_value κ'
  refine ⟨κ', h', fun x m => e x m.2 (tN m), fun g => ?_⟩
  suffices κ' g ∈ M by
    obtain ⟨n, m, a⟩ := hM.le this
    exact ⟨n, m, a.symm.trans (e n m.2 (tN m)).symm⟩
  have m : (g * w * g⁻¹ * w⁻¹).1 ∈ ProPResidual₃ p U := ((ProPResidual₃ p U).subgroupOf G).mul_mem (nW.conj_mem w hw g) (Subgroup.inv_mem _ hw)
  have t : θ (g * w * g⁻¹ * w⁻¹) = 1 := by simp
  have s1 : (fun c => κ' g (c - 1)) - κ' g ∈ M := by
    convert M.sub_mem (M.sub_mem (sM g _ mw) mw) (e _ m t ▸ A _ m t) using 1
    funext c
    have := congrFun (s2_add h' (kW m) t (w * g)) c
    rw [show g * w * g⁻¹ * w⁻¹ * (w * g) = g * w by group, Pi.add_apply, h'.2.2.1, h'.2.2.1 w g, cw, tw] at this
    simp only [Pi.sub_apply, toAdd_ofAdd] at this ⊢
    linear_combination -this
  exact s2_sh M u hu (fun x m => by simpa only [cw, tw, one_mul, toAdd_ofAdd] using sM w x m) (h'.2.1 g) s1
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
