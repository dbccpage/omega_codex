import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ReductionModP.MergingCoordinates

namespace AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem mp_norm_alg (q : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] q‖ = ‖q‖ :=
  PadicComplex.norm_extends' p q

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

def mpC (f : LocallyConstant X ℤ_[p]) : LocallyConstant X ℂ_[p] :=
  f.map fun t : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] (t : ℚ_[p])

theorem mp_fiber_clopen {Y : Type} (f : LocallyConstant X Y) (s : Y) : IsClopen {x | f x = s} :=
  f.isLocallyConstant.isClopen_fiber s

theorem mp_charFn_ind {Y : Type} (f : LocallyConstant X Y) (s : Y) :
    IsInd p (LocallyConstant.charFn ℂ_[p] (mp_fiber_clopen f s)) {x | f x = s} := fun x =>
  ⟨fun hx => (LocallyConstant.charFn_eq_one ℂ_[p] x _).2 hx,
    fun hx => (LocallyConstant.charFn_eq_zero ℂ_[p] x _).2 hx⟩

theorem mp_decompC (f : LocallyConstant X ℤ_[p]) :
    mpC p f = ∑ s ∈ (f.range_finite).toFinset,
      algebraMap ℚ_[p] ℂ_[p] (s : ℚ_[p]) • LocallyConstant.charFn ℂ_[p] (mp_fiber_clopen f s) := by
  classical
  ext x
  rw [mp_lc_sum_apply, Finset.sum_eq_single (f x)]
  · rw [LocallyConstant.smul_apply, (LocallyConstant.charFn_eq_one ℂ_[p] x _).2 (rfl : f x = f x),
      smul_eq_mul, mul_one]
    rfl
  · intro s _ hs
    rw [LocallyConstant.smul_apply, (LocallyConstant.charFn_eq_zero ℂ_[p] x _).2
      (fun h : f x = s => hs h.symm), smul_zero]
  · intro h
    exact absurd ((Set.Finite.mem_toFinset _).2 (Set.mem_range_self x)) h

theorem mp_decompG (g : LocallyConstant X ℂ_[p]) :
    g = ∑ s ∈ (g.range_finite).toFinset, s • LocallyConstant.charFn ℂ_[p] (mp_fiber_clopen g s) := by
  classical
  ext x
  rw [mp_lc_sum_apply, Finset.sum_eq_single (g x)]
  · rw [LocallyConstant.smul_apply, (LocallyConstant.charFn_eq_one ℂ_[p] x _).2 (rfl : g x = g x),
      smul_eq_mul, mul_one]
  · intro s _ hs
    rw [LocallyConstant.smul_apply, (LocallyConstant.charFn_eq_zero ℂ_[p] x _).2
      (fun h : g x = s => hs h.symm), smul_zero]
  · intro h
    exact absurd ((Set.Finite.mem_toFinset _).2 (Set.mem_range_self x)) h

theorem mp_exists_ind_ne (ν : Dist p X) (hne : ν ≠ 0) :
    ∃ f S, IsInd p f S ∧ ν f ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hne
  refine LinearMap.ext fun g => ?_
  rw [mp_decompG p g, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun s _ => by
    rw [map_smul, hall _ _ (mp_charFn_ind p g s), smul_zero]

theorem mp_int (ν : Dist p X) (c : ℚ_[p])
    (hq : ∀ f S, IsInd p f S → ∃ q : ℚ_[p], ν f = algebraMap ℚ_[p] ℂ_[p] q ∧ ‖c * q‖ ≤ 1)
    (f : LocallyConstant X ℤ_[p]) :
    ∃ z : ℤ_[p], algebraMap ℚ_[p] ℂ_[p] c * ν (mpC p f) = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) ∧
      ((∀ x, ‖f x‖ < 1) → ‖z‖ < 1) := by
  rw [mp_decompC p f, map_sum, Finset.mul_sum]
  apply Finset.sum_induction _
    (fun w => ∃ z : ℤ_[p], w = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) ∧ ((∀ x, ‖f x‖ < 1) → ‖z‖ < 1))
  · rintro a b ⟨za, rfl, ha⟩ ⟨zb, rfl, hb⟩
    refine ⟨za + zb, by rw [PadicInt.coe_add, map_add], fun h => ?_⟩
    exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt (ha h) (hb h))
  · exact ⟨0, by simp, fun _ => by simp⟩
  · intro s hs
    obtain ⟨x0, hx0⟩ := (Set.Finite.mem_toFinset _).1 hs
    obtain ⟨q, hνq, hcq⟩ := hq _ _ (mp_charFn_ind p f s)
    let w : ℤ_[p] := ⟨c * q, hcq⟩
    refine ⟨s * w, ?_, fun h => ?_⟩
    · rw [map_smul, hνq, smul_eq_mul]
      show _ = algebraMap ℚ_[p] ℂ_[p] ((s : ℚ_[p]) * (c * q))
      rw [map_mul, map_mul]
      ring
    · rw [norm_mul]
      calc ‖s‖ * ‖w‖ ≤ ‖s‖ * 1 :=
            mul_le_mul_of_nonneg_left hcq (norm_nonneg _)
        _ < 1 := by rw [mul_one, ← hx0]; exact h x0

end

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem mp_alg_inj {a b : ℤ_[p]}
    (h : algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) = algebraMap ℚ_[p] ℂ_[p] (b : ℚ_[p])) : a = b :=
  PadicInt.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)

def mpZ (ν : Dist p X) (c : ℚ_[p])
    (hq : ∀ f S, IsInd p f S → ∃ q : ℚ_[p], ν f = algebraMap ℚ_[p] ℂ_[p] q ∧ ‖c * q‖ ≤ 1)
    (f : LocallyConstant X ℤ_[p]) : ℤ_[p] :=
  Classical.choose (mp_int p ν c hq f)

variable (ν : Dist p X) (c : ℚ_[p])
  (hq : ∀ f S, IsInd p f S → ∃ q : ℚ_[p], ν f = algebraMap ℚ_[p] ℂ_[p] q ∧ ‖c * q‖ ≤ 1)

theorem mp_Z_spec (f : LocallyConstant X ℤ_[p]) :
    algebraMap ℚ_[p] ℂ_[p] c * ν (mpC p f) = algebraMap ℚ_[p] ℂ_[p] (mpZ p ν c hq f : ℚ_[p]) :=
  (Classical.choose_spec (mp_int p ν c hq f)).1

theorem mp_Z_small (f : LocallyConstant X ℤ_[p]) (hf : ∀ x, ‖f x‖ < 1) : ‖mpZ p ν c hq f‖ < 1 :=
  (Classical.choose_spec (mp_int p ν c hq f)).2 hf

theorem mp_C_sub (f g : LocallyConstant X ℤ_[p]) : mpC p (f - g) = mpC p f - mpC p g := by
  ext x
  show algebraMap ℚ_[p] ℂ_[p] (((f x - g x : ℤ_[p])) : ℚ_[p]) =
    algebraMap ℚ_[p] ℂ_[p] ((f x : ℤ_[p]) : ℚ_[p]) - algebraMap ℚ_[p] ℂ_[p] ((g x : ℤ_[p]) : ℚ_[p])
  rw [PadicInt.coe_sub, map_sub]

theorem mp_Z_sub (f g : LocallyConstant X ℤ_[p]) :
    mpZ p ν c hq (f - g) = mpZ p ν c hq f - mpZ p ν c hq g := by
  apply mp_alg_inj p
  rw [← mp_Z_spec, PadicInt.coe_sub, map_sub, ← mp_Z_spec, ← mp_Z_spec, mp_C_sub, map_sub, mul_sub]

theorem mp_Z_add (f g : LocallyConstant X ℤ_[p]) :
    mpZ p ν c hq (f + g) = mpZ p ν c hq f + mpZ p ν c hq g := by
  have h := mp_Z_sub p ν c hq (f + g) g
  rw [add_sub_cancel_right] at h
  rw [h]; ring

theorem mp_Z_congr (f g : LocallyConstant X ℤ_[p])
    (h : ∀ x, PadicInt.toZMod (f x) = PadicInt.toZMod (g x)) :
    PadicInt.toZMod (mpZ p ν c hq f) = PadicInt.toZMod (mpZ p ν c hq g) := by
  have hs : ‖mpZ p ν c hq (f - g)‖ < 1 := mp_Z_small p ν c hq _ fun x => by
    apply mp_norm_lt_of_toZMod_eq_zero
    rw [LocallyConstant.sub_apply, map_sub, h x, sub_self]
  have := mp_toZMod_eq_of_norm_lt p (x := mpZ p ν c hq (f - g)) (y := 0) (by rwa [sub_zero])
  rw [mp_Z_sub, map_sub, map_zero, sub_eq_zero] at this
  exact this

def mpLift (g : LocallyConstant X (ZMod p)) : LocallyConstant X ℤ_[p] :=
  g.map fun s : ZMod p => ((s.val : ℕ) : ℤ_[p])

theorem mp_lift_red (g : LocallyConstant X (ZMod p)) (x : X) :
    PadicInt.toZMod (mpLift p g x) = g x := by
  show PadicInt.toZMod (((g x).val : ℕ) : ℤ_[p]) = g x
  rw [map_natCast, ZMod.natCast_zmod_val]

def distReductionModP : LocallyConstant X (ZMod p) →+ ZMod p :=
  AddMonoidHom.mk' (fun g => PadicInt.toZMod (mpZ p ν c hq (mpLift p g))) fun g1 g2 => by
    show PadicInt.toZMod (mpZ p ν c hq (mpLift p (g1 + g2))) = PadicInt.toZMod (mpZ p ν c hq (mpLift p g1)) + PadicInt.toZMod (mpZ p ν c hq (mpLift p g2))
    rw [mp_Z_congr p ν c hq (mpLift p (g1 + g2)) (mpLift p g1 + mpLift p g2) (fun x => by
      rw [mp_lift_red, LocallyConstant.add_apply, LocallyConstant.add_apply, map_add, mp_lift_red,
        mp_lift_red]), mp_Z_add, map_add]

theorem distReductionModP_map_toZMod (f : LocallyConstant X ℤ_[p]) :
    distReductionModP p ν c hq (f.map PadicInt.toZMod) = PadicInt.toZMod (mpZ p ν c hq f) :=
  mp_Z_congr p ν c hq _ _ fun x => by rw [mp_lift_red]; rfl

end

theorem distributionReductionModP_holds : DistributionReductionModP p := by
  intro X _ _ ν R0 hRat hBdd hne
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let P : ℤ → Prop := fun v => ∃ f S q, IsInd p f S ∧ ν f = algebraMap ℚ_[p] ℂ_[p] q ∧
    q ≠ 0 ∧ q.valuation = v
  have hinh : ∃ v, P v := by
    obtain ⟨f, S, hS, hf⟩ := mp_exists_ind_ne p ν hne
    obtain ⟨q, hq⟩ := hRat f S hS
    refine ⟨q.valuation, f, S, q, hS, hq.symm, ?_, rfl⟩
    rintro rfl
    apply hf
    rw [← hq, map_zero]
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt R0 hp1
  have hbdd : ∃ b, ∀ v, P v → b ≤ v := by
    refine ⟨-(M : ℤ), fun v ⟨f, S, q, hS, hfq, hq0, hv⟩ => ?_⟩
    have h1 : ‖q‖ ≤ R0 := by rw [← mp_norm_alg p q, ← hfq]; exact hBdd f S hS
    rw [Padic.norm_eq_zpow_neg_valuation hq0, hv] at h1
    have h2 : (p : ℝ) ^ (-v) < (p : ℝ) ^ (M : ℤ) := by rw [zpow_natCast]; linarith
    have h3 := (zpow_lt_zpow_iff_right₀ hp1).1 h2
    omega
  obtain ⟨v0, ⟨f0, S0, q0, hS0, hf0, hq00, hv0⟩, hmin⟩ := Int.exists_least_of_bdd hbdd hinh
  have hq : ∀ f S, IsInd p f S → ∃ q : ℚ_[p], ν f = algebraMap ℚ_[p] ℂ_[p] q ∧ ‖q0⁻¹ * q‖ ≤ 1 := by
    intro f S hS
    obtain ⟨q, hq⟩ := hRat f S hS
    refine ⟨q, hq.symm, ?_⟩
    by_cases hq' : q = 0
    · simp [hq']
    have hle := hmin q.valuation ⟨f, S, q, hS, hq.symm, hq', rfl⟩
    rw [norm_mul, norm_inv, Padic.norm_eq_zpow_neg_valuation hq',
      Padic.norm_eq_zpow_neg_valuation hq00, hv0,
      inv_mul_le_iff₀ (zpow_pos (by positivity) _), mul_one]
    exact zpow_le_zpow_right₀ hp1.le (by omega)
  refine ⟨q0⁻¹, distReductionModP p ν q0⁻¹ hq, inv_ne_zero hq00, ?_, ⟨f0, S0, hS0, ?_⟩, fun f =>
    ⟨mpZ p ν q0⁻¹ hq f, mp_Z_spec p ν q0⁻¹ hq f, distReductionModP_map_toZMod p ν q0⁻¹ hq f⟩⟩
  · intro hzero
    let fZ : LocallyConstant X ℤ_[p] := f0.map fun w : ℂ_[p] => if w = 1 then 1 else 0
    have hC : mpC p fZ = f0 := by
      ext x
      show algebraMap ℚ_[p] ℂ_[p] ((if f0 x = 1 then (1 : ℤ_[p]) else 0 : ℤ_[p]) : ℚ_[p]) = f0 x
      by_cases hx : x ∈ S0
      · rw [(hS0 x).1 hx, if_pos rfl]; simp
      · rw [(hS0 x).2 hx, if_neg zero_ne_one]; simp
    have hZ : mpZ p ν q0⁻¹ hq fZ = 1 := by
      apply mp_alg_inj p
      rw [← mp_Z_spec, hC, hf0, ← map_mul, inv_mul_cancel₀ hq00, PadicInt.coe_one]
    have := distReductionModP_map_toZMod p ν q0⁻¹ hq fZ
    rw [hzero, hZ, map_one, AddMonoidHom.zero_apply] at this
    exact zero_ne_one this
  · rw [hf0, mp_norm_alg, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq00)]

end
end AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃
