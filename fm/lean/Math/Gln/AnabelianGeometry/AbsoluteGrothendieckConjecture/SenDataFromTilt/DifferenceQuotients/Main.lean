import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.TateFixedElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Surjectivity

namespace AbsoluteGrothendieck.SenDataFromTilt.D0

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem cyclotomicDiffQuotient_mul (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) :
    cyclotomicDiffQuotient σ (x * y) = σ • x * cyclotomicDiffQuotient σ y + cyclotomicDiffQuotient σ x * y := by
  unfold cyclotomicDiffQuotient
  rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_mul]
  ring

theorem cyclotomicDiffQuotient_sum (σ : padicInertiaSubgroup p) {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]) :
    cyclotomicDiffQuotient σ (∑ i ∈ s, f i) = ∑ i ∈ s, cyclotomicDiffQuotient σ (f i) := by
  unfold cyclotomicDiffQuotient
  rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]

theorem orbit_tendsto (F : Filter (padicInertiaSubgroup p)) (hF : F ≤ 𝓝 1) (x : ℂ_[p]) :
    Tendsto (fun σ : padicInertiaSubgroup p => σ • x) F (𝓝 x) := by
  have h : Tendsto (fun σ : padicInertiaSubgroup p => σ • x) (𝓝 1) (𝓝 x) := by
    convert (sub_orbit_cont (padicInertiaSubgroup p) x).tendsto 1 using 2
    exact (one_smul _ x).symm
  exact h.mono_left hF

theorem cyclotomicDiffQuotient_pow (F : Filter (padicInertiaSubgroup p)) (hF : F ≤ 𝓝 1) (x x' : ℂ_[p])
    (hx : Tendsto (fun σ => cyclotomicDiffQuotient σ x) F (𝓝 x')) (k : ℕ) :
    Tendsto (fun σ => cyclotomicDiffQuotient σ (x ^ (k + 1))) F (𝓝 (((k : ℂ_[p]) + 1) * x ^ k * x')) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have e : ∀ σ, cyclotomicDiffQuotient σ (x ^ (k + 1 + 1)) = σ • x ^ (k + 1) * cyclotomicDiffQuotient σ x +
        cyclotomicDiffQuotient σ (x ^ (k + 1)) * x := fun σ => by rw [pow_succ, cyclotomicDiffQuotient_mul]
    have h : Tendsto (fun σ => σ • x ^ (k + 1) * cyclotomicDiffQuotient σ x + cyclotomicDiffQuotient σ (x ^ (k + 1)) * x) F
        (𝓝 (x ^ (k + 1) * x' + ((k : ℂ_[p]) + 1) * x ^ k * x' * x)) :=
      ((orbit_tendsto F hF (x ^ (k + 1))).mul hx).add
        (ih.mul (tendsto_const_nhds (x := x)))
    have e2 : (((k + 1 : ℕ) : ℂ_[p]) + 1) * x ^ (k + 1) * x' =
        x ^ (k + 1) * x' + ((k : ℂ_[p]) + 1) * x ^ k * x' * x := by push_cast; ring
    rw [e2]
    exact h.congr fun σ => (e σ).symm

theorem mem_cyclotomicTowerClosure_of_fixed (x : ℂ_[p]) (h : ∀ σ : padicInertiaSubgroup p, σ ∈ cyclotomicCharKer p → σ • x = x) :
    x ∈ cyclotomicTowerClosure p := h

theorem diff_quotient_limit_zero_of_tate_sen (hp3 : 3 ≤ p) (hT1C : tateSenTraceCp p) (hT23 : cyclotomicTateSenProjection p) :
    AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p := by
  classical
  intro Hc c d hHc hfix hlim
  have hlim' : Tendsto (fun σ => cyclotomicDiffQuotient σ c)
      (𝓝[{σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 d) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hlim
  obtain ⟨H1, hH1o, hH1n, hH1c⟩ := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.exists_open_normal_subgroup_inertia_subset (p := p) (Hc : Set (padicInertiaSubgroup p))
    (hHc.mem_nhds Hc.one_mem)
  set S1 : Set (padicInertiaSubgroup p) := {σ | σ ∈ H1 ∧ inertiaCyclotomicCharVal p σ ≠ 1} with hS1
  set F1 := 𝓝[S1] (1 : padicInertiaSubgroup p) with hF1
  have hF1le : F1 ≤ 𝓝 1 := nhdsWithin_le_nhds
  have hF1nb : F1.NeBot := by
    rw [hF1, ← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
    intro t ht
    obtain ⟨γ, hγH, hγt, l, -, -, hγl⟩ := exists_mem_nhds_norm_cyclotomicChar_sub_one_eq hp3 H1 hH1o t ht 0
    exact ⟨γ, hγt, hγH, inertiaCyclotomicCharVal_ne_one_of_norm_sub_one hγl⟩
  have hconj : ∀ g : padicInertiaSubgroup p, Tendsto (fun σ => cyclotomicDiffQuotient σ (g • c)) F1 (𝓝 (g • d)) := by
    intro g
    have hcj : Tendsto (fun σ : padicInertiaSubgroup p => g⁻¹ * σ * g) F1
        (𝓝[{σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun σ hσ => ?_⟩
      · have hc : Continuous fun σ : padicInertiaSubgroup p => g⁻¹ * σ * g :=
          (continuous_const.mul continuous_id).mul continuous_const
        have h := hc.continuousAt (x := 1)
        rw [ContinuousAt] at h
        simp only [mul_one, inv_mul_cancel] at h
        exact h.mono_left hF1le
      · refine ⟨hH1c ?_, by rw [inertiaCyclotomicCharVal_conj]; exact hσ.2⟩
        have := hH1n g⁻¹ σ hσ.1
        rwa [inv_inv] at this
    have h := ((AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.continuous_inertia_smul g).tendsto d).comp (hlim'.comp hcj)
    refine h.congr fun σ => ?_
    simp only [Function.comp_apply, cyclotomicDiffQuotient]
    have e : σ • g • c = g • (g⁻¹ * σ * g) • c := by
      rw [← AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_mul_smul, ← AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_mul_smul]; group
    rw [e, inertiaCyclotomicCharVal_conj, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_mul, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_sub,
      AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.bd_smul_inv, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota_fix]
  obtain ⟨-, -, -, Q, hQ0, hQ1, -⟩ := hT1C 1 one_pos H1 ⊤ hH1o le_top
    (fun g _ h hh => hH1n g h hh)
  have hchi1 : ∀ σ ∈ cyclotomicCharKer p, inertiaCyclotomicCharVal p σ = 1 := fun σ hσ => by
    have : inertiaCyclotomicChar p σ = 1 := hσ
    simp only [inertiaCyclotomicCharVal, this, Units.val_one]
  have hHH0 : ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 → σ ∈ cyclotomicCharKer p := fun σ hσ =>
    show inertiaCyclotomicChar p σ = 1 from Units.ext hσ
  let O : Finset ℂ_[p] := Q.image (fun q : padicInertiaSubgroup p => q • c)
  have hcO : c ∈ O := by
    obtain ⟨q, ⟨hqQ, hq1⟩, -⟩ := hQ1 1 ⟨trivial, (cyclotomicCharKer p).one_mem⟩
    have hqH1 : q ∈ H1 := by
      have := H1.inv_mem hq1; rwa [mul_one, inv_inv] at this
    refine Finset.mem_image.2 ⟨q, hqQ, hfix q (hH1c hqH1) (hchi1 q (hQ0 q hqQ).2)⟩
  have hOst : ∀ h : padicInertiaSubgroup p, h ∈ cyclotomicCharKer p → ∀ x ∈ O, h • x ∈ O := by
    intro h hh x hx
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.1 hx
    have hhq : h * q ∈ cyclotomicCharKer p := (cyclotomicCharKer p).mul_mem hh (hQ0 q hqQ).2
    obtain ⟨q', ⟨hq'Q, hq'⟩, -⟩ := hQ1 (h * q) ⟨trivial, hhq⟩
    have ht0 : q'⁻¹ * (h * q) ∈ cyclotomicCharKer p :=
      (cyclotomicCharKer p).mul_mem ((cyclotomicCharKer p).inv_mem (hQ0 q' hq'Q).2) hhq
    refine Finset.mem_image.2 ⟨q', hq'Q, ?_⟩
    have e : h * q = q' * (q'⁻¹ * (h * q)) := by group
    rw [← AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_mul_smul, e, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_mul_smul,
      hfix _ (hH1c hq') (hchi1 _ ht0)]
  have hOim : ∀ h : padicInertiaSubgroup p, h ∈ cyclotomicCharKer p → O.image (fun x => h • x) = O := by
    intro h hh
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hOst h hh x hx
    · exact (Finset.card_image_of_injective O (MulAction.injective h)).symm.le
  let D : ℂ_[p] → ℂ_[p] := fun x => limUnder F1 (fun σ => cyclotomicDiffQuotient σ x)
  have hD : ∀ x ∈ O, Tendsto (fun σ => cyclotomicDiffQuotient σ x) F1 (𝓝 (D x)) := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    have h := hconj q
    convert h using 2
    exact h.limUnder_eq
  have hDc : D c = d := by
    have h : Tendsto (fun σ => cyclotomicDiffQuotient σ c) F1 (𝓝 d) :=
      hlim'.mono_left (nhdsWithin_mono _ fun σ hσ => ⟨hH1c hσ.1, hσ.2⟩)
    exact h.limUnder_eq
  have hpow : ∀ k : ℕ, ∑ x ∈ O, x ^ k * D x = 0 := by
    intro k
    have hfixS : (∑ x ∈ O, x ^ (k + 1)) ∈ cyclotomicTowerClosure p := by
      refine mem_cyclotomicTowerClosure_of_fixed _ fun h hh => ?_
      rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_sum]
      simp only [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_pow]
      conv_rhs => rw [← hOim h hh]
      exact (Finset.sum_image (f := fun x : ℂ_[p] => x ^ (k + 1)) (s := O) (g := fun x : ℂ_[p] => h • x)
        fun x _ y _ hxy => MulAction.injective (β := ℂ_[p]) h hxy).symm
    have hT : Tendsto (fun σ => cyclotomicDiffQuotient σ (∑ x ∈ O, x ^ (k + 1))) F1
        (𝓝 (∑ x ∈ O, ((k : ℂ_[p]) + 1) * x ^ k * D x)) := by
      simp only [cyclotomicDiffQuotient_sum]
      exact tendsto_finsetSum _ fun x hx => cyclotomicDiffQuotient_pow F1 hF1le x (D x) (hD x hx) k
    have h0 := differenceQuotient_limit_eq_zero_of_fixed hp3 hT23 H1 hH1o _ _ hfixS (tendsto_iff_norm_sub_tendsto_zero.1 hT)
    have e : ∑ x ∈ O, ((k : ℂ_[p]) + 1) * x ^ k * D x = ((k : ℂ_[p]) + 1) * ∑ x ∈ O, x ^ k * D x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_add_one_ne_zero k)
  have hpoly : ∀ P : Polynomial ℂ_[p], ∑ x ∈ O, P.eval x * D x = 0 := by
    intro P
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (∑ x ∈ O, P.coeff i * x ^ i * D x) = P.coeff i * ∑ x ∈ O, x ^ i * D x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hpow i, mul_zero]
  have key := hpoly (∏ y ∈ O.erase c, (Polynomial.X - Polynomial.C y))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at key
  rw [Finset.sum_eq_single c (fun x hx hxc => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hxc, hx⟩) (sub_self x), zero_mul])
    (fun h => absurd hcO h)] at key
  have hne : ∏ y ∈ O.erase c, (c - y) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (Finset.ne_of_mem_erase hy).symm
  rw [← hDc]
  exact (mul_eq_zero.1 key).resolve_left hne

end

end AbsoluteGrothendieck.SenDataFromTilt.D0
