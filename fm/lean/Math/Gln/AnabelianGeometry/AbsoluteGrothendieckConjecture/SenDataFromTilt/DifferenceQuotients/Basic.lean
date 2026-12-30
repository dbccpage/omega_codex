import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.DenseSolutions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.CoboundaryOnKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.PowerNorm

namespace AbsoluteGrothendieck.SenDataFromTilt.D0

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicInt_norm_pow_sub_one_of_not_dvd₂ (u : ℤ_[p]) (hu : ‖u - 1‖ < 1) (m : ℕ) (hm : ¬ p ∣ m) :
    ‖u ^ m - 1‖ = ‖u - 1‖ := by
  have hterm : ∀ i : ℕ, ‖u ^ i - 1‖ ≤ ‖u - 1‖ := by
    intro i
    obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow u 1 i
    rw [one_pow] at ht
    rw [ht, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  have hS : ‖(∑ i ∈ Finset.range m, u ^ i) - (m : ℤ_[p])‖ < 1 := by
    have e : (∑ i ∈ Finset.range m, u ^ i) - (m : ℤ_[p]) =
        ∑ i ∈ Finset.range m, (u ^ i - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      (fun i _ => hterm i)) hu
  have hm1 : ‖(m : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hm
  have hS1 : ‖∑ i ∈ Finset.range m, u ^ i‖ = 1 := by
    have e : ∑ i ∈ Finset.range m, u ^ i =
        (m : ℤ_[p]) + ((∑ i ∈ Finset.range m, u ^ i) - (m : ℤ_[p])) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hm1]; exact hS.ne'), hm1]
    exact max_eq_left hS.le
  rw [← geom_sum_mul, norm_mul, hS1, one_mul]

theorem inertiaCyclotomicCharVal_pow (σ : padicInertiaSubgroup p) (n : ℕ) : inertiaCyclotomicCharVal p (σ ^ n) = inertiaCyclotomicCharVal p σ ^ n := by
  simp only [inertiaCyclotomicCharVal, map_pow, Units.val_pow_eq_pow_val]

theorem norm_inertiaCyclotomicCharVal_pow_prime_pow_sub_one (hp3 : 3 ≤ p) (σ : padicInertiaSubgroup p) (l v : ℕ) (hl : 1 ≤ l)
    (h : ‖inertiaCyclotomicCharVal p σ - 1‖ = (p : ℝ) ^ (-(l : ℤ))) :
    ‖inertiaCyclotomicCharVal p (σ ^ (p ^ v)) - 1‖ = (p : ℝ) ^ (-((l + v : ℕ) : ℤ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hle : ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [h, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
  rw [inertiaCyclotomicCharVal_pow, AbsoluteGrothendieck.SenOperatorRankOne.A.norm_pow_prime_pow_sub_one hp3 _ hle v, PadicInt.norm_p_pow, h, ← zpow_add₀ hp0]
  congr 1; push_cast; ring

theorem exists_mem_nhds_norm_cyclotomicChar_sub_one_eq (hp3 : 3 ≤ p) (H1 : Subgroup (padicInertiaSubgroup p)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (U : Set (padicInertiaSubgroup p)) (hU : U ∈ 𝓝 (1 : padicInertiaSubgroup p)) (L : ℕ) :
    ∃ γ : padicInertiaSubgroup p, γ ∈ H1 ∧ γ ∈ U ∧ ∃ l : ℕ, L ≤ l ∧ 1 ≤ l ∧
      ‖inertiaCyclotomicCharVal p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) := by
  obtain ⟨N, hNo, -, hNS⟩ := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.exists_open_normal_subgroup_inertia_subset (p := p) (U ∩ (H1 : Set (padicInertiaSubgroup p)))
    (Filter.inter_mem hU (hH1.mem_nhds H1.one_mem))
  obtain ⟨γ0, hγ0⟩ := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_gamma (p := p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h1 : ‖inertiaCyclotomicCharVal p γ0 - 1‖ = (p : ℝ) ^ (-(1 : ℤ)) := by
    obtain ⟨t, ht⟩ := hγ0
    have e : inertiaCyclotomicCharVal p γ0 - 1 = (p : ℤ_[p]) * (1 + p * t) := by
      have := ht; rw [sub_eq_iff_eq_add] at this; rw [this]; ring
    have hu : ‖(1 : ℤ_[p]) + p * t‖ = 1 := by
      have hpt : ‖(p : ℤ_[p]) * t‖ < 1 := by
        rw [norm_mul, PadicInt.norm_p]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _))
          (inv_lt_one_of_one_lt₀ hp1)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hpt.ne'),
        norm_one]
      exact max_eq_left hpt.le
    rw [e, norm_mul, hu, mul_one, PadicInt.norm_p, zpow_neg_one]
  have : Finite (padicInertiaSubgroup p ⧸ N) := N.quotient_finite_of_isOpen hNo
  obtain ⟨i, j, hij, hq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (QuotientGroup.mk (γ0 ^ n) : padicInertiaSubgroup p ⧸ N))
  have hq' := QuotientGroup.eq.1 hq
  have hpowN : ∀ a b : ℕ, a < b → (γ0 ^ a)⁻¹ * γ0 ^ b ∈ N → γ0 ^ (b - a) ∈ N := by
    intro a b hab h
    have e : γ0 ^ b = γ0 ^ a * γ0 ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, inv_mul_cancel_left] at h
    exact h
  obtain ⟨n, hn0, hnN⟩ : ∃ n : ℕ, n ≠ 0 ∧ γ0 ^ n ∈ N := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, hpowN i j h hq'⟩
    · refine ⟨i - j, by omega, hpowN j i h ?_⟩
      have := N.inv_mem hq'
      rwa [mul_inv_rev, inv_inv] at this
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.out.ne_one
  have hlvm : ‖inertiaCyclotomicCharVal p (γ0 ^ m) - 1‖ = (p : ℝ) ^ (-(1 : ℤ)) := by
    rw [inertiaCyclotomicCharVal_pow, padicInt_norm_pow_sub_one_of_not_dvd₂ _ (by rw [h1, zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hp1)
      m hm, h1]
  have hlvn : ‖inertiaCyclotomicCharVal p (γ0 ^ (p ^ a * m)) - 1‖ = (p : ℝ) ^ (-((1 + a : ℕ) : ℤ)) := by
    rw [pow_mul']
    exact norm_inertiaCyclotomicCharVal_pow_prime_pow_sub_one hp3 _ 1 a le_rfl (by exact_mod_cast hlvm)
  refine ⟨(γ0 ^ (p ^ a * m)) ^ (p ^ L), (hNS (N.pow_mem hnN _)).2, (hNS (N.pow_mem hnN _)).1,
    1 + a + L, by omega, by omega, ?_⟩
  exact norm_inertiaCyclotomicCharVal_pow_prime_pow_sub_one hp3 _ (1 + a) L (by omega) hlvn

theorem smul_eq_self_of_mem_cyclotomicLayer (m : ℕ) (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ (p ^ m)) (σ : padicInertiaSubgroup p)
    (hσ : ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) (x : ℂ_[p])
    (hx : x ∈ AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ) : σ • x = x := by
  have hz : σ • ζ = ζ := (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.fixesRootOfUnityIff_holds (p := p) m ζ hζ σ).2 hσ
  unfold AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hz
  | algebraMap r => exact completedMaxUnramified_fix σ _ r.2
  | add x y _ _ hx hy => rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.bd_smul_add, hx, hy]
  | inv x _ hx => rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.bd_smul_inv, hx]
  | mul x y _ _ hx hy => rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_mul, hx, hy]

theorem inertiaCyclotomicCharVal_conj (g σ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (g⁻¹ * σ * g) = inertiaCyclotomicCharVal p σ := by
  have e : inertiaCyclotomicChar p (g⁻¹ * σ * g) = inertiaCyclotomicChar p σ := by
    rw [map_mul, map_mul, map_inv, mul_comm (inertiaCyclotomicChar p g)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  simp only [inertiaCyclotomicCharVal, e]

theorem inertia_smul_mem_cyclotomicTowerClosure (σ : padicInertiaSubgroup p) (x : ℂ_[p]) (hx : x ∈ cyclotomicTowerClosure p) : σ • x ∈ cyclotomicTowerClosure p := by
  intro h hh
  have hk : σ⁻¹ * h * σ ∈ cyclotomicCharKer p := by
    have e := inertiaCyclotomicCharVal_conj σ h
    have hh1 : inertiaCyclotomicCharVal p h = 1 := by
      have : inertiaCyclotomicChar p h = 1 := hh
      simp only [inertiaCyclotomicCharVal, this, Units.val_one]
    rw [hh1] at e
    show inertiaCyclotomicChar p (σ⁻¹ * h * σ) = 1
    exact Units.ext e
  have e : h * σ = σ * (σ⁻¹ * h * σ) := by group
  erw [← AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_mul_smul, e, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_mul_smul, hx _ hk]

theorem sub_mem_cyclotomicTowerClosure {x y : ℂ_[p]} (hx : x ∈ cyclotomicTowerClosure p) (hy : y ∈ cyclotomicTowerClosure p) :
    x - y ∈ cyclotomicTowerClosure p := fun h hh => by
  erw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_sub, hx h hh, hy h hh]

theorem algebraMap_mul_mem_cyclotomicTowerClosure (a : ℚ_[p]) {x : ℂ_[p]} (hx : x ∈ cyclotomicTowerClosure p) :
    algebraMap ℚ_[p] ℂ_[p] a * x ∈ cyclotomicTowerClosure p := fun h hh => by
  erw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_mul, hx h hh, completedMaxUnramified_fix h _ (algebraMap_mem_completedMaxUnramified a)]

theorem padicComplex_norm_sub_le_max₂ (a b : ℂ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have h := IsUltrametricDist.norm_add_le_max a (-b)
  rwa [← sub_eq_add_neg, norm_neg] at h

theorem map_padic_mul_of_bounded_additive (R : ℂ_[p] →+ ℂ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ x ∈ cyclotomicTowerClosure p, ‖R x‖ ≤ C * ‖x‖) (a : ℚ_[p]) (x : ℂ_[p]) (hx : x ∈ cyclotomicTowerClosure p) :
    R (algebraMap ℚ_[p] ℂ_[p] a * x) = algebraMap ℚ_[p] ℂ_[p] a * R x := by
  have hrat : ∀ q : ℚ, R ((q : ℂ_[p]) * x) = (q : ℂ_[p]) * R x := fun q => by
    have := map_ratCast_smul R ℂ_[p] ℂ_[p] q x
    simpa only [smul_eq_mul] using this
  have hkey : ∀ ε : ℝ, 0 < ε →
      ‖R (algebraMap ℚ_[p] ℂ_[p] a * x) - algebraMap ℚ_[p] ℂ_[p] a * R x‖ ≤
        ε * (max (C * ‖x‖) ‖R x‖) := by
    intro ε hε
    obtain ⟨q, hq⟩ := Padic.rat_dense p a hε
    have hqc : ((q : ℚ_[p]) : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (q : ℚ_[p]) := rfl
    have hqc' : algebraMap ℚ_[p] ℂ_[p] (q : ℚ_[p]) = (q : ℂ_[p]) := map_ratCast _ q
    have e : R (algebraMap ℚ_[p] ℂ_[p] a * x) - algebraMap ℚ_[p] ℂ_[p] a * R x =
        R (algebraMap ℚ_[p] ℂ_[p] (a - q) * x) - algebraMap ℚ_[p] ℂ_[p] (a - q) * R x := by
      have e2 : algebraMap ℚ_[p] ℂ_[p] a * x =
          algebraMap ℚ_[p] ℂ_[p] (a - q) * x + (q : ℂ_[p]) * x := by
        rw [map_sub, hqc']; ring
      rw [e2, map_add, hrat, map_sub, hqc']; ring
    rw [e]
    have hn : ‖algebraMap ℚ_[p] ℂ_[p] (a - q)‖ = ‖a - q‖ := padicComplex_norm_algebraMap _
    refine (padicComplex_norm_sub_le_max₂ _ _).trans (max_le ?_ ?_)
    · refine (hR _ (algebraMap_mul_mem_cyclotomicTowerClosure _ hx)).trans ?_
      rw [norm_mul, hn]
      calc C * (‖a - q‖ * ‖x‖) = ‖a - q‖ * (C * ‖x‖) := by ring
        _ ≤ ε * max (C * ‖x‖) ‖R x‖ :=
          mul_le_mul hq.le (le_max_left _ _) (mul_nonneg hC (norm_nonneg _)) hε.le
    · rw [norm_mul, hn]
      exact mul_le_mul hq.le (le_max_right _ _) (norm_nonneg _) hε.le
  set M := max (C * ‖x‖) ‖R x‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_right _ _)
  have h0 : ‖R (algebraMap ℚ_[p] ℂ_[p] a * x) - algebraMap ℚ_[p] ℂ_[p] a * R x‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rcases hM.eq_or_lt with h | h
    · have := hkey 1 one_pos; rw [← h, mul_zero] at this; linarith
    · have := hkey (ε / M) (div_pos hε h)
      rw [div_mul_cancel₀ _ h.ne'] at this; linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end

end AbsoluteGrothendieck.SenDataFromTilt.D0
