import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.SupportAndBounds
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem psi_nhds (hc : Continuous ψ) (hψ : ψ ≠ 1) : {x | ψ x = 1} ∈ 𝓝 (0 : Fv F v) := by
  obtain ⟨c, h, -⟩ := exists_conductor ψ hc hψ
  have hp := zpow_pos (residueCard_pos₃ v) c
  exact mem_of_superset ((isClopen_ball v _ hp.ne').isOpen.mem_nhds (by simpa using hp.le)) h
theorem psi_ne (hψ : ψ ≠ 1) : ∃ x, (ψ x : ℂ) ≠ 1 := by
  by_contra! e; exact hψ (AddChar.ext _ _ fun x => Subtype.ext (e x))
theorem lc_bd {K : Type} [TopologicalSpace K] [CompactSpace K] {X : Type} {u : K → X} (hu : IsLocallyConstant u)
    (P : X → ℝ → Prop) (hm : ∀ x C C', C ≤ C' → P x C → P x C') (h : ∀ k, ∃ C, P (u k) C) :
    ∃ C, ∀ k, P (u k) C := by
  choose f hf using fun x : Set.range u => show ∃ C, P x.1 C from x.2.choose_spec ▸ h _
  have := hu.range_finite.to_subtype
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨C, fun k => hm _ _ _ (hC ⟨_, rfl⟩) (hf ⟨_, k, rfl⟩)⟩
variable (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ))
theorem exists_symplecticWhittaker_support_bound (hψ : ψ ≠ 1) (h : IsWhittakerModel₂ ψ 𝒲) {W} (hW : W ∈ 𝒲) : ∃ c : ℕ, ∀ μ, ∀ k ∈ Kv n v,
    W (mS (tμ n v μ) * k) ≠ 0 → -c ≤ lastZ μ ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i := by
  obtain ⟨x₀, hx⟩ := psi_ne hψ
  obtain ⟨m, hm⟩ := exists_Kvc ((h.1.2.2.1 W hW).mem_nhds (rightTranslate_one₃ W))
  obtain ⟨c, hc⟩ := suppGL (n := n) x₀ m.succ_pos
  obtain ⟨c', hc'⟩ := whittaker_support_symplectic_torus (n := n) x₀ m
  have inv : ∀ k ∈ Kv n v, ∀ g, ∀ j ∈ Kvc n v m, W (g * j * k) = W (g * k) := fun k hk g j hj => by
    have := congrFun (hm _ (Kvc_conj (inv_mem hk) hj)) (g * k)
    simpa [mul_assoc] using this
  refine ⟨c + c', fun μ k hk h0 => ⟨?_, fun i j e => ?_⟩⟩
  · have := hc' (fun x => (ψ x : ℂ)⁻¹) (rt k W) (by simpa using hx) (h.2 _ (h.1.1 k W hW)) (inv k hk) μ h0
    omega
  · have := hc (fun x => (ψ x : ℂ)⁻¹) (fun a => W (mS a * k)) (by simpa using hx) (fun u a hu => by
      rw [siegelLevi_mul, mul_assoc, h.2 W hW _ (siegelLevi_mem_unipotentRadical_wtB_iff.2 hu), genericCharacterArg_siegelLevi]) (fun g j hj => by
      rw [siegelLevi_mul, inv k hk _ _ (Kvc_anti m.le_succ (siegelLevi_mem_symplecticCongruence hj))]) μ h0 i j e
    omega
theorem stMatG (hc : Continuous ψ) (hψ : ψ ≠ 1) : StMatG 𝒲 ψ := by
  intro θ h hE W hW
  obtain ⟨c0, h0⟩ := exists_symplecticWhittaker_support_bound 𝒲 hψ h hW
  refine ⟨c0, fun c hcc => ?_⟩
  let π := h.1.1.rep
  have hs : Smooth π := fun x => by
    simp only [Subtype.ext_iff]
    exact h.1.2.2.1 x.1 x.2
  obtain ⟨m₀, hm₀⟩ := exists_Kvc ((h.1.2.2.1 W hW).mem_nhds (rightTranslate_one₃ W))
  obtain ⟨m₁, -, hm₁⟩ := exists_level_cong_torusConj (v := v) (ws (-cumulativeExponent (n := n) c 0)) m₀
  obtain ⟨m₂, hm₂⟩ := exists_Kvc (n := n) ((continuous_genericCharacterArg 2⁻¹).continuousAt.preimage_mem_nhds
    (x := 1) (by rw [genericCharacterArg_one]; exact psi_nhds hc hψ))
  let m := m₁ + m₂ + 1
  have hfd : FiniteDimensional ℂ (fx π (Kvc n v m)) := by
    obtain ⟨S, hS, hS'⟩ := h.1.2.2.2.2 _ (Kvc_open m)
    refine FiniteDimensional.of_injective ((𝒲.subtype ∘ₗ (fx π _).subtype).codRestrict S fun x =>
      hS' _ x.1.2 fun j hj => congrArg Subtype.val (x.2 j hj)) fun x y e => ?_
    have := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext this)
  obtain ⟨D, U, l, u, -, -, -, h1, h2⟩ := abs_mat (Z := Unit) (fun _ => π) π (fun _ => hs) hs (Kvc_compact m)
    (fun _ _ _ => rfl) hfd (fun i : Fin n => mS (tμ n v (om n (i + 1)))) _
    (fun i => iwahori_factorization_symplectic (by omega) i.2) (fun _ => LinearMap.proj 1 ∘ₗ 𝒲.subtype) (fun _ a ha x => by
      have e : ψ (genericCharacterArg 2⁻¹ a) = 1 := hm₂ a (Kvc_anti (by omega) ha.1)
      simpa [e, π] using h.2 x.1 x.2 a ha.2 1) (fun _ => True) (by simp) (by simp) (mS (tμ n v (cumulativeExponent c 0)))
  refine ⟨D, fun i => U i (), l (), fun k => u (π k ⟨W, hW⟩) (),
    ((orb_lc hs _).comp_continuous continuous_subtype_val).comp fun x => u x (), fun i e he => ?_,
    fun k => ⟨fun a => ?_, fun μ hμ => ?_⟩⟩
  · by_cases e0 : e = 0
    · have := residueCard_pos₃ v
      rw [e0, norm_zero, LC.δBh_eq]; positivity
    · simpa using hE (i + 1) e (by omega) i.2 (jacEig_of π 𝒲.subtype Subtype.val_injective
        (fun f => by simp) (fun _ _ => rfl) (h1 i () e he e0))
  · rw [← h2 () _ ?_ a]
    · have : (List.ofFn fun i : Fin n => mS (tμ n v (om n (i + 1))) ^ a i).prod =
          mS (tμ n v (∑ i, a i • om n (i + 1))) := by
        rw [← t_prod, ← siegelLeviHom_apply, map_list_prod, List.map_ofFn]; simp only [Function.comp_def, map_pow, siegelLeviHom_apply]
      rw [this, ← siegelLevi_mul, ← tμ_add, ← cumulativeExponent_eq_sum]
      simp [π]
    · intro j hj
      have := s_conj (-cumulativeExponent c 0) j
      rw [tμ_neg, siegelLevi_inv, inv_inv] at this
      have h3 : _ ∈ Kvc n v m₀ := mem_Kvc.2 (this ▸ hm₁ _ (Kvc_anti (by omega) hj))
      have h4 : rt _ W = W := hm₀ _ (Kvc_conj (inv_mem k.2) h3)
      refine Subtype.ext ?_
      simp only [π, IsRightInvariantSpace.rep_val]
      conv_rhs => rw [← h4]
      simp only [rightTranslate_rightTranslate]; congr 1; group
  · by_contra h3
    obtain ⟨h4, h5⟩ := h0 μ k k.2 h3
    obtain ⟨a, ha⟩ := exists_eq_cumulativeExponent c μ (next_sub_le_of_succ_sub_le μ c (fun i j e => by have := h5 i j e; omega) (by omega))
    exact hμ a ha
theorem whittakerBoundSp_of_ne_one (hc : Continuous ψ) (hψ : ψ ≠ 1) : WhittakerBoundSp 𝒲 ψ := by
  intro θ h hE W hW
  obtain ⟨c0, h0⟩ := exists_symplecticWhittaker_support_bound 𝒲 hψ h hW
  obtain ⟨c, hc⟩ := stMatG 𝒲 hc hψ θ h hE W hW
  obtain ⟨D, U, l, u, hu, h1, h2⟩ := hc c le_rfl
  obtain ⟨C₁, hC₁⟩ := lc_bd hu (fun x C => ‖x‖ ≤ C) (fun _ _ _ h h' => h'.trans h) fun k => ⟨_, le_rfl⟩
  obtain ⟨C₂, hC₂⟩ := (Set.finite_range fun p : Fin n × Fin D × Fin D => ‖U p.1 p.2.1 p.2.2‖).bddAbove
  obtain ⟨K, E, hK⟩ := bd n D c (one_lt_residueCard₇ v) (max C₁ (max C₂ ‖l‖)) (n + |θ|)
  have hp := residueCard_pos₃ v
  have e : ∀ μ : Fin n → ℤ, δBh n v μ * qv v ^ (θ * ∑ i, (μ i : ℝ)) =
      qv v ^ ∑ j : Fin n, (θ - (n - j)) * μ j := fun μ => by
    rw [LC.δBh_eq, ← Real.rpow_add hp, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  refine ⟨|K|, c0, E, fun μ k hk => ⟨h0 μ k hk, ?_⟩⟩
  rw [mul_assoc |K|, e]
  by_cases hμ : ∀ a, μ ≠ cumulativeExponent c a
  · rw [(h2 ⟨k, hk⟩).2 μ hμ, norm_zero]; positivity
  · obtain ⟨a, rfl⟩ : ∃ a, μ = cumulativeExponent c a := by simpa using hμ
    rw [(h2 ⟨k, hk⟩).1 a]
    refine (hK (fun j => θ - (n - j)) U l _ (fun j => ?_)
      (fun i j k => le_max_of_le_right (le_max_of_le_left (hC₂ ⟨(i, j, k), rfl⟩)))
      (fun j => le_max_of_le_right (le_max_of_le_right (norm_le_pi_norm l j)))
      (fun j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (hC₁ _))) (fun i x hx => ?_) a _
      (le_add_of_nonneg_right (by positivity)) fun i => a_le c a (cumulativeExponent c a) i (.inl ?_)).1.trans ?_
    · have h3 : (j : ℝ) ≤ n := by exact_mod_cast j.2.le
      have h4 : (0 : ℝ) ≤ (j : ℕ) := by positivity
      rw [abs_le]; constructor <;> linarith [le_abs_self θ, neg_le_abs θ]
    · rw [← e, LC.sum_fundamentalCoweight₂, mul_comm θ]; exact h1 i x hx
    · rw [cumulative_succ c a i]; ring
    · gcongr; exact le_abs_self K
end SymplecticTransfer.LB
