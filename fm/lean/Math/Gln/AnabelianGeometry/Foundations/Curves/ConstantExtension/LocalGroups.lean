import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LatticeDescent
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ}

theorem exists_cong_inv_mul_at_places_over (H : LocalExtensionProperties X x t) (hN : 0 ≤ N) (u : ExtendedMatrixFamily X k) : ∃ c : G X k, ∀ V, liesOverPlace₄ X x V → Cong V N (c⁻¹ * u V) := by
  obtain ⟨r, hr⟩ := exists_bound_places_over H fun V => ((u V)⁻¹).val
  choose c hc using fun a b => WeakApproximationPlaces.approx H.ok.2.2.1 (finite_placesAbove H.ok x).toFinset (fun V => (u V).val a b)
    (fun _ => algebraMap K X.L t) (r + (N + 1)) fun V hV => H.up V ((finite_placesAbove H.ok x).mem_toFinset.1 hV)
  have h : ∀ V, liesOverPlace₄ X x V → ∃ g : G X k, Cong V N g ∧ (u V * g).val = Matrix.of c := fun V hV => by
    have h0 := valuation_unif_pos₃ (H.up V hV)
    have h1 := mul_mem_boundedValuationMatrices (hr V hV) (z := Matrix.of c - (u V).val) fun a b => hc a b V ((finite_placesAbove H.ok x).mem_toFinset.2 hV)
    rw [← zpow_add₀ h0.ne', neg_add_cancel_left] at h1
    obtain ⟨g, hg, e⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices (H.up V hV) (by omega) h1
    refine ⟨g, ⟨hg.1, fun s hs a b => (hg.2 s hs a b).trans
      (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ hs) hs.1.le (by omega))⟩, ?_⟩
    rw [Units.val_mul, e, mul_add, mul_one, Units.mul_inv_cancel_left, add_sub_cancel]
  obtain ⟨V₀, h₀⟩ := H.ex
  obtain ⟨g₀, -, e₀⟩ := h V₀ h₀
  refine ⟨u V₀ * g₀, fun V hV => ?_⟩
  obtain ⟨g, hg, e⟩ := h V hV
  rw [show u V₀ * g₀ = u V * g from Units.ext (e₀.trans e.symm), _root_.mul_inv_rev, inv_mul_cancel_right, ← one_mul g⁻¹]
  exact cong_mul_inv ⟨one_mem _, fun t _ i j => by simp⟩ hg

theorem exists_io_inv_mul_mem_kb_of_tg (H : LocalExtensionProperties X x t) (hk : 1 ≤ k) (hN : 1 ≤ N) {g : G X k} (h : g⁻¹ * tg X g ∈ Kb X x N) :
    ∃ γ : GL (Fin k) K, (io X γ)⁻¹ * g ∈ Kb X x N := by
  have h1 : x.1.valuation t ^ N < 1 := zpow_lt_one₀ (valuation_unif_pos₃ H.un) H.un.1 (by omega)
  let J : NonUnitalMatrixSubalgebra ka K k := (BoundedValuationMatrices k x (x.1.valuation t ^ N)).toNonUnitalSubalgebra fun a b ha hb i j =>
    (mul_mem_boundedValuationMatrices ha hb i j).trans (mul_le_of_le_one_right' h1.le)
  have hJ : IsNilpotentLevelSubalgebra x N J := ⟨hN, fun y hy => ⟨fun a b => (x.1.valuation_le_one_iff _).1 ((hy a b).trans h1.le),
    fun a b => (pow_mem_boundedValuationMatrices hy k a b).trans_lt (pow_lt_one₀ zero_le h1 (by omega))⟩, fun h hh => hh.2 t H.un⟩
  obtain ⟨γ, j, hj, rfl⟩ := onePlus_coset_descent_hilbert90 H hJ (mem_jj_of_mem_kb H hJ h)
  refine ⟨γ, ?_⟩
  rw [inv_mul_cancel_left]
  refine mem_congruenceSubgroup_of_sub_one_mem H hN fun V hV => ?_
  have := constantExtensionSpan_le_boundedValuationMatrices (k := k) hV (t ^ N)
  simp only [map_zpow₀] at this
  exact this (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ hj)

theorem valuation_le_pow_of_mem_maximalIdeal_pow {V : P ka K} (ht : B.IsUnif V t) (n : ℕ) (a : V.1) (h : a ∈ IsLocalRing.maximalIdeal V.1 ^ n) :
    V.1.valuation a.1 ≤ V.1.valuation t ^ n := by
  induction n generalizing a with
  | zero => rw [pow_zero]; exact V.1.valuation_le_one a
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [MulMemClass.coe_mul, map_mul, pow_succ]
      exact mul_le_mul' (ih a ha) (ht.2 _ ((V.1.valuation_lt_one_iff b).1 hb))
    · rw [AddMemClass.coe_add]; exact Valuation.map_add_le _ ha hb

theorem kb_relIndex_ne_zero (hX : X.IsValidConstantExtension) (x : P ka K) (n : ℕ) : (Kb X x n : Subgroup (G X k)).relIndex (Kb X x 0) ≠ 0 := by
  have := hX.1
  have : Finite {V // liesOverPlace₄ X x V} := finite_placesAbove hX x
  have : ∀ V : {V // liesOverPlace₄ X x V}, Finite (V.1.1 ⧸ IsLocalRing.maximalIdeal V.1.1 ^ n) := fun V => by
    have := PadicSections.H.place_isDiscreteValuationRing₂ hX.2.2.1 V.1
    have : Finite (V.1.1 ⧸ IsLocalRing.maximalIdeal V.1.1) := Nat.finite_of_card_ne_zero
      (((FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1).2.2.2.2.2.2.1 V.1).2.trans_ne (pow_ne_zero _ Nat.card_pos.ne'))
    exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
  let F : (Kb X x 0 : Subgroup (G X k)) → ∀ V : {V // liesOverPlace₄ X x V}, Fin k → Fin k → V.1.1 ⧸ IsLocalRing.maximalIdeal V.1.1 ^ n :=
    fun g V a b => Ideal.Quotient.mk _ ⟨g.1.val a b, (V.1.1.valuation_le_one_iff _).1 (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 g.2 V.1 V.2) a b)⟩
  have hF : ∀ g h, F g = F h → (g⁻¹ * h).1 ∈ Kb X x n := fun g h e => mem_kb_iff_cong.2 fun V hV =>
    ⟨mem_level_zero_iff_forall_over.1 (g⁻¹ * h).2 V hV, fun s hs => by
      have := mul_mem_boundedValuationMatrices (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 (inv_mem g.2) V hV)) (z := h.1.val - g.1.val) fun a b =>
        valuation_le_pow_of_mem_maximalIdeal_pow hs n _ (Ideal.Quotient.eq.1 (congrFun (congrFun (congrFun e.symm ⟨V, hV⟩) a) b))
      rw [one_mul, mul_sub, Units.inv_mul, ← zpow_natCast] at this
      exact this⟩
  have : Finite ((Kb X x 0 : Subgroup (G X k)) ⧸ (Kb X x n).subgroupOf (Kb X x 0)) :=
    Finite.of_injective (fun c => F c.out) fun c c' e => by
      rw [← c.out_eq, ← c'.out_eq]
      exact QuotientGroup.eq.2 (hF _ _ e)
  exact Subgroup.index_ne_zero_of_finite

theorem localGroups_of_constantExtension : E0 → ClosureApproximationDescent := fun h ka K _ _ _ X _ _ _ k hX hk x N hN => by
  have := constantExtension_finite_base hX
  obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds _ _ hX.2.1).1 x
  have H := localExtensionProperties_of_isUnif h hX ht
  refine ⟨fun _ => mem_kb_iff_cong, exists_cong_inv_mul_at_places_over H hN, fun g hg => ?_, ?_⟩
  · rcases hN.eq_or_lt with rfl | h0
    · exact exists_rational_inv_mul_mem_of_twist H hg
    · exact exists_io_inv_mul_mem_kb_of_tg H hk h0 hg
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN
    exact kb_relIndex_ne_zero hX x n
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
