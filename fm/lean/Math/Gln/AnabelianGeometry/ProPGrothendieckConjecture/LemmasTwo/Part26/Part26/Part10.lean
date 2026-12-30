import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
section
variable {K M : Type} [Field K] [Field M] [Algebra K M] {v : AbsoluteValue M ℝ} (hv : IsNonarchimedean v)
include hv
theorem th_Eval {θ : M ≃ₐ[K] M} (t1 : ∀ a, v (θ a) = v a) (t2 : ∀ a, v a ≤ 1 → v (θ a - a) < 1) {x y : M} (x0 : x ≠ 0) (e : v x = v y) (h : v (θ x - x) < v x) : v (θ y - y) < v y := by
  have u : v (y / x) = 1 := by rw [map_div₀, e, div_self (e ▸ (v.pos x0).ne')]
  have := abv_apply_mul_sub_mul_lt hv (σ := ⟨θ, t1⟩) h (show v (θ (y / x) - y / x) < v (y / x) from u.symm ▸ t2 _ u.le)
  rwa [mul_div_cancel₀ _ x0] at this
omit hv in
theorem value_map_inv_sub_inv_lt {θ : M ≃ₐ[K] M} (t1 : ∀ a, v (θ a) = v a) {x : M} (h : v (θ x - x) < v x) : v (θ x⁻¹ - x⁻¹) < v x⁻¹ := by
  have p0 : 0 < v x := (v.nonneg _).trans_lt h
  have x0 : x ≠ 0 := v.pos_iff.1 p0
  rw [map_inv₀, inv_sub_inv ((map_ne_zero θ).2 x0) x0, map_div₀, map_mul, t1, map_inv₀, div_lt_iff₀ (mul_pos p0 p0), ← mul_assoc, inv_mul_cancel₀ p0.ne', one_mul, v.map_sub]
  exact h
theorem exists_prime_to_p_order_faithful_on_zpowers (df : DecompositionFieldImmediate) [FiniteDimensional K M] [IsGalois K M] {p : ℕ} [hp : Fact p.Prime] (vp : v (p : M) < 1) {π : M} (π0 : π ≠ 0) :
    ∃ θ : M ≃ₐ[K] M, (∀ a, v a ≤ 1 → v (θ a - a) < 1) ∧ (∃ m, ¬ p ∣ m ∧ θ ^ m = 1) ∧
      ∀ a, ∀ n : ℤ, v a = v π ^ n → v (θ a - a) < v a → ∃ (k : ℕ) (g : K), v a ^ p ^ k = v (algebraMap K M g) := by
  obtain ⟨θ, t1, t2, t3, t4⟩ := exists_prime_to_p_order_faithful_on_powers hv df (K := K) vp π0
  refine ⟨θ, t2, t3, fun a n e h => ?_⟩
  have a0 : a ≠ 0 := v.pos_iff.1 ((v.nonneg _).trans_lt h)
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, ← map_pow] at e
    rw [e]; exact t4 j (th_Eval hv t1 t2 a0 e h)
  · rw [zpow_neg, zpow_natCast, ← map_pow, ← inv_inj, inv_inv, ← map_inv₀] at e
    obtain ⟨k, g, q⟩ := t4 j (th_Eval hv t1 t2 (inv_ne_zero a0) e (value_map_inv_sub_inv_lt t1 h))
    exact ⟨k, g⁻¹, by rw [map_inv₀, map_inv₀, ← q, ← e, map_inv₀, inv_pow, inv_inv]⟩
end
theorem th_cl {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Subgroup G} (o : IsOpen (U : Set G)) {S : Set G} (h : ∀ θ, ∀ u ∈ U, θ ∈ S → θ * u ∈ S) : IsClosed S := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ m => Filter.mem_of_superset ((o.preimage (continuous_const_mul θ⁻¹)).mem_nhds (by simp [U.one_mem])) fun x hx q => m ?_)
  have := h x _ (U.inv_mem hx) q
  simpa using this
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem mul_pow_apply_eq_pow_apply_of_fixes_normal (L : IntermediateField K F) [Normal K L] {θ u : F ≃ₐ[K] F} (hu : ∀ x ∈ L, u x = x) (n : ℕ) : ∀ a ∈ L, ((θ * u) ^ n) a = (θ ^ n) a := by
  have st : ∀ a ∈ L, θ a ∈ L := fun a h => (θ.restrictNormal_commutes L ⟨a, h⟩) ▸ (θ.restrictNormal L ⟨a, h⟩).2
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a h
    rw [pow_succ, pow_succ]
    show ((θ * u) ^ n) (θ (u a)) = (θ ^ n) (θ a)
    rw [hu a h, ih _ (st a h)]
variable [IsGalois K F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
include hv
theorem exists_abv_pow_eq_abv_algebraMap (df : DecompositionFieldImmediate) {a : F} (a0 : a ≠ 0) : ∃ n ≠ 0, ∃ g : K, v a ^ n = v (algebraMap K F g) := by
  let L := FiniteGaloisIntermediateField.adjoin K ({a} : Set F)
  have aL : a ∈ L.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K _ rfl
  have hw : IsNonarchimedean (v.comp (algebraMap L F).injective) := fun x y => hv _ _
  exact th_tor hw df (K := K) (a := ⟨a, aL⟩) fun q => a0 (congrArg Subtype.val q)
theorem th_ne (df : DecompositionFieldImmediate) {p : ℕ} [Fact p.Prime] (vp : v (p : F) < 1) (A : Finset F) {π : F} (π0 : π ≠ 0) (hπ : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, v a = v π ^ n) :
    ∃ θ : F ≃ₐ[K] F, ∀ a ∈ A, (v a ≤ 1 → v (θ a - a) < 1) ∧ (∃ m, ¬ p ∣ m ∧ (θ ^ m) a = a) ∧
      (v (θ a - a) < v a → ∃ (k : ℕ) (g : K), v a ^ p ^ k = v (algebraMap K F g)) := by
  classical
  let L := FiniteGaloisIntermediateField.adjoin K ((insert π A : Finset F) : Set F)
  have sub : ∀ a ∈ insert π A, a ∈ L.toIntermediateField := fun a h => FiniteGaloisIntermediateField.subset_adjoin K _ (Finset.mem_coe.2 h)
  have hw : IsNonarchimedean (v.comp (algebraMap L F).injective) := fun x y => hv _ _
  obtain ⟨θ, t2, ⟨m, pm, tm⟩, t3⟩ := exists_prime_to_p_order_faithful_on_zpowers hw df (K := K) (p := p) (show v ((p : L) : F) < 1 by simpa using vp) (π := ⟨π, sub π (Finset.mem_insert_self _ _)⟩)
    fun q => π0 (congrArg Subtype.val q)
  have cm : ∀ x : L, θ.liftNormal F x = θ x := fun x => θ.liftNormal_commutes F x
  have pw : ∀ (n : ℕ) (x : L), ((θ.liftNormal F) ^ n) x = (θ ^ n) x := fun n => n.rec (fun _ => rfl) fun n ih x => by
    rw [pow_succ, pow_succ]; exact (congrArg _ (cm x)).trans (ih _)
  refine ⟨θ.liftNormal F, fun a ha => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : L, (x : F) = a := ⟨⟨a, sub a (Finset.mem_insert_of_mem ha)⟩, rfl⟩
  refine ⟨fun h => by rw [cm x]; exact t2 x h, ⟨m, pm, by rw [pw, tm]; rfl⟩, fun h => ?_⟩
  obtain ⟨n, hn⟩ := hπ _ ha (v.pos_iff.1 ((v.nonneg _).trans_lt h))
  rw [cm x] at h
  exact t3 x n hn h
theorem th_inf (df : DecompositionFieldImmediate) {p : ℕ} [Fact p.Prime] (vp : v (p : F) < 1) (lc : ∀ A : Finset F, ∃ π ≠ 0, ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, v a = v π ^ n) :
    ∃ θ : F ≃ₐ[K] F, (∀ a, v a ≤ 1 → v (θ a - a) < 1) ∧ (∀ a, ∃ m, ¬ p ∣ m ∧ (θ ^ m) a = a) ∧
      ∀ a, v (θ a - a) < v a → ∃ (k : ℕ) (g : K), v a ^ p ^ k = v (algebraMap K F g) := by
  classical
  let C : Finset F → Set (F ≃ₐ[K] F) := fun A => {θ | ∀ a ∈ A, (v a ≤ 1 → v (θ a - a) < 1) ∧ (∃ m, ¬ p ∣ m ∧ (θ ^ m) a = a) ∧
      (v (θ a - a) < v a → ∃ (k : ℕ) (g : K), v a ^ p ^ k = v (algebraMap K F g))}
  have cl : ∀ A, IsClosed (C A) := fun A => th_cl (IntermediateField.fixingSubgroup_isOpen (FiniteGaloisIntermediateField.adjoin K (A : Set F)).toIntermediateField) fun θ u hu h a m => by
    have fx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu
    have aL : a ∈ (FiniteGaloisIntermediateField.adjoin K (A : Set F)).toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K _ (Finset.mem_coe.2 m)
    have e : (θ * u) a = θ a := congrArg θ (fx a aL)
    rw [e]
    exact ⟨(h a m).1, (h a m).2.1.imp fun n y => ⟨y.1, by rw [mul_pow_apply_eq_pow_apply_of_fixes_normal _ fx n a aL]; exact y.2⟩, (h a m).2.2⟩
  obtain ⟨θ, hθ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun A B => ⟨A ∪ B, fun θ h a m => h a (Finset.mem_union_left _ m), fun θ h a m => h a (Finset.mem_union_right _ m)⟩)
    (fun A => (lc A).elim fun π h => th_ne hv df vp A h.1 h.2) (fun A => (cl A).isCompact) cl
  have k := fun a => Set.mem_iInter.1 hθ {a} a (Finset.mem_singleton_self a)
  exact ⟨θ, fun a => (k a).1, fun a => (k a).2.1, fun a => (k a).2.2⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
