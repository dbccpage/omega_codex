import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.CoveringsOfLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t y : X.Ω}
theorem commutator_fixes_root_of_unity {γ : Qb p ≃ₐ[ℚ_[p]] Qb p} (h : γ ∈ commutator _) {z : Qb p} {n : ℕ} (n0 : n ≠ 0) (e : z ^ n = 1) : γ z = z := by
  have k : ∀ (σ : Qb p ≃ₐ[ℚ_[p]] Qb p) z, z ^ n = 1 → ∃ i : ℕ, z ^ i = σ z := fun σ z e => by
    have : NeZero (orderOf z) := ⟨(isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, e⟩).orderOf_pos.ne'⟩
    obtain ⟨i, -, o⟩ := (IsPrimitiveRoot.orderOf z).eq_pow_of_pow_eq_one (ξ := σ z) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
    exact ⟨i, o⟩
  refine (Subgroup.commutator_le (H₃ := MulAction.stabilizer _ z)).2 (fun σ _ τ _ => ?_) h
  obtain ⟨w, rfl⟩ := (τ * σ).surjective z
  have e' : w ^ n = 1 := (τ * σ).injective (by rw [map_pow, e, map_one])
  obtain ⟨i, a⟩ := k σ w e'
  obtain ⟨j, b⟩ := k τ w e'
  show σ (τ (σ.symm (τ.symm (τ (σ w))))) = τ (σ w)
  rw [τ.symm_apply_apply, σ.symm_apply_apply, ← b, map_pow, ← a, map_pow, ← b, pow_right_comm]
theorem exists_commutator_moving_roots_of_p (τ : Qb p ≃ₐ[ℚ_[p]] Qb p) (hτ : ∀ c j, c ^ p ^ j = 1 → τ c = c ^ 2) : ∃ γ ∈ commutator (Qb p ≃ₐ[ℚ_[p]] Qb p), ∀ N > 0, ∃ a, a ^ p ^ (N + 1) = (p : Qb p) ∧ (γ ^ N) a ≠ a := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (NeZero.pos (p ^ 1))
  have z : ∀ {a : Qb p} {k : ℕ}, a ^ p ^ k = p → a ≠ 0 := fun e o => NeZero.ne (p : Qb p) (by rw [← e, o, zero_pow (NeZero.ne _)])
  have c : ∀ (σ : Qb p ≃ₐ[ℚ_[p]] Qb p) {a : Qb p} {k : ℕ}, a ^ p ^ k = p → (σ a / a) ^ p ^ k = 1 := fun σ a k e => by rw [div_pow, ← map_pow, e, map_natCast, div_self (NeZero.ne _)]
  have a0 := z e
  obtain ⟨γ, h, n⟩ : ∃ γ ∈ commutator (Qb p ≃ₐ[ℚ_[p]] Qb p), γ a ≠ a := by
    by_contra! H
    obtain ⟨b, f⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (a ^ 2 / τ a)).2 fun σ => by
      have o : τ (σ a) = σ (τ a) := σ.symm_apply_eq.1 (τ.symm_apply_eq.1 (H _ (Subgroup.commutator_mem_commutator (g₁ := τ⁻¹) (g₂ := σ⁻¹) trivial trivial)))
      have q := hτ _ _ (c σ e)
      have := (map_ne_zero σ).2 a0
      have := (map_ne_zero τ).2 a0
      rw [map_div₀, div_eq_iff this] at q
      rw [map_div₀, map_pow, ← o, q]
      field_simp
    have : b ^ p = p := (algebraMap ℚ_[p] (Qb p)).injective (by
      rw [pow_one] at e
      rw [map_pow, f, div_pow, ← map_pow, pow_right_comm, e, map_natCast, map_natCast, sq, mul_div_cancel_right₀ _ (NeZero.ne _)])
    have := congrArg Padic.valuation this
    rw [Padic.valuation_pow, Padic.valuation_p] at this
    exact hp.ne_one (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) this)
  refine ⟨γ, h, fun N N0 => ?_⟩
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (NeZero.pos (p ^ N))
  rw [← pow_mul, ← pow_add] at e
  refine ⟨b, e, fun o => n ?_⟩
  have c1 := c γ e
  have pw : ∀ n : ℕ, (γ ^ n) b = (γ b / b) ^ n * b := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ', AlgEquiv.mul_apply, i, map_mul, map_pow, commutator_fixes_root_of_unity h (NeZero.ne _) c1, pow_succ, mul_assoc, div_mul_cancel₀ _ (z e)]
  rw [pw, mul_eq_right₀ (z e)] at o
  obtain ⟨i, -, q⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one c1)
  have l : i ≤ N := (Nat.lt_pow_self hp.one_lt).le.trans (q ▸ orderOf_le_of_pow_eq_one N0 o)
  have := orderOf_dvd_iff_pow_eq_one.1 (q ▸ pow_dvd_pow p l)
  rwa [div_pow, div_eq_one_iff_eq a0, ← map_pow] at this
variable (K : IntermediateField ℚ_[p] (Qb p))
theorem isAlgebraic_iff_isAlgebraic_closure {x : X.Ω} : IsAlgebraic K x ↔ IsAlgebraic (Qb p) x :=
  ⟨fun h => h.tower_top _, fun h => let ⟨a, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 h; e ▸ (Algebra.IsAlgebraic.isAlgebraic a).algebraMap⟩
theorem exists_curve_over_subfield (hy : Transcendental (Qb p) y) (m : t ∈ K⟮y⟯) (m' : t ∈ (Qb p)⟮y⟯) : ∃ C, Cv K⟮y⟯ C ∧ (∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap K⟮y⟯ X.Ω) ∉ C → isPlaceOffPunctures t V) ∧
    (∀ n ∈ MaxProPUnramifiedKernel K⟮y⟯ C p, ∃ n' ∈ MaxProPUnramifiedKernel (Qb p)⟮y⟯ (puncturePlaces _ t) p, ∀ x, n'.1 x = n.1 x) ∧ ∀ g : X.Au, g y = y → (∀ c ∈ K, g (X.c c) = X.c c) → ∃ s : X.Ω ≃ₐ[K⟮y⟯] X.Ω, ∀ x, s x = g x := by
  have ky : Transcendental K y := fun h => hy ((isAlgebraic_iff_isAlgebraic_closure K).1 h)
  have : Algebra.IsAlgebraic K⟮y⟯ X.Ω := by
    have i : AlgebraicIndependent K ![y] := algebraicIndependent_unique_type_iff.2 ky
    have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← trdeg_add_eq K (Qb p) (A := X.Ω), trdeg_eq_zero, X.dim]; simp)).isAlgebraic_field
    rwa [show Set.range ![y] = {y} by simp] at b
  have pl : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants K V ↔ IsPlaceTrivialOnConstants (Qb p) V := fun V => by simp only [IsPlaceTrivialOnConstants, isAlgebraic_iff_isAlgebraic_closure]
  obtain ⟨a, b, c, d, e⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental y ky
  refine ⟨{W | (∀ c, algebraMap K _ c ∈ W) ∧ ∃ x : K⟮y⟯, x.1 ∈ tripodCoordinates t ∧ x ∉ W}, ⟨a, b, c, d, ((((Set.toFinite ({t, t⁻¹, (t - 1)⁻¹} : Set X.Ω)).preimage (f := Subtype.val)
    Subtype.val_injective.injOn).subset (t := {x | x.1 ∈ tripodCoordinates t ∧ x ≠ 0}) fun _ h => h.1).biUnion fun x hx => (rationalPointDecomposition_holds _ _ _ ∅ ⊤ ⟨a, b, c, d, e⟩).2.2 x hx.2).subset ?_⟩,
    fun V v h => ⟨(pl V).1 v, fun x hx => by_contra fun n => h ⟨fun c => v.2 _ (isAlgebraic_algebraMap c), ⟨x, ?_⟩, hx, n⟩⟩, fun n o => ?_,
    fun g a b => ⟨{ g.toRingEquiv with commutes' := fun x => ?_ }, fun _ => rfl⟩⟩
  · rintro W ⟨w, x, i, o⟩
    exact Set.mem_biUnion (x := x) ⟨i, fun z => o (z ▸ zero_mem _)⟩ ⟨w, fun z => o ((W.valuation_le_one_iff _).1 z.le)⟩
  · rcases hx with rfl | rfl | rfl
    exacts [m, inv_mem m, inv_mem (sub_mem m (one_mem _))]
  · let G : Ge K⟮y⟯ →* (X.Ω ≃ₐ[(Qb p)⟮y⟯] X.Ω) := .mk' (fun u => .ofRingEquiv (f := u.1.toRingEquiv) fun x => apply_eq_self_of_mem_adjoin (s := (u.1.restrictScalars K).restrictScalars ℚ_[p])
      (mem_Fx_insert_Cs_iff.2 ⟨u.1.commutes (AdjoinSimple.gen K y), fun a => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ ((isAlgebraic_iff_isAlgebraic_closure K).2 (isAlgebraic_algebraMap a))⟩) x.2) fun _ _ => rfl
    let Γ := G.codRestrict (Ge (Qb p)⟮y⟯) fun u => (mem_Ge_iff_fixes_algebraic _ _).2 fun x h => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 x ((isAlgebraic_iff_isAlgebraic_closure K).2 h)
    have c : Continuous Γ := (FinitelyGeneratedFields.continuous_monoidHom_galois_of_eventually_fixes G fun x => (continuous_subtype_val.tendsto' (1 : Ge K⟮y⟯) 1 rfl).eventually (FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq (E := K⟮y⟯) x)).subtype_mk _
    refine ⟨Γ n, (mem_maxProPUnramifiedKernel_iff_forall_covering m').2 fun U ⟨a, b, ⟨k, d⟩, f⟩ => Subgroup.mem_sInf.1 o (U.comap Γ) ⟨a.comap _, b.preimage c,
      exists_eq_pow_of_dvd_prime_pow Fact.out (by rw [← d, Subgroup.index_comap]; exact U.relIndex_dvd_index_of_normal _), fun V v h s i => f V ⟨(pl V).1 v, fun x hx => by_contra fun n =>
        h ⟨fun c => v.2 _ (isAlgebraic_algebraMap c), ⟨x, ?_⟩, hx, n⟩⟩ _ i⟩, fun _ => rfl⟩
    rcases hx with rfl | rfl | rfl
    exacts [m, inv_mem m, inv_mem (sub_mem m (one_mem _))]
  · obtain ⟨x, h⟩ := x
    show g x = x
    induction h using adjoin_induction with
    | mem x h => exact h ▸ a
    | algebraMap x => exact b x x.2
    | add x y _ _ h k => rw [map_add, h, k]
    | inv x _ h => rw [map_inv₀, h]
    | mul x y _ _ h k => rw [map_mul, h, k]
end ProPGrothendieck.HyperbolicCurves
