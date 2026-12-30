import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CuspFromInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FixedTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CountingHomomorphisms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
open scoped TensorProduct
section
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] [IsGalois E Ω] {V : ValuationSubring Ω}
theorem u2_per (g : Ω ≃ₐ[E] Ω) (y : Ω) : ∃ n, 0 < n ∧ (g ^ n) y = y := by
  have := (MulAction.stabilizer (Ω ≃ₐ[E] Ω) y).quotient_finite_of_isOpen (stabilizer_isOpen_of_isIntegral (K := E) y)
  obtain ⟨n, a, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := MulAction.stabilizer (Ω ≃ₐ[E] Ω) y) Subgroup.index_ne_zero_of_finite g
  exact ⟨n, a, b⟩
theorem u2_val {g : Ω ≃ₐ[E] Ω} (h : ∀ z, g z ∈ V ↔ z ∈ V) (y : Ω) : V.valuation (g y) = V.valuation y := by
  have e : (V.valuation.comap (g : Ω →+* Ω)).IsEquiv V.valuation := Valuation.isEquiv_iff_val_le_one.2 fun {x} => by simp [h]
  have k : ∀ a b, V.valuation (g a) < V.valuation (g b) ↔ V.valuation a < V.valuation b := fun a b => e.lt_iff_lt
  obtain ⟨n, n0, hn⟩ := u2_per g y
  rcases lt_trichotomy (V.valuation (g y)) (V.valuation y) with l | l | l
  · have := strictAnti_nat_of_succ_lt (f := fun i => V.valuation ((g ^ i) y)) (fun i => by
      induction i with
      | zero => simpa using l
      | succ i ih => rw [pow_succ' _ (i + 1), pow_succ' _ i]; exact (k _ _).2 (by rwa [← pow_succ'])) n0
    simp [hn] at this
  · exact l
  · have := strictMono_nat_of_lt_succ (f := fun i => V.valuation ((g ^ i) y)) (fun i => by
      induction i with
      | zero => simpa using l
      | succ i ih => rw [pow_succ' _ (i + 1), pow_succ' _ i]; exact (k _ _).2 (by rwa [← pow_succ'])) n0
    simp [hn] at this
omit [IsGalois E Ω] in
theorem map_mem_iff_of_valuation_sub_lt_one₂ {s : Ω ≃ₐ[E] Ω} (h : ∀ x ∈ V, V.valuation (s x - x) < 1) (z : Ω) : s z ∈ V ↔ z ∈ V := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => by simpa using add_mem ((V.valuation_le_one_iff _).1 (h z m).le) m⟩
  have a : V.valuation z⁻¹ < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).2 (.inr (by rwa [inv_inv]))
  have := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at this
  exact this.elim (fun e => n (e ▸ zero_mem _)) fun e => e m
theorem u2_wild (hV : ∀ n : ℕ, n ≠ 0 → V.valuation n = 1) {g : Ω ≃ₐ[E] Ω} (h : ∀ z ≠ 0, V.valuation (g z - z) < V.valuation z) : g = 1 := by
  refine AlgEquiv.ext fun z => by_contra fun n => ?_
  replace n : g z - z ≠ 0 := sub_ne_zero.2 n
  have v0 : V.valuation (g z - z) ≠ 0 := by simpa using n
  have k : ∀ i : ℕ, V.valuation (g z - z - (g ^ i) (g z - z)) < V.valuation (g z - z) := fun i => by
    induction i with
    | zero => simpa [pos_iff_ne_zero] using n
    | succ i ih =>
      have e := V.valuation.map_sub_eq_of_lt_left ih
      rw [sub_sub_cancel] at e
      have := V.valuation.map_sub_lt ih (e ▸ h _ ((map_ne_zero (g ^ i)).2 n))
      rwa [sub_sub, add_sub_cancel, ← AlgEquiv.mul_apply, ← pow_succ'] at this
  obtain ⟨m, m0, hm⟩ := u2_per g z
  have := V.valuation.map_sum_lt (s := Finset.range m) v0 fun i _ => k i
  simp only [Finset.sum_sub_distrib (f := fun _ => g z - z), map_sub, ← AlgEquiv.mul_apply, ← pow_succ] at this
  rw [Finset.sum_range_sub fun i => (g ^ i) z, hm, Finset.sum_const, nsmul_eq_mul] at this
  simp [hV m m0.ne'] at this
theorem u2_comm [CharZero Ω] [IsAlgClosed Ω] (hV : ∀ n : ℕ, n ≠ 0 → V.valuation n = 1) {τ δ : Ω ≃ₐ[E] Ω} (hτ : ∀ z, τ z ∈ V ↔ z ∈ V) (hζ : ∀ n ≠ 0, ∀ ζ, ζ ^ n = 1 → τ ζ = ζ)
    (hδ : ∀ x ∈ V, V.valuation (δ x - x) < 1) : τ * δ * τ⁻¹ = δ := by
  have v1 := u2_val hτ
  have v2 := u2_val (map_mem_iff_of_valuation_sub_lt_one₂ hδ)
  have v3 : ∀ (i : ℕ) y, V.valuation ((δ ^ i) y) = V.valuation y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro y; rw [pow_succ, AlgEquiv.mul_apply, ih, v2]
  refine mul_inv_eq_one.1 (u2_wild hV fun z z0 => ?_)
  obtain ⟨y, rfl⟩ := δ.surjective z
  obtain ⟨x, rfl⟩ := τ.surjective y
  have x0 : x ≠ 0 := by simpa using z0
  have y0 : τ x ≠ 0 := by simpa using z0
  have vx : V.valuation x ≠ 0 := by simpa using x0
  have k : ∀ i : ℕ, V.valuation ((δ ^ i) x / x - (δ x / x) ^ i) < 1 := fun i => by
    induction i with
    | zero => simp [x0]
    | succ i ih =>
      have := V.valuation.map_add_lt (hδ ((δ ^ i) x / x) (by rw [← V.valuation_le_one_iff, map_div₀, v3, div_self vx])) ih
      rw [show (δ ^ (i + 1)) x / x - (δ x / x) ^ (i + 1) = (δ ((δ ^ i) x / x) - (δ ^ i) x / x + ((δ ^ i) x / x - (δ x / x) ^ i)) * (δ x / x) by
        have := (map_ne_zero δ).2 x0
        rw [pow_succ' δ, AlgEquiv.mul_apply, map_div₀, pow_succ]; field_simp; ring]
      rwa [map_mul, map_div₀ _ (δ x), v2, div_self vx, mul_one]
  obtain ⟨n, n0, hn⟩ := u2_per δ x
  have := NeZero.mk n0.ne'
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  obtain ⟨ζ, m, l⟩ : ∃ ζ ∈ Polynomial.nthRootsFinset n (1 : Ω), V.valuation (δ x / x - ζ * 1) < 1 := by
    by_contra! o
    have := k n
    rw [hn, div_self x0, Valuation.map_sub_swap, ← one_pow n, hω.pow_sub_pow_eq_prod_sub_mul _ _ n0, map_prod] at this
    exact this.not_ge (Finset.one_le_prod' o)
  rw [mul_one] at l
  have l1 := l
  rw [← v1, map_sub, hζ n n0.ne' ζ ((Polynomial.mem_nthRootsFinset n0 _).1 m)] at l1
  have l2 := hδ (τ x / x) (by rw [← V.valuation_le_one_iff, map_div₀, v1, div_self vx])
  have vp : 0 < V.valuation x := pos_iff_ne_zero.2 vx
  have e : (τ * δ * τ⁻¹ * δ⁻¹) (δ (τ x)) - δ (τ x) = (τ (δ x / x) - ζ - (δ x / x - ζ)) * τ x - (δ (τ x / x) - τ x / x) * δ x := by
    have := (map_ne_zero δ).2 x0
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply, map_div₀]
    field_simp
    ring
  rw [e, v2, v1]
  refine V.valuation.map_sub_lt ?_ ?_
  · rw [map_mul, v1]; exact mul_lt_of_lt_one_left vp (V.valuation.map_sub_lt l1 l)
  · rw [map_mul, v2]; exact mul_lt_of_lt_one_left vp l2
end
theorem u2_two {k Ω Ω' : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] {J : Ω →+* Ω'} (hJ : ∀ c, J (algebraMap k Ω c) = algebraMap Ω Ω' (algebraMap k Ω c))
    {x : Ω} (ha : Algebra.IsAlgebraic k⟮x⟯ Ω) (ht : Transcendental Ω (J x)) (hb : Algebra.IsAlgebraic Ω⟮J x⟯ Ω') :
    (∀ s : Ω ≃ₐ[k] Ω, ∃ τ : Ω' ≃+* Ω', ∀ z, τ (algebraMap Ω Ω' z) = algebraMap Ω Ω' (s z) ∧ τ (J z) = J z) ∧
      ∃ V : ValuationSubring Ω', ∀ z, algebraMap Ω Ω' z ∈ V ∧ V.valuation (J z - algebraMap Ω Ω' z) < 1 := by
  obtain ⟨J', c, e⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental (algebraMap k Ω) J hJ _ rfl x ha ht
  obtain ⟨φ, i, hφ⟩ := exists_injective_tensorProduct_ringHom (F := k) (algebraMap Ω Ω') J hJ fun n z hz a o =>
    Fintype.linearIndependent_iff.1 (c.ld n z hz) a (Subtype.ext (by simpa [Algebra.smul_def, e] using o))
  let ε := RingEquiv.ofBijective φ.rangeRestrict ⟨fun a b o => i (congrArg Subtype.val o), φ.rangeRestrict_surjective⟩
  have h1 : ∀ z, φ (z ⊗ₜ 1) = algebraMap Ω Ω' z := fun z => by simp [hφ]
  have h2 : ∀ z, φ (1 ⊗ₜ z) = J z := fun z => by simp [hφ]
  refine ⟨fun s => ?_, ?_⟩
  · have : IsAlgClosure φ.range Ω' := ⟨inferInstance, ⟨isAlgebraic_subring_map_of_adjoin (.id Ω') φ.range (J x) (fun a => ⟨_, h1 a⟩) ⟨_, h2 x⟩ hb⟩⟩
    let σ := (Algebra.TensorProduct.congr s (AlgEquiv.refl : Ω ≃ₐ[k] Ω)).toRingEquiv
    have := fun w => IsAlgClosure.equivOfEquiv_algebraMap Ω' Ω' (ε.symm.trans (σ.trans ε)) (ε w)
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at this
    exact ⟨_, fun z => ⟨by rw [← h1, ← h1]; exact this _, by rw [← h2]; exact (this _).trans (by change φ _ = _; simp [σ])⟩⟩
  · obtain ⟨V, a, b⟩ := Ideal.image_subset_nonunits_valuationSubring _ (RingHom.ker_ne_top ((Algebra.TensorProduct.lmul' k (S := Ω)).toRingHom.comp ε.symm.toRingHom))
    refine ⟨V, fun z => ⟨a ⟨_, h1 z⟩, V.mem_nonunits_iff.1 (b ⟨ε (1 ⊗ₜ z - z ⊗ₜ 1), by simp, ?_⟩)⟩⟩
    rw [← h1, ← h2, ← map_sub]
    rfl
theorem u2_fin {k Ω L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field L] (h1 : Algebra.trdeg k Ω = 1) {N : IntermediateField k Ω} (f : N.FG) (j : L →+* N)
    {C : Set (ValuationSubring L)} (c : C.Finite) : {W : ValuationSubring N | (∀ a, algebraMap k N a ∈ W) ∧ W.comap j ≠ ⊤ ∧ W.comap j ∈ C}.Finite := by
  refine (c.biUnion (t := fun A => {W | (∀ a, algebraMap k N a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A}) fun A _ => ?_).subset fun W ⟨a, b, m⟩ =>
    Set.mem_biUnion m ⟨a, rfl, not_forall.1 fun o => b (top_unique fun x _ => o x)⟩
  rcases Set.eq_empty_or_nonempty {W : ValuationSubring N | (∀ a, algebraMap k N a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A} with q | ⟨W, a, rfl, x, hx⟩
  · rw [q]; exact Set.finite_empty
  refine (NodalFibres.finite_poles_of_nonconstant h1 f (j x) fun o => hx ?_).subset fun W' ⟨a', b, _⟩ => ⟨a', fun o => hx (b ▸ o)⟩
  obtain ⟨d, hd⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o
  have : algebraMap k N d = j x := Subtype.ext hd
  show j x ∈ W
  exact this ▸ a d
theorem map_mem_cusp_iff_of_actsTriviallyOnProGroup {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
    (p2 : p ≠ 2) (pP : p ∈ P) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p})
    {τ : Ω ≃+* Ω} (al : ∀ x, IsAlgebraic K x → IsAlgebraic K (τ x)) (sa : ActsTriviallyOnProGroup P L C τ) {x} (hx : ∀ s ∈ NuS L C P, s.1 x = x) {V} (pl : IsPlaceTrivialOnConstants K V) (hC : V.comap (algebraMap L Ω) ∈ C) : τ x ∈ V ↔ x ∈ V := by
  have fx : ∀ u w : ProPGrothendieck.Ge L, w * u⁻¹ ∈ NuS L C P → u.1 x = x → w.1 x = x := fun u w m e => by
    have : w.1 (u.1.symm x) = x := hx _ m
    rwa [u.1.symm_apply_eq.2 e.symm] at this
  obtain ⟨M, le, xM, fM, hM⟩ : ∃ M : IntermediateField K Ω, L ≤ M ∧ x ∈ M ∧ M.FG ∧ ∀ s : Ω ≃ₐ[L] Ω, s x = x → ∀ z ∈ M, s z = z :=
    ⟨L ⊔ K⟮x⟯, le_sup_left, (le_sup_right : K⟮x⟯ ≤ _) (mem_adjoin_simple_self K x), fg_sup f (fg_adjoin_of_finite (Set.finite_singleton x)), fun s e z m =>
      hs_fix s (S := {y | s y = y}) (fun _ => id) z ((sup_le (fun y q => subset_adjoin K _ (s.commutes ⟨y, q⟩)) (adjoin.mono K _ _ (Set.singleton_subset_iff.2 e)) : L ⊔ K⟮x⟯ ≤ adjoin K {y | s y = y}) m)⟩
  have := hs_alg le
  obtain ⟨fD, -, -, kl, -⟩ := kl_main p P K Ω L M le C _ f fM d c rfl
  refine (mem_iff_mem_of_stabilizer_le (p := p) fM (by rw [← d, hs_tr, hs_tr]) fD (exists_commutator_notMem_extension fixed_tower_holds p2 ι f d c na le fM le_rfl) pl (V' := V.comap (τ : Ω →+* Ω))
    ⟨fun e => pl.1 (eq_top_iff.2 fun y _ => τ.apply_symm_apply y ▸ (e.ge trivial : τ.symm y ∈ V.comap (τ : Ω →+* Ω))), fun y hy => pl.2 _ (al y hy)⟩ hC (fun u hu => ?_) xM).symm
  obtain ⟨v, w, a, -, b⟩ := sa ⟨hsU u.1 fun z m => u.1.commutes ⟨z, le m⟩, (hs_mem _).2 ((hs_mem _).1 u.2)⟩
  refine ⟨⟨hsU w.1 (hM _ (fx _ w b (u.1.commutes ⟨x, xM⟩))), (hs_mem _).2 ((hs_mem _).1 w.2)⟩, fun z => (hu (τ z)).trans (iff_of_eq (congrArg (· ∈ V) (a z).2)), ?_⟩
  exact (kl _ _ fun _ => rfl).2 pP (fun s m => hM _ (hx s m)) b
end ProPGrothendieck.HyperbolicCurves
