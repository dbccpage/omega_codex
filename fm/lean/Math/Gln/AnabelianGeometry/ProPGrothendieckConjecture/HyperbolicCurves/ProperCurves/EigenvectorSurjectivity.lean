import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticInvolution

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField Nat
theorem exists_eigenvector_mod_submodule {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V] (f : Module.End k V) (U W : Submodule k V) [FiniteDimensional k W]
    (hU : U ≤ U.comap f) (hW : ∀ w ∈ W, f w ∈ W) (n : ¬ W ≤ U) : ∃ w ∈ W, w ∉ U ∧ ∃ a : k, f w - a • w ∈ U := by
  obtain ⟨y, y1, y2⟩ := SetLike.not_le_iff_exists.1 n
  have st : ∀ w ∈ W.map U.mkQ, U.mapQ U f hU w ∈ W.map U.mkQ := by
    rintro _ ⟨w, o, rfl⟩
    exact ⟨_, hW w o, rfl⟩
  have : Nontrivial (W.map U.mkQ) := ⟨⟨_, y, y1, rfl⟩, 0, fun e => y2 ((Submodule.Quotient.mk_eq_zero U).1 (congrArg Subtype.val e))⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue ((U.mapQ U f hU).restrict st)
  obtain ⟨⟨_, w, o, rfl⟩, h⟩ := ha.exists_hasEigenvector
  exact ⟨w, o, fun e => h.2 (Subtype.ext ((Submodule.Quotient.mk_eq_zero U).2 e)), a, (Submodule.Quotient.eq U).1 (congrArg Subtype.val h.apply_eq_smul)⟩
theorem iterate_factorial_eq_self_of_injective {α : Type} {ψ : α → α} (i : ψ.Injective) {B : Set α} (S : Finset α) (s : B ⊆ S) (m : Set.MapsTo ψ B B) {N : ℕ} (c : S.card ≤ N) : ∀ a ∈ B, ψ^[N !] a = a := by
  classical
  intro a o
  have := (S.finite_toSet.subset s).fintype
  let e := Equiv.ofBijective (m.restrict _ _ _) (Finite.injective_iff_bijective.1 fun x y h => Subtype.ext (i (congrArg Subtype.val h)))
  have h : (e : Equiv.Perm B) ^ N ! = 1 := orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_card.trans (by
    rw [Fintype.card_perm]
    exact Nat.factorial_dvd_factorial (le_trans (by simpa using Fintype.card_le_of_injective _ (Set.inclusion_injective s)) c)))
  exact (m.coe_iterate_restrict ⟨a, o⟩ _).symm.trans (congrArg Subtype.val ((congrFun (Equiv.Perm.coe_pow e _) _).symm.trans (DFunLike.congr_fun h _)))
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem two_le_ord_iff_exists_mul (V : Place k F) (y : F) : 2 ≤ ord V y ↔ ∃ u v, y = u * v ∧ u⁻¹ ∉ V.1 ∧ v⁻¹ ∉ V.1 := by
  simp only [mem_iff_ord, ord_inv]
  have z : ∀ u, 0 < ord V u → u ≠ 0 := by rintro _ h rfl; simp [ord_zero] at h
  constructor
  · intro h
    obtain ⟨t, t0, t1⟩ := exists_ord_eq V 1
    refine ⟨t, y / t, by field_simp, by omega, ?_⟩
    rw [ord_div V (z y (by omega)) t0]; omega
  · rintro ⟨u, v, rfl, a, b⟩
    rw [ord_mul V (z u (by omega)) (z v (by omega))]; omega
theorem exists_place_two_le_ord_of_aut (σ : F ≃ₐ[k] F) (V : Place k F) {y : F} (h : 2 ≤ ord V (σ y)) : ∃ W : Place k F, 2 ≤ ord W y := by
  obtain ⟨u, v, e, a, b⟩ := (two_le_ord_iff_exists_mul V _).1 h
  have q : ∀ u, u⁻¹ ∉ V.1 → (σ.symm u)⁻¹ ∉ V.1.comap (σ : F →+* F) := fun u o m => o (by simpa using m)
  exact ⟨⟨V.1.comap (σ : F →+* F), fun c => by simpa using V.2.1 c, fun e => q u a (e.ge (ValuationSubring.mem_top _))⟩, (two_le_ord_iff_exists_mul _ _).2 ⟨σ.symm u, σ.symm v, σ.injective (by simpa using e), q u a, q v b⟩⟩
theorem exists_affine_function_canonical_bound (σ : F ≃ₐ[k] F) (hg : 2 ≤ gen k F) : ∃ (x : F) (a b : k) (D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F), (∀ c, x ≠ algebraMap k F c) ∧ σ x = a • x + algebraMap k F b ∧ 0 ≤ D ∧
    deg D = 2 * (gen k F : ℤ) - 2 ∧ ∀ V, -D V ≤ ord V x := by
  obtain ⟨h1, -, h3⟩ := dx_algEquiv_chain_rule_and_ne_zero σ
  have := finiteDimensional_WS (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F)
  let T : Module.End k F := LinearMap.mulRight k (dx k F (σ (algebraMap (RatFunc k) F RatFunc.X))) ∘ₗ σ.toLinearMap
  have hT : ∀ a ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F), T a ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F) := fun a ha => (mem_formSubspaceOfDivisor_iff _ _).2 (h1 a _ (by rw [derivation_X_of_extendsRatFuncDeriv extendsRatFuncDeriv_dx, mul_one]; exact (mem_formSubspaceOfDivisor_iff _ _).1 ha))
  have n : ∀ w : F, ¬ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F) ≤ Submodule.span k {w} := fun w h => by
    have a := (Submodule.finrank_mono h).trans (finrank_span_le_card ({w} : Set F))
    have b : 2 ≤ Module.finrank k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F)) := hg
    simp at a; omega
  obtain ⟨w, w1, w0, l, hl⟩ := exists_eigenvector_mod_submodule T ⊥ _ bot_le hT fun h => n 0 (h.trans bot_le)
  rw [Submodule.mem_bot] at w0 hl
  rw [sub_eq_zero] at hl
  obtain ⟨u, u1, u0, m, hm⟩ := exists_eigenvector_mod_submodule T (Submodule.span k {w}) _ ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_singleton.2 ⟨l, hl.symm⟩)) hT (n w)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  replace hl : σ w * _ = _ := hl
  replace hc : _ = σ u * _ - _ := hc
  have l0 : l ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ((map_ne_zero σ).2 w0) h3 (hl.trans (zero_smul _ _))
  have u2 : u ≠ 0 := fun e => u0 (e ▸ zero_mem _)
  refine ⟨u / w, m / l, c / l, dw k w, fun d e => u0 (Submodule.mem_span_singleton.2 ⟨d, by rw [Algebra.smul_def, ← e, div_mul_cancel₀ _ w0]⟩), ?_, ((mem_formSubspaceOfDivisor_iff _ _).1 w1).resolve_left w0, deg_form_divisor_eq_two_genus_sub_two w0, fun V => ?_⟩
  · have := (map_ne_zero (algebraMap k F)).2 l0
    rw [map_div₀, ← mul_div_mul_right _ _ h3, hl, ← eq_sub_iff_add_eq.1 hc]
    simp only [Algebra.smul_def, map_div₀]
    field_simp
    ring
  · have a : 0 ≤ formOrder₂ V u := ((mem_formSubspaceOfDivisor_iff _ _).1 u1).resolve_left u2 V
    rw [ordw_eq_ord_add_ordw_one V u2] at a
    rw [form_divisor_apply_eq_formOrder, ordw_eq_ord_add_ordw_one V w0, ord_div V u2 w0]
    omega
theorem branchValues_nontrivial_card_le_six_mul_genus (hg : 2 ≤ gen k F) {x : F} {D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F} (n : ∀ c, x ≠ algebraMap k F c) (D0 : 0 ≤ D) (d : deg D = 2 * (gen k F : ℤ) - 2) (h : ∀ V, -D V ≤ ord V x) {B : Set k}
    (hB : ∀ c, c ∈ B ↔ ∃ V : Place k F, 2 ≤ ord V (x - algebraMap k F c)) : B.Nontrivial ∧ ∃ S : Finset k, B ⊆ S ∧ S.card ≤ 6 * gen k F := by
  classical
  have x0 : dx k F x ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim n
  have n' := fun c => sub_ne_zero.2 (n c)
  have o : ∀ (V : Place k F) c, ord V (x - algebraMap k F c) ≠ 0 → formOrder₂ V (dx k F x) = ord V (x - algebraMap k F c) - 1 := fun V c e => by
    rw [← (ordw_dx_eq_ord_sub_one V e).2, map_sub, Derivation.map_algebraMap, sub_zero]
  constructor
  · by_contra s
    obtain ⟨c, hc⟩ : ∃ c, ∀ a ∈ B, a = c := by
      rcases (Set.not_nontrivial_iff.1 s).eq_empty_or_singleton with rfl | ⟨c, rfl⟩
      exacts [⟨0, by simp⟩, ⟨c, by simp⟩]
    have a := deg_mono (D := dw k ((x - algebraMap k F c)⁻¹ * dx k F x)) (E := 0) fun V => by
      rw [form_divisor_apply_eq_formOrder, ordw_mul_eq_ord_add_ordw V (inv_ne_zero (n' c)) x0, ord_inv, Finsupp.zero_apply]
      by_cases e : ord V (x - algebraMap k F c) = 0
      · obtain ⟨b, hb⟩ := ord_value V one_ne_zero (ord_one V) (.inr e.ge)
        rw [← Algebra.algebraMap_eq_smul_one, sub_sub, ← map_add] at hb
        have f := hb.resolve_left (n' _)
        rw [o V (c + b) (by omega)]
        by_contra q
        rw [hc _ ((hB (c + b)).2 ⟨V, by omega⟩)] at f
        omega
      · rw [o V c e]; omega
    rw [deg_form_divisor_eq_two_genus_sub_two (mul_ne_zero (inv_ne_zero (n' c)) x0), deg_zero] at a
    omega
  · let E := dw k (dx k F x) + D + D
    have e : ∀ V, E V = formOrder₂ V (dx k F x) + D V + D V := fun _ => rfl
    have E0 : ∀ V, 0 ≤ E V := fun V => by
      have a : 0 ≤ D V := D0 V
      have b := h V
      rw [e]
      by_cases m : x ∈ V.1
      · have := ordw_dx_nonneg_of_mem V m; omega
      · rw [mem_iff_ord] at m
        rw [(ordw_dx_eq_ord_sub_one V (f := x) (by omega)).2]; omega
    let v : Place k F → k := fun V => Classical.epsilon fun c => 2 ≤ ord V (x - algebraMap k F c)
    refine ⟨E.support.image v, fun c m => ?_, Finset.card_image_le.trans ?_⟩
    · obtain ⟨V, m⟩ := (hB c).1 m
      have a : 0 ≤ D V := D0 V
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨V, Finsupp.mem_support_iff.2 (by rw [e, o V c (by omega)]; omega), ?_⟩)
      have q := ord_add_ge V (.inr m) (g := -(x - algebraMap k F (v V))) (.inr (by rw [ord_neg]; exact Classical.epsilon_spec (p := fun c => 2 ≤ ord V (x - algebraMap k F c)) ⟨c, m⟩))
      rw [show x - algebraMap k F c + -(x - algebraMap k F (v V)) = algebraMap k F (v V - c) by rw [map_sub]; ring, ord_const, map_eq_zero, sub_eq_zero] at q
      exact q.resolve_right (by decide)
    · have a : E.support.card • (1 : ℤ) ≤ deg E := Finset.card_nsmul_le_sum _ _ _ fun V m => lt_of_le_of_ne (E0 V) (Finsupp.mem_support_iff.1 m).symm
      rw [deg_add, deg_add, deg_form_divisor_eq_two_genus_sub_two x0, d, nsmul_one] at a
      omega
theorem aut_iterate_eq_self_of_two_le_genus (hg : 2 ≤ gen k F) (σ : F ≃ₐ[k] F) (z : F) : σ^[(6 * gen k F)! * (6 * gen k F)!] z = z := by
  obtain ⟨x, a, b, D, n, e, D0, d, h⟩ := exists_affine_function_canonical_bound σ hg
  obtain ⟨⟨c, hc, c', hc', cc⟩, S, s, sc⟩ := branchValues_nontrivial_card_le_six_mul_genus hg n D0 d h (B := {c | ∃ V : Place k F, 2 ≤ ord V (x - algebraMap k F c)}) fun _ => .rfl
  have a0 : a ≠ 0 := by
    rintro rfl
    exact n b (σ.injective (by rw [e, σ.commutes, zero_smul, zero_add]))
  have q : ∀ c, σ (x - algebraMap k F c) = a • (x - algebraMap k F ((c - b) / a)) := fun c => by
    have := (map_ne_zero (algebraMap k F)).2 a0
    simp only [map_sub, e, σ.commutes, Algebra.smul_def, map_div₀]
    field_simp
    ring
  have pe := iterate_factorial_eq_self_of_injective (ψ := fun c => (c - b) / a) (fun _ _ o => sub_left_injective ((div_left_inj' a0).1 o)) S s (fun c ⟨V, o⟩ => by
    obtain ⟨W, u⟩ := exists_place_two_le_ord_of_aut σ.symm V (y := σ (x - algebraMap k F c)) (by rwa [σ.symm_apply_apply])
    exact ⟨W, by rwa [q, ord_smul W a0] at u⟩) sc
  have it : ∀ (m : ℕ) c, (σ ^ m) (x - algebraMap k F c) = a ^ m • (x - algebraMap k F ((fun c => (c - b) / a)^[m] c)) := fun m => by
    induction m with
    | zero => simp
    | succ m i => exact fun c => by rw [pow_succ, AlgEquiv.mul_apply, q, map_smul, i, smul_smul, pow_succ', Function.iterate_succ_apply]
  generalize hN : 6 * gen k F = N at *
  have fx : (σ ^ N !) x = x := by
    have u := it N ! c
    have v := it N ! c'
    rw [pe c hc] at u
    rw [pe c' hc'] at v
    rw [map_sub, AlgEquiv.commutes, Algebra.smul_def] at u v
    refine mul_left_cancel₀ (sub_ne_zero.2 ((algebraMap k F).injective.ne cc)) ?_
    linear_combination (x - algebraMap k F c') * u - (x - algebraMap k F c) * v
  have tx : Transcendental k x := fun o => (const_of_algebraic o).elim n
  obtain ⟨_, f⟩ := poleDivisorDegree_holds₂ x tx
  have f' : (Module.finrank k⟮x⟯ F : ℤ) ≤ deg D := by
    rw [f]
    refine le_of_eq_of_le ?_ (deg_mono (D := 0 ⊔ -dv k x) (sup_le D0 fun V => neg_le.1 (h V)))
    rw [deg_eq_finsum]
    exact finsum_congr fun V => by rw [Finsupp.sup_apply]; rfl
  let τ : F ≃ₐ[k⟮x⟯] F := { (σ ^ N !).toRingEquiv with commutes' := fun y => algEquiv_fixes_mem_adjoin _ _ (by rintro _ rfl; exact fx) y.2 }
  have t : τ ^ N ! = 1 := orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial (orderOf_pos τ) (orderOf_le_card.trans (by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le.trans (by omega))))
  rw [Function.iterate_mul, ← AlgEquiv.coe_pow]
  exact (congrFun (AlgEquiv.coe_pow τ _) z).symm.trans (DFunLike.congr_fun t z)
theorem algHom_surjective_of_two_le_genus (hg : 2 ≤ gen k F) (θ : F →ₐ[k] F) : Function.Surjective θ := by
  obtain ⟨x, -, -, -, n, -⟩ := exists_affine_function_canonical_bound (1 : F ≃ₐ[k] F) hg
  have tx : Transcendental k (θ x) := fun o => (const_of_algebraic o).elim fun c e => n c (θ.injective (e.trans (θ.commutes c).symm))
  have f : (algebraMap k⟮θ x⟯ F).Finite := RingHom.finite_algebraMap.2 (poleDivisorDegree_holds₂ _ tx).1
  have le : k⟮θ x⟯ ≤ θ.fieldRange := IntermediateField.adjoin_simple_le_iff.2 ⟨x, rfl⟩
  let A : Algebra F F := (θ : F →+* F).toAlgebra
  have fin : @Module.Finite F F _ _ A.toModule := by
    let e := AlgEquiv.ofInjectiveField θ
    refine RingHom.Finite.of_comp_finite (f := (e.symm.toAlgHom.comp (IntermediateField.inclusion le)).toRingHom) (g := (θ : F →+* F)) ?_
    convert f using 1
    exact RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply _)
  have tw : @IsScalarTower k F F _ A.toSMul _ := @IsScalarTower.of_algebraMap_eq k F F _ _ _ _ A _ fun c => (θ.commutes c).symm
  intro y
  obtain ⟨c, e⟩ := (@finrank_eq_one_iff_of_nonzero' F F _ _ A.toModule 1 one_ne_zero).1 ((@same k _ _ _ F _ _ _ _ _ F _ A fin _ _ _ _ tw).2 hg rfl) y
  exact ⟨c, (mul_one _).symm.trans e⟩
theorem eigenvector_surjectivity_holds : ProPGrothendieck.HyperbolicCurves.AR' := by
  rintro p _ X _ L _ ⟨_, _, _, rfl⟩ hg
  exact ⟨_, mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), fun θ => aut_iterate_eq_self_of_two_le_genus hg (AlgEquiv.ofBijective θ ⟨θ.injective, algHom_surjective_of_two_le_genus hg θ⟩)⟩
end ProPGrothendieck.HyperbolicCurves
