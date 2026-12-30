import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.RelationRow

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem finrank_span_eq_iff_exists_minor_ne_zero {K M T : Type} [Field K] [Finite T] (y : M → T → K) (n : ℕ) (h : finrank K (span K (Set.range y)) ≤ n) :
    finrank K (span K (Set.range y)) = n ↔ ∃ (u : Fin n → M) (t : Fin n → T), (Matrix.of fun i k => y (u i) (t k)).det ≠ 0 := by
  have := Fintype.ofFinite T
  refine ⟨?_, fun ⟨u, t, d⟩ => h.antisymm ?_⟩
  · rintro rfl
    obtain ⟨f, a, -, b⟩ := exists_fun_fin_finrank_span_eq K (Set.range y)
    choose u hu using a
    have := exists_fun_fin_finrank_span_eq K (Set.range (Matrix.of f).col)
    rw [← Matrix.rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := Matrix.of f) b, Fintype.card_fin] at this
    obtain ⟨g, a, -, c⟩ := this
    choose t ht using a
    refine ⟨u, t, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 ?_)).ne_zero⟩
    exact (funext fun k => funext fun i => (congrFun (ht k) i).symm.trans (congrFun (hu i) _).symm : g = Matrix.col (.of fun i k => y (u i) (t k))) ▸ c
  · have := (Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 d.isUnit)).of_comp (v := y ∘ u) (LinearMap.funLeft K K t)
    exact ((finrank_span_eq_card this).trans (Fintype.card_fin n)).ge.trans (finrank_mono (span_mono (Set.range_comp_subset_range _ _)))
theorem sa_cg {O R R' K M : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [CommRing R'] [TopologicalSpace R'] [CommRing K] {θ : O →* R} {θ' : O →* R'} {a : R →+* K} {a' : R' →+* K}
    {κ : M → O → O} (h : CocycleSpan θ a = CocycleSpan θ' a') (e : ∀ x, a (θ x) = a' (θ' x)) : SpansCohomologyEndomorphisms θ a κ ↔ SpansCohomologyEndomorphisms θ' a' κ := by simp only [SpansCohomologyEndomorphisms, CoboundarySpan, h, e]
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {o : Subring (PadicAlgCl p)}
theorem map_kappa_eq_of_Fx {N} (h : L.FixesCocycles N 1) {R : Type} [Monoid R] {θ : L.O →* R} (k : ∀ x, L.l x = 1 → θ x = 1) (u : N) (y) : θ (L.κ u y) = θ y := by
  rw [← div_mul_cancel (L.κ u y) y, map_mul, k, one_mul]
  rw [map_div, div_eq_one]
  exact funext fun i => Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective (congrFun (h u u.2 (fun y => algebraMap ℚ_[p] _ ((L.l y).toAdd i : ℤ_[p]))
    ⟨(continuous_algebraMap _ _).comp (continuous_subtype_val.comp ((continuous_apply i).comp L.l.continuous)), by simp⟩) y))
theorem finiteOrderCharacter_isLocallyConstant {R : Type} [Monoid R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) : IsLocallyConstant ψ := by
  obtain ⟨n, h⟩ := h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_all.2 fun i => (((isLocallyConstant_toZModPow₉ n).comp_continuous ((continuous_apply i).comp L.l.continuous)).eventually_eq x)).mono fun y e => ?_
  rw [← div_mul_cancel y x, map_mul, h _ fun i => ?_, one_mul]
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_div, toAdd_div, Pi.sub_apply, map_sub, sub_eq_zero]; exact e i
theorem finiteOrderCharacter_ker_and_pow_eq_one {R : Type} [Monoid R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) : (∀ x, L.l x = 1 → ψ x = 1) ∧ ∃ n, ∀ x, ψ x ^ p ^ n = 1 :=
  h.elim fun n h => ⟨fun x e => h x (by simp [e]), n, fun x => map_pow ψ x _ ▸ h _ (by simp)⟩
theorem finiteOrderCharacter_of_pow_eq_one_on_basis {R : Type} [CommMonoid R] [TopologicalSpace R] [T2Space R] [ContinuousMul R] {ψ : L.O →* R} (c : Continuous ψ) (k : ∀ x, L.l x = 1 → ψ x = 1) (n : ℕ)
    (h : ∀ x i, L.l x = ofAdd (Pi.single i 1) → ψ x ^ p ^ n = 1) : L.IsFiniteOrderMovingCharacter ψ := ⟨n, fun x d => by
  choose v hv using d
  obtain ⟨y, hy⟩ := L.onto (ofAdd v)
  rw [← div_mul_cancel x (y ^ p ^ n), map_mul, k, one_mul, map_pow]
  · exact DFunLike.congr_fun (continuous_hom_ext_ker_basis_lifts L (a := ψ ^ p ^ n) (b := 1) (c.pow _) continuous_const (fun x e => by simp [k x e]) fun i => (L.onto _).imp fun x e => ⟨h x i e, e⟩) y
  · rw [map_div, div_eq_one, map_pow, hy]
    exact funext fun i => (hv i).trans (by simp [← ofAdd_nsmul]; rfl)⟩
theorem norm_constantCoeff_sub_one_lt_one (h : IsIntegersOfFiniteExtension o) {σ : Type} {θ : L.O →* MvPowerSeries σ o} (c : Continuous θ) (x) : ‖(constantCoeff (θ x - 1)).1‖ < 1 := (r0_le h _).lt_of_ne fun e => by
  have := integers_isDiscreteValuationRing h
  obtain ⟨n, u⟩ := exists_pow_prime_pow_mem_nhds_one L.S.pro x ((isOpen_lt (f := fun x => ‖(constantCoeff (θ x - 1)).1‖) ((continuous_subtype_val.comp ((WithPiTopology.continuous_constantCoeff o).comp
    (c.sub continuous_const))).norm) (continuous_const (y := 1))).mem_nhds (by simp))
  obtain ⟨r, v⟩ := exists_add_pow_prime_pow_eq hp.out (constantCoeff (θ x - 1)) 1 n
  refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := constantCoeff (θ (x ^ p ^ n) - 1)) (b := p * -(constantCoeff (θ x - 1) * r)) ?_).elim (fun w => ne_of_lt u ((isUnit_iff_norm_eq_one₂ h _).1 w))
    fun w => (r0_p (p := p)).ne ((isUnit_iff_norm_eq_one₂ h (p : o)).1 (isUnit_of_mul_isUnit_left w))
  convert ((isUnit_iff_norm_eq_one₂ h _).2 e).pow (p ^ n)
  simp only [map_sub, map_one, map_pow, sub_add_cancel] at v ⊢
  linear_combination v
variable (Φ : UniversalCharacter₂ L o)
theorem exists_universalCharacter_eq_one_add_X (i) : ∃ x, Φ.θ x = 1 + X i ∧ L.l x = ofAdd (Pi.single i 1) := (L.onto _).imp fun x e => ⟨(Φ.val x).2 i e, e⟩
theorem exists_ringHom_comp_universalCharacter_eq {o' : Subring (PadicAlgCl p)} (l : o ≤ o') (h : IsIntegersOfFiniteExtension o') {σ : Type} {θ : L.O →* MvPowerSeries σ o'} (c : Continuous θ) (k : ∀ x, L.l x = 1 → θ x = 1) :
    ∃ b : _ →+* _, Continuous b ∧ (∀ x, b (C x) = C (Subring.inclusion l x)) ∧ b.toMonoidHom.comp Φ.θ = θ := by
  choose x x1 x2 using exists_universalCharacter_eq_one_add_X Φ
  obtain ⟨b, b1, b2, b3⟩ := ev_ex l (fun i => θ (x i) - 1) h fun i => norm_constantCoeff_sub_one_lt_one h c _
  exact ⟨b, b1, b2, continuous_hom_ext_ker_basis_lifts L (b1.comp Φ.ct.1) c (fun y e => by simp [k y e, (Φ.val y).1 e]) fun i => ⟨x i, by simp [x1, b3], x2 i⟩⟩
theorem exists_torsionPoint_comp_universalCharacter_eq {ψ : L.O →* (PadicAlgCl p)} (h : L.IsFiniteOrderMovingCharacter ψ) : ∃ a, IsTorsionPointEvaluation a ∧ a.toMonoidHom.comp Φ.θ = ψ := by
  choose x x1 x2 using exists_universalCharacter_eq_one_add_X Φ
  obtain ⟨k, n, h'⟩ := finiteOrderCharacter_ker_and_pow_eq_one h
  obtain ⟨a, ⟨a1, a2⟩, -⟩ := (ev_holds p o _ Φ.oi).2.1 (fun i => ψ (x i)) n fun i => h' _
  exact ⟨a, a1, continuous_hom_ext_ker_basis_lifts L (a1.1.comp Φ.ct.1) (finiteOrderCharacter_isLocallyConstant h).continuous (fun y e => by simp [k y e, (Φ.val y).1 e]) fun i => ⟨x i, (congrArg a (x1 i)).trans (a2 i), x2 i⟩⟩
theorem continuous_twist_universalCharacter {χ : L.O →* o} (h : L.IsFiniteOrderMovingCharacter χ) : Continuous (cs χ * Φ.θ :) ∧ ∀ x, L.l x = 1 → (cs χ * Φ.θ) x = 1 :=
  ⟨(WithPiTopology.continuous_C.comp (finiteOrderCharacter_isLocallyConstant h).continuous).mul Φ.ct.1, fun x e => by simp [(finiteOrderCharacter_ker_and_pow_eq_one h).1 x e, (Φ.val x).1 e]⟩
theorem exists_translation_universalCharacter {χ : L.O →* o} (h : L.IsFiniteOrderMovingCharacter χ) : ∃ b : _ →+* _, Continuous b ∧ Function.Injective b ∧ (∀ x, b (C x) = C x) ∧ b.toMonoidHom.comp Φ.θ = cs χ * Φ.θ := by
  obtain ⟨b, b1, b2, b3⟩ := exists_ringHom_comp_universalCharacter_eq Φ le_rfl Φ.oi (continuous_twist_universalCharacter Φ h).1 (continuous_twist_universalCharacter Φ h).2
  have h' : L.IsFiniteOrderMovingCharacter ((Units.coeHom o).comp χ.toHomUnits⁻¹) := h.imp fun n h x d => by simpa [Units.ext_iff] using h x d
  obtain ⟨c, c1, c2, c3⟩ := exists_ringHom_comp_universalCharacter_eq Φ le_rfl Φ.oi (continuous_twist_universalCharacter Φ h').1 (continuous_twist_universalCharacter Φ h').2
  refine ⟨b, b1, Function.LeftInverse.injective (g := c) (DFunLike.congr_fun (ev_ext (a := c.comp b) (b := .id _) (c1.comp b1) continuous_id (fun x => (congrArg c (b2 x)).trans (c2 _)) fun i => ?_)), b2, b3⟩
  obtain ⟨x, e, -⟩ := exists_universalCharacter_eq_one_add_X Φ i
  have : c (b (Φ.θ x)) = Φ.θ x := by
    erw [DFunLike.congr_fun b3 x, map_mul, c2, DFunLike.congr_fun c3 x, ← mul_assoc, ← map_mul, (χ.toHomUnits x).mul_inv, map_one, one_mul]
  simpa [e] using this
theorem exists_map_universalCharacter_ne_one {K : Type} [Ring K] (a : _ →+* K) {i} (h : a (X i) ≠ 0) : ∃ x, a (Φ.θ x) ≠ 1 := (exists_universalCharacter_eq_one_add_X Φ i).imp fun x e => by simpa [e.1] using h
theorem Ch_comp_mul_theta_of_Tp {a} (t : IsTorsionPointEvaluation a) {χ : L.O →* o} (h : L.IsFiniteOrderMovingCharacter χ) : L.IsFiniteOrderMovingCharacter (a.toMonoidHom.comp (cs χ * Φ.θ)) := by
  obtain ⟨n, u⟩ := t.2.2
  obtain ⟨m, v⟩ := (finiteOrderCharacter_ker_and_pow_eq_one h).2
  refine finiteOrderCharacter_of_pow_eq_one_on_basis (t.1.comp (continuous_twist_universalCharacter Φ h).1) (fun x e => (congrArg a ((continuous_twist_universalCharacter Φ h).2 x e)).trans (map_one a)) (n + m) fun x i e => show a (C (χ x) * Φ.θ x) ^ _ = 1 from ?_
  rw [(Φ.val x).2 i e, map_mul, mul_pow, pow_add, pow_mul _ (p ^ n), pow_mul _ (p ^ n), u, pow_right_comm, ← map_pow a, ← map_pow C, v]; simp
theorem spanningIffMinorNonvanishing_holds : SpanningIffMinorNonvanishing := by
  intro p _ E _ _ _ W h2 ax L o Φ N fx
  classical
  obtain ⟨z, hz⟩ := exists_cocycle_koszul_values L h2 ax Φ.oi Φ.ct.1
  let F (u : N) (t : (_ × _) × _ × _) := z t.1 (L.κ u (L.z t.2.1)) * (Φ.θ (L.z t.2.2) - 1) - z t.1 (L.κ u (L.z t.2.2)) * (Φ.θ (L.z t.2.1) - 1)
  refine ⟨Set.range fun s : (Fin ((2 * L.h + 2) * (2 * L.h + 2)) → _) × (_ → _) => (Matrix.of fun i k => F (s.1 i) (s.2 k)).det, fun K _ a n => ?_⟩
  have f := map_kappa_eq_of_Fx fx fun x => (Φ.val x).1
  have st : ∀ u, ∀ w ∈ CocycleSpan Φ.θ a, w ∘ L.k N u ∈ CocycleSpan Φ.θ a := fun u w m => (span_le (p := (CocycleSpan Φ.θ a).comap (LinearMap.funLeft K K (L.k N u)))).2 (by
    rintro _ ⟨w, v, rfl⟩; exact comp_mem_cocycleSpan a (z := w ∘ L.κ u) ⟨v.1.comp ((continuous_uncurry_kappa L).comp (Continuous.prodMk_right _)), fun x y => by simp [v.2, f]⟩) m
  have b := coboundarySpan_le_cocycleSpan a Φ.ct.1
  obtain ⟨k, nk⟩ := exists_relationRowVector_ne_zero L h2 ax Φ.oi Φ.ct.1 a n
  obtain ⟨s, ns⟩ : ∃ s, a (Φ.θ (L.z s)) - 1 ≠ 0 := by cases k <;> exact ⟨_, by simpa [dm, sub_eq_zero, eq_comm (a := (1 : K))] using nk⟩
  let ω : CocycleSpan Φ.θ a →ₗ[K] _ × _ → K := (LinearMap.pi fun t => (a (Φ.θ (L.z t.2)) - 1) • .proj (L.z t.1) - (a (Φ.θ (L.z t.1)) - 1) • .proj (L.z t.2)) ∘ₗ Submodule.subtype _
  have kω : ∀ w, ω.rangeRestrict w = 0 ↔ w.1 ∈ CoboundarySpan Φ.θ a := fun w => Subtype.ext_iff.trans ⟨fun e => mem_span_singleton.2 ⟨w.1 (L.z s) / (a (Φ.θ (L.z s)) - 1), sub_eq_zero.1
    (cocycleSpan_eq_zero_of_generators L h2 ax Φ.oi Φ.ct.1 a _ (sub_mem (smul_mem _ _ (b (mem_span_singleton_self _))) w.2) (funext fun t => by
      have : (a (Φ.θ (L.z t)) - 1) * w.1 (L.z s) - (a (Φ.θ (L.z s)) - 1) * w.1 (L.z t) = 0 := congrFun e (s, t)
      change _ / _ * (a (Φ.θ (L.z t)) - 1) - w.1 (L.z t) = 0
      field_simp; linear_combination this))⟩, fun m => (mem_span_singleton.1 m).elim fun c e => funext fun t => by
        change (a (Φ.θ (L.z t.2)) - 1) * w.1 (L.z t.1) - (a (Φ.θ (L.z t.1)) - 1) * w.1 (L.z t.2) = 0
        simp only [← e, Pi.smul_apply, smul_eq_mul]; ring⟩
  choose ρ e using fun u => sa_ex _ ω.surjective_rangeRestrict kω (LinearMap.funLeft K K (L.k N u)) (st u) fun w m => (span_singleton_le_iff_mem _
    ((CoboundarySpan Φ.θ a).comap (LinearMap.funLeft K K (L.k N u)))).2 (subset_span (funext fun x => congrArg (a · - 1) (f u x))) m
  obtain ⟨_, rk⟩ := finrank_cocycleSpan L h2 ax Φ.oi Φ.ct.1 a n
  have r := ω.rangeRestrict.finrank_range_add_finrank_ker
  rw [LinearMap.range_rangeRestrict, finrank_top, rk, show LinearMap.ker ω.rangeRestrict = (CoboundarySpan Φ.θ a).comap (CocycleSpan Φ.θ a).subtype from Submodule.ext kω, (comapSubtypeEquivOfLe b).finrank_eq, CoboundarySpan,
    finrank_span_singleton (Function.ne_iff.2 ⟨L.z s, ns⟩ : (fun x => a (Φ.θ x) - 1) ≠ 0), Nat.add_right_cancel_iff] at r
  let Ψ : End K (LinearMap.range ω) →ₗ[K] (_ × _) × _ × _ → K := LinearMap.pi fun t => .proj t.2 ∘ₗ Submodule.subtype _ ∘ₗ LinearMap.applyₗ (ω.rangeRestrict ⟨_, comp_mem_cocycleSpan a (hz t.1).1⟩)
  have i : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun g u => LinearMap.ext (ω.surjective_rangeRestrict.forall.2 fun w => by
    rw [show w = ∑ i, (w.1 (L.z i) / a (dm (Φ.θ ∘ L.z - 1) k)) • ⟨_, comp_mem_cocycleSpan a (hz (i, k)).1⟩ from sub_eq_zero.1 (Subtype.ext (cocycleSpan_eq_zero_of_generators L h2 ax Φ.oi Φ.ct.1 a _ (Subtype.prop _) (sub_eq_zero.2 (by
      rw [coe_sum]; exact (sum_smul_koszul_cocycle_comp_eq L a (fun i => (hz i).2) nk ((relationRow_eq_zero_iff_exists_cocycleSpan L h2 ax Φ.oi Φ.ct.1 a (.inl n) _).2 ⟨_, w.2, rfl⟩)).symm))))]
    simp only [map_sum, map_smul, show ∀ t, g (ω.rangeRestrict ⟨_, comp_mem_cocycleSpan a (hz t).1⟩) = 0 from fun t => Subtype.ext (funext fun s => congrFun u (t, s)), LinearMap.zero_apply]
    try simp)
  have q : finrank K (span K (Set.range (Ψ ∘ ρ))) = finrank K (span K (Set.range ρ)) := by rw [Set.range_comp, ← map_span, ← (equivMapOfInjective _ i _).finrank_eq]
  have d : finrank K (End K (LinearMap.range ω)) = _ := (finrank_linearMap ..).trans (by rw [r])
  rw [sa_iff _ ω.surjective_rangeRestrict kω _ st b ρ e, Set.exists_range_iff, Prod.exists]
  refine Iff.trans ⟨fun t => by rw [q, t, finrank_top, d], fun t => eq_top_of_finrank_eq (by rw [← q, t, d])⟩ ((finrank_span_eq_iff_exists_minor_ne_zero _ _ (q.trans_le ((finrank_le _).trans_eq d))).trans
    (exists₂_congr fun u t => Eq.congr_left (Eq.trans (congrArg _ (Matrix.ext fun i k => ?_)) (a.map_det _).symm) |>.not))
  exact (congrFun (congrArg Subtype.val (e _ _)) _).trans (by simp [ω, F, ProfiniteLayer.k, mul_comm])
theorem mvPowerSeries_X_ne_zero₃ {σ : Type} (i : σ) : (X i : MvPowerSeries σ o) ≠ 0 := fun e => by simpa using congrArg (coeff (.single i 1)) e
theorem powerSeriesCharacterStatement_of_torsionPointsDense (dn : TorsionPointsDense) : PowerSeriesCharacterStatement := by
  intro p _ E _ _ _ W h2 ax L N o σ K _ _ θ a h fx c k n s
  obtain ⟨Φ⟩ := (universalCharacterExists_holds p E W h2 ax L).2 o h
  obtain ⟨b, b1, -, rfl⟩ := exists_ringHom_comp_universalCharacter_eq Φ le_rfl h c k
  obtain ⟨S, hS⟩ := spanningIffMinorNonvanishing_holds p E W h2 ax L o Φ N fx
  obtain ⟨f, m, z⟩ := (hS K (a.comp b) n).1 ((sa_cg (Zs_comp_eq_Zs_baseChange L h2 ax h Φ.ct.1 b a h b1 n) fun _ => rfl).2 s)
  obtain ⟨_, -, ⟨t, t1, t2⟩, -⟩ := dn p o _ h (f * X ⟨0, by have := L.four; omega⟩) (mul_ne_zero (fun e => z (by simp [e])) (mvPowerSeries_X_ne_zero₃ _))
  rw [map_mul, mul_ne_zero_iff] at t2
  have n := exists_map_universalCharacter_ne_one Φ t t2.2
  exact ⟨_, by simpa using Ch_comp_mul_theta_of_Tp Φ t1 (χ := 1) ⟨0, fun _ _ => rfl⟩, fun e => n.elim fun x n => n (DFunLike.congr_fun e x),
    (sa_cg (cocycleSpan_eq_cocycleSpan_comp L h2 ax h Φ.ct.1 t t1.1 (.inl n)) fun _ => rfl).1 ((hS _ t n).2 ⟨f, m, t2.1⟩)⟩
theorem auxiliary_statement_holds₅ : SpansForUniversalCharacter := by
  rintro p _ E _ _ _ W h2 ax L o Φ N χ fx ⟨ψ, c, n, s⟩ h
  obtain ⟨a, t, rfl⟩ := exists_torsionPoint_comp_universalCharacter_eq Φ c
  obtain ⟨S, hS⟩ := spanningIffMinorNonvanishing_holds p E W h2 ax L o Φ N fx
  have n := DFunLike.ne_iff.1 n
  obtain ⟨f, m, z⟩ := (hS _ a n).1 ((sa_cg (cocycleSpan_eq_cocycleSpan_comp L h2 ax Φ.oi Φ.ct.1 a t.1 (.inl n)) fun _ => rfl).2 s)
  obtain ⟨b, b1, b2, -, b3⟩ := exists_translation_universalCharacter Φ h
  have f0 := (map_ne_zero_iff b b2).2 (mul_ne_zero (fun e : f = 0 => z (by simp [e])) (mvPowerSeries_X_ne_zero₃ ⟨0, by have := L.four; omega⟩))
  have k : ∀ (K : Type) [Field K] (a : _ →+* K) {i}, a (b (f * X i)) ≠ 0 → (∃ x, a ((cs χ * Φ.θ) x) ≠ 1) ∧ SpansCohomologyEndomorphisms (cs χ * Φ.θ) a (L.k N) := fun K _ a _ u => by
    rw [map_mul, map_mul, mul_ne_zero_iff] at u
    have n := exists_map_universalCharacter_ne_one Φ (a.comp b) u.2
    exact b3 ▸ ⟨n, (sa_cg (Zs_comp_eq_Zs_baseChange L h2 ax Φ.oi Φ.ct.1 b a Φ.oi b1 n) fun _ => rfl).1 ((hS _ _ n).2 ⟨f, m, u.1⟩)⟩
  refine ⟨(k _ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 f0)).2, _, f0, ?_⟩
  rintro a t u _ rfl
  obtain ⟨n, s⟩ := k _ a u
  exact ⟨Ch_comp_mul_theta_of_Tp Φ t h, DFunLike.ne_iff.2 n, (sa_cg (cocycleSpan_eq_cocycleSpan_comp L h2 ax Φ.oi (continuous_twist_universalCharacter Φ h).1 a t.1 (.inl n)) fun _ => rfl).1 s⟩
theorem constantCoeff_comp_universalCharacter : constantCoeff.toMonoidHom.comp Φ.θ = 1 := continuous_hom_ext_ker_basis_lifts L ((WithPiTopology.continuous_constantCoeff o).comp Φ.ct.1) continuous_const (fun x e => by simp [(Φ.val x).1 e])
  fun i => (exists_universalCharacter_eq_one_add_X Φ i).imp fun x e => ⟨by simp [e.1], e.2⟩
theorem c6_of (dn : TorsionPointsDense) : C6 := by
  intro p _ E _ _ _ W h2 ax L o Φ x f f0 h l
  classical
  obtain ⟨J, j1, j2⟩ := (splitCocycle_holds p E W h2 ax L o _ _ _ Φ.oi Φ.ct.1 Φ.ct.1).2.1
  obtain ⟨z, hz⟩ := exists_cocycle_koszul_values L h2 ax Φ.oi Φ.ct.1
  have e : ∀ i k, J x i * dm (Φ.θ ∘ L.z - 1) k = J x k * dm (Φ.θ ∘ L.z - 1) i := fun i k => by
    have : z (i, k) x = 0 := by_contra fun n => by
      obtain ⟨_, -, ⟨t, t1, t2⟩, -⟩ := dn p o _ Φ.oi _ (mul_ne_zero f0 n)
      rw [map_mul, mul_ne_zero_iff] at t2
      exact t2.2 (h t _ t1 t2.1 (hz _).1)
    rw [j1 _ (hz _).1, ← sub_eq_zero] at *
    simpa [show ∀ l, z _ (L.z l) = _ from congrFun (hz (i, k)).2, mul_sub, Pi.single_apply, -Fintype.sum_sum_type] using this
  have cm : ∀ (A d : MvPowerSeries (Fin L.d) o) i, constantCoeff d = 0 → coeff (.single i 1) (A * d) = constantCoeff A * coeff (.single i 1) d := fun A d i u => by
    simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, u]
  have j0 : ∀ k, constantCoeff (J x k) = 0 := fun k => by_contra fun n => by
    have d0 : constantCoeff (dm (Φ.θ ∘ L.z - 1) k) = 0 := by cases k <;> simp [dm, show ∀ y, constantCoeff (Φ.θ y) = 1 from DFunLike.congr_fun (constantCoeff_comp_universalCharacter Φ)]
    choose A hA using fun i => show dm (Φ.θ ∘ L.z - 1) k ∣ J x k * X i by
      obtain ⟨y, u, -⟩ := exists_universalCharacter_eq_one_add_X Φ i
      rw [eq_sub_of_add_eq' u.symm, show Φ.θ y - 1 = _ from j1 _ (isContinuousCocycle_sub_one Φ.ct.1) y, Finset.mul_sum]
      exact Finset.dvd_sum fun i _ => mul_left_comm (J y i) _ _ ▸ Dvd.dvd.mul_left (by
        cases i
        exacts [Dvd.intro_left _ (e (.inr _) k), dvd_neg.1 (Dvd.intro_left _ ((e (.inl _) k).trans (mul_neg _ _)))]) _
    have q : ∀ i s, constantCoeff (J x k) * (if s = i then 1 else 0) = constantCoeff (A i) * coeff (.single s 1) (dm (Φ.θ ∘ L.z - 1) k) := fun i s => by
      rw [← cm _ _ _ d0, mul_comm (A i), ← hA, cm _ _ _ (constantCoeff_X i), coeff_index_single_X]
    have : Nontrivial (Fin L.d) := Fin.nontrivial_iff_two_le.2 (by have := L.four; omega)
    obtain ⟨i, s, u⟩ := exists_pair_ne (Fin L.d)
    have a := q i i; have b := q s s; have c := q s i
    simp only [u, if_true, if_false, mul_one, mul_zero, zero_eq_mul] at a b c
    exact n (c.elim (fun c => by rw [b, c, zero_mul]) fun c => by rw [a, c, mul_zero])
  have := congrArg Subtype.val (j2 (fun y => ⟨_, (r0_holds.2 p o 0 Φ.oi).2.2.2.1 (l y).toAdd⟩) ⟨((continuous_algebraMap _ _).comp (continuous_subtype_val.comp l.continuous)).subtype_mk _,
    fun a b => Subtype.ext (by rw [constantCoeff_comp_universalCharacter]; simp)⟩ x)
  simpa [j0] using this
end ProPGrothendieck.MarkedExtensions₂.B
