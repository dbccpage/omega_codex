import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
theorem finrank_orthogonal_add_finrank {C E : Type} [Field C] [AddCommGroup E] [Module C E] (β : E →ₗ[C] E →ₗ[C] C) {W Z B P : Submodule C E} [Module.Finite C W] [Module.Finite C Z] (b : B ≤ W) (q : P ≤ Z)
    (h : ∀ v ∈ W, v ∈ B ↔ ∀ c ∈ Z, β v c = 0) (k : ∀ c ∈ Z, c ∈ P ↔ ∀ v ∈ W, β v c = 0) : finrank C P + finrank C W = finrank C Z + finrank C B := by
  have i := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range (β.domRestrict₁₂ W Z))
  have j := (β.domRestrict₁₂ W Z).finrank_range_add_finrank_ker
  rw [show dualCoannihilator _ = P.comap Z.subtype from Submodule.ext fun c => by simp [LinearMap.ext_iff, k _ c.2]; rfl, (comapSubtypeEquivOfLe q).finrank_eq] at i
  rw [show LinearMap.ker _ = B.comap W.subtype from Submodule.ext fun v => by simp [LinearMap.ext_iff, h _ v.2]; rfl, (comapSubtypeEquivOfLe b).finrank_eq] at j
  change finrank C (LinearMap.range (β.domRestrict₁₂ W Z)) + _ = _ at i
  omega
theorem finite_of_determined_by_values {A I U : Type} [CommRing A] [IsNoetherianRing A] [Finite I] (x : I → U) (S : Submodule A (U → A)) (h : ∀ s ∈ S, (∀ i, s (x i) = 0) → s = 0) : Module.Finite A S :=
  .of_injective (LinearMap.funLeft A A x ∘ₗ S.subtype) ((injective_iff_map_eq_zero _).2 fun s z => Subtype.ext (h _ s.2 (congrFun z)))
def matrixBilinForm {R I U : Type} [CommRing R] [Fintype I] (κ : I → I → R) (x : I → U) : (U → R) →ₗ[R] (U → R) →ₗ[R] R := .mk₂ R (fun v c => ∑ i, ∑ j, κ i j * v (x i) * c (x j))
  (fun _ _ _ => by simp [mul_add, add_mul, Finset.sum_add_distrib]) (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc, mul_left_comm]) (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib]) fun _ _ _ => by simp [Finset.mul_sum, mul_assoc, mul_left_comm]
theorem matrixForm_map_ringHom {R C I U : Type} [CommRing R] [CommRing C] [Fintype I] (e : R →+* C) (κ : I → I → R) (x : I → U) (v c) : matrixBilinForm (fun i j => e (κ i j)) x (e ∘ v) (e ∘ c) = e (matrixBilinForm κ x v c) := by simp [matrixBilinForm]
theorem exists_map_ker_eq_orthogonal_specialise {A I U : Type} (C : Type) [CommRing A] [Field C] [Fintype I] (κ : I → I → A) (x : I → U) (W : Submodule A (U → A)) : ∃ (J : Type) (T : (U → A) →ₗ[A] J → A) (T' : (A →+* C) → (U → C) →ₗ[C] J → C), ∀ e,
    (∀ s, T' e (e ∘ s) = e ∘ T s) ∧ (∀ c, c ∈ LinearMap.ker (T' e) ↔ ∀ v ∈ vs e W, matrixBilinForm (fun i j => e (κ i j)) x v c = 0) ∧ (∀ S, (vs e S).map (T' e) = vs e (S.map T)) ∧ ∀ s ∈ LinearMap.ker T, e ∘ s ∈ LinearMap.ker (T' e) := by
  refine ⟨W, .pi fun v => matrixBilinForm κ x v.1, fun e => .pi fun v => matrixBilinForm (fun i j => e (κ i j)) x (e ∘ v.1), fun e => (and_iff_left_of_imp fun h => ⟨fun c => ⟨fun m => ?_, fun m => funext fun v => m _ (comp_mem_valueSpan _ v.2)⟩, fun S => ?_, fun s m => ?_⟩).2 fun s => funext fun v => matrixForm_map_ringHom _ κ x v.1 s⟩
  · exact (span_le (p := LinearMap.ker ((matrixBilinForm (fun i j => e (κ i j)) x).flip c))).2 (by rintro _ ⟨v, l, rfl⟩; exact congrFun m ⟨v, l⟩)
  · rw [vs, vs, map_span, map_coe, Set.image_image, Set.image_image, Set.image_congr fun s _ => h s]
  · rw [LinearMap.mem_ker] at m ⊢
    rw [h, m]; ext; simp
structure layerDualityProperties (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] (d : ℕ) : Prop where
  dom : IsDomain (Br p V)
  bf : boundedStableUnderTwistedPullback p V
  dz : ∀ ψ : Pt p V, Continuous ψ → ψ ≠ 1 → finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = d + 1
  nt : ∀ n ≠ 0, ∃ y : V, HoldsOffThinSet fun ψ : Pt p V => ψ (y ^ n) ≠ 1
  h2 : ∀ ψ χ : Pt p V, Continuous ψ → Continuous χ → ψ * χ ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∃ b, IsCupProductPrimitive₂ ψ χ v c b
  st : ∀ M : Fa p V, sat M = M → pp (pp M) = M ∧ sat (pp M) = pp M ∧ HoldsOffThinSet (fun ψ => ∀ χ, χ * ψ = 1 → pp M ψ = pq ψ (M χ)) ∧ ∃ r ≤ d, HoldsOffThinSet (fun ψ => finrank ℂ_[p] (M ψ) = r + 1) ∧
    HoldsOffThinSet (fun ψ => finrank ℂ_[p] (pp M ψ) = d - r + 1) ∧ ∀ χ : Pt p V, Continuous χ → χ ≠ 1 → finrank ℂ_[p] (M χ) ≤ r + 1 ∧ (finrank ℂ_[p] (M χ) = r + 1 → pq (inverseCharacterHom χ) (M χ) ≤ pp M (inverseCharacterHom χ))
set_option maxHeartbeats 400000 in
theorem finrank_le_and_orthogonal_le_orthogonalFamily {p : ℕ} [Fact p.Prime] {U I : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Fintype I] [IsDomain (Br p U)] [IsNoetherianRing (Br p U)] {d : ℕ} {x : I → U} {κ : I → I → Br p U} {M : Fa p U}
    {S W : Submodule (Br p U) (U → Br p U)} [Module.Finite (Br p U) S] (bf : boundedStableUnderTwistedPullback p U) (dz : ∀ ψ : Pt p U, Continuous ψ → ψ ≠ 1 → finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = d + 1) (n1 : HoldsOffThinSet fun ψ : Pt p U => ψ ≠ 1)
    (z2 : ∀ Ψ : ContinuousCharacterPoint p U, (∀ s ∈ S, vl Ψ ∘ s ∈ ContinuousTwistedCocycles (inverseCharacterHom Ψ.1)) ∧ (inverseCharacterHom Ψ.1 ≠ 1 → ContinuousTwistedCocycles (inverseCharacterHom Ψ.1) = vs (vl Ψ) S)) (k : ∀ Ψ : ContinuousCharacterPoint p U, pq (inverseCharacterHom Ψ.1) (ContinuousTwistedCocycles Ψ.1) = TwistedCoboundaries (inverseCharacterHom Ψ.1))
    (pr : ∀ Ψ : ContinuousCharacterPoint p U, ∀ v ∈ ContinuousTwistedCocycles Ψ.1, ∀ c ∈ ContinuousTwistedCocycles (inverseCharacterHom Ψ.1), (∃ b, IsCupProductPrimitive₂ Ψ.1 (inverseCharacterHom Ψ.1) v c b) ↔ matrixBilinForm (fun i j => vl Ψ (κ i j)) x v c = 0) (s : sat M = M) (wv : ∀ Ψ : ContinuousCharacterPoint p U, M Ψ.1 = vs (vl Ψ) W)
    (wf : HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = finrank (Br p U) W) (t : HoldsOffThinSet fun ψ => ∀ χ, χ * ψ = 1 → pp M ψ = pq ψ (M χ)) : ∃ r ≤ d, HoldsOffThinSet (fun ψ => finrank ℂ_[p] (M ψ) = r + 1) ∧
    HoldsOffThinSet (fun ψ => finrank ℂ_[p] (pp M ψ) = d - r + 1) ∧ ∀ χ : Pt p U, Continuous χ → χ ≠ 1 → finrank ℂ_[p] (M χ) ≤ r + 1 ∧ (finrank ℂ_[p] (M χ) = r + 1 → pq (inverseCharacterHom χ) (M χ) ≤ pp M (inverseCharacterHom χ)) := by
  have iv : ∀ ψ : Pt p U, ψ * inverseCharacterHom ψ = 1 := fun ψ => mul_comm ψ _ ▸ inverseChar_mul_self ψ
  have qq : ∀ Ψ : ContinuousCharacterPoint p U, ∀ c ∈ ContinuousTwistedCocycles (inverseCharacterHom Ψ.1), c ∈ pq (inverseCharacterHom Ψ.1) (M Ψ.1) ↔ ∀ v ∈ M Ψ.1, matrixBilinForm (fun i j => vl Ψ (κ i j)) x v c = 0 := fun Ψ c m => by
    rw [mem_pq_iff (iv _), and_iff_right m]
    exact forall₂_congr fun v l => pr Ψ v ((coboundaries_le_and_le_cocycles_of_sat_eq s Ψ.2).2 l) c m
  have dq : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ≠ 1 → inverseCharacterHom Ψ.1 ≠ 1 ∧ finrank ℂ_[p] (pq (inverseCharacterHom Ψ.1) (M Ψ.1)) + finrank ℂ_[p] (M Ψ.1) = d + 2 := fun Ψ n => by
    have n' : inverseCharacterHom Ψ.1 ≠ 1 := fun z => n (by simpa [z] using iv Ψ.1)
    have c := continuous_of_mul_eq_one (inverseChar_mul_self _) Ψ.2
    have := finite_of_finrank_eq_succ (dz _ Ψ.2 n)
    have := finite_of_finrank_eq_succ (dz _ c n')
    have : Module.Finite ℂ_[p] (M Ψ.1) := .of_injective _ (inclusion_injective (coboundaries_le_and_le_cocycles_of_sat_eq s Ψ.2).2)
    have e := k ⟨_, c⟩
    rw [← eq_inverseChar_of_mul_eq_one (iv Ψ.1)] at e
    rw [finrank_orthogonal_add_finrank _ (coboundaries_le_and_le_cocycles_of_sat_eq s Ψ.2).1 (fun c m => ((mem_pq_iff (iv _)).1 m).1) (fun v m => ?_) (qq Ψ), dz _ c n', TwistedCoboundaries, finrank_span_singleton (v := fun u => Ψ.1 u - 1) fun z => n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun z y))]
    · exact ⟨n', rfl⟩
    have m := (coboundaries_le_and_le_cocycles_of_sat_eq s Ψ.2).2 m
    rw [← e, mem_pq_iff (inverseChar_mul_self _), and_iff_right m]
    exact forall₂_congr fun c l => .trans ⟨fun ⟨_, q⟩ => ⟨_, pr_swap₂ l m q⟩, fun ⟨_, q⟩ => ⟨_, pr_swap₂ m l q⟩⟩ (pr Ψ v m c l)
  obtain ⟨J, T, T', tt⟩ := exists_map_ker_eq_orthogonal_specialise ℂ_[p] κ x W
  have kq : ∀ Ψ : ContinuousCharacterPoint p U, ContinuousTwistedCocycles (inverseCharacterHom Ψ.1) ⊓ LinearMap.ker (T' (vl Ψ)) = pq (inverseCharacterHom Ψ.1) (M Ψ.1) := fun Ψ => Submodule.ext fun c => by
    rw [mem_inf, (tt _).2.1, ← wv]
    exact ⟨fun m => (qq Ψ c m.1).2 m.2, fun m => have l := ((mem_pq_iff (iv _)).1 m).1; ⟨l, (qq Ψ c l).1 m⟩⟩
  have dv : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ≠ 1 → finrank ℂ_[p] (vs (vl Ψ) (S.map T)) + 1 = finrank ℂ_[p] (M Ψ.1) := fun Ψ n => by
    obtain ⟨n', e⟩ := dq Ψ n
    have j := dz _ (continuous_of_mul_eq_one (inverseChar_mul_self _) Ψ.2) n'
    have := finite_of_finrank_eq_succ j
    have i := finrank_map_add_finrank_inf_ker₂ (ContinuousTwistedCocycles (inverseCharacterHom Ψ.1)) (T' (vl Ψ))
    rw [kq, j, (z2 Ψ).2 n', (tt _).2.2.1] at i
    omega
  obtain ⟨δ, δ0, hδ⟩ := finrank_valueSpan_eq_off_hypersurface (C := ℂ_[p]) (f := 0) (by rw [Ideal.span_singleton_zero]; exact Ideal.isPrime_bot) (S.map T) (.inl rfl)
  obtain ⟨ω, -, c, ⟨e1, e2⟩, e3⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain (Th_and_of_isDomain wf n1) (Th_iff_exists_ne_zero_function.2 ⟨δ, mt zero_dvd_iff.2 δ0, fun Ψ n c => n⟩ : HoldsOffThinSet fun ψ => ∀ c, vl ⟨ψ, c⟩ δ ≠ 0))
  have e4 := dv ⟨ω, c⟩ e2
  rw [hδ _ (e3 c), e1] at e4
  rw [← e4] at wf e1
  have := finite_of_finrank_eq_succ (dz ω c e2)
  have e5 := finrank_mono (coboundaries_le_and_le_cocycles_of_sat_eq s c).2
  rw [dz ω c e2, e1] at e5
  refine ⟨_, by omega, wf, holdsOffThinSubset_mono (Th_and_of_isDomain t (th_inverseChar bf (Th_and_of_isDomain wf n1))) fun ψ _ c a => ?_, fun χ c n => ?_⟩
  · have := (dq ⟨_, continuous_of_mul_eq_one (inverseChar_mul_self ψ) c⟩ a.2.2).2
    rw [← eq_inverseChar_of_mul_eq_one (iv ψ), ← a.1 _ (inverseChar_mul_self ψ), a.2.1] at this
    omega
  obtain ⟨i, j⟩ := vs_inf_ker_le_of_rank_eq (vl ⟨χ, c⟩) T (T' _) S fun s _ => (tt _).1 s
  have : _ = finrank ℂ_[p] (M χ) := dv ⟨χ, c⟩ n
  refine ⟨by omega, fun e => ?_⟩
  rw [← (z2 ⟨χ, c⟩).2 (dq ⟨χ, c⟩ n).1, kq] at j
  refine (j (by omega)).trans (span_le.2 ?_)
  rintro _ ⟨s, m, rfl⟩
  choose φ f f' using fun y => exists_boundedFunction_eq_value (s y)
  have : ∀ ψ : Pt p U, Continuous ψ → (fun y => φ y (inverseCharacterHom ψ)) ∈ pq ψ (M (inverseCharacterHom ψ)) := fun ψ c => by
    have := (kq ⟨_, continuous_of_mul_eq_one (inverseChar_mul_self ψ) c⟩).le ⟨(z2 _).1 s m.1, (tt _).2.2.2 s m.2⟩
    rw [← eq_inverseChar_of_mul_eq_one (iv ψ)] at this
    convert this using 1
    exact funext fun y => f' y ⟨_, continuous_of_mul_eq_one (inverseChar_mul_self ψ) c⟩
  refine mem_sup_right (subset_span ⟨fun ψ y => φ y (inverseCharacterHom ψ), fun y => bf Inv.inv inverseCharacterHom 1 one_mem_finiteOrderCharacters_point continuous_inv (fun _ _ => (mul_one _).symm) _ (f y), fun ψ c => ((mem_pq_iff (inverseChar_mul_self ψ)).1 (this ψ c)).1,
    Th_of_forall_continuous fun ψ c => (mem_iInf _).2 fun ω => (mem_iInf _).2 fun e => eq_inverseChar_of_mul_eq_one e ▸ this ψ c, funext fun y => ?_⟩)
  beta_reduce
  rw [← eq_inverseChar_of_mul_eq_one (iv χ)]
  exact (f' y ⟨χ, c⟩).symm
theorem exists_layerProperties_of_isOpen (kp : PrimitivesFromValuesAndPairing) (ks : SaturatedFamilies₂) : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ d, layerDualityProperties p U d := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨h, x, χ₀, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨fv, fw, -⟩ := kf_holds p Q g a b G h1 h2 h3 h4 h5 U U o o
  obtain ⟨N, ⟨D, -⟩, -, -, -, bf⟩ := boundedRingNoetherianFactorial_holds p U fv
  have := fv.1
  replace bf : boundedStableUnderTwistedPullback p U := bf U
  have kz := sectionsFoxVectorsFibres_holds p Q g a b G h1 h2 h3 h4 h5 U h x χ₀ U u fv
  replace kp := kp p Q g a b G h1 h2 h3 h4 h5 U h x χ₀
  replace ks := fun M => ks p Q g a b G h1 h2 h3 h4 h5 U (uc p U) M o fun _ _ => rfl
  have z1 := fun Ψ : ContinuousCharacterPoint p U => (kz (uc p U) ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩).2.2 Ψ Ψ.1 rfl
  have z2 := fun Ψ : ContinuousCharacterPoint p U => (kz (inverseCharacterHom (uc p U)) ⟨Inv.inv, 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩).2.2 Ψ (inverseCharacterHom Ψ.1) rfl
  have := finite_of_determined_by_values x (CocycleSectionsAlongFamily (inverseCharacterHom (uc p U))) fun s m z => funext fun y => boundedFunctionRing_ext fun Ψ => by
    obtain ⟨α, -, k⟩ := (kz (inverseCharacterHom (uc p U)) ⟨Inv.inv, 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩).2.1 y
    simpa [z] using k Ψ _ (vl_comp_mem_cocycles Ψ m)
  clear kz
  have g2 := u.2.1.1
  have dz : ∀ ψ : Pt p U, Continuous ψ → ψ ≠ 1 → finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * h - 2 + 1 := fun ψ c n => ((z1 ⟨ψ, c⟩).2.1 n).2.trans (by omega)
  have nt : ∀ n ≠ 0, ∃ y : U, HoldsOffThinSet fun ψ : Pt p U => ψ (y ^ n) ≠ 1 := fun n m => by
    obtain ⟨e, c, k, -⟩ := exists_continuous_eval_hasSum (p := p) (fun _ : Fin h ⊕ Fin h => (p : ℂ_[p])) fun _ => by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
    refine ⟨x (.inl ⟨0, by omega⟩), _, sub_mem (character_apply_mem_boundedFunctions _) (character_apply_mem_boundedFunctions 1), ⟨e.toMonoidHom.comp χ₀, trivial, c.comp u.2.2.1, ?_⟩, fun ψ _ _ n z => n (sub_eq_zero.2 (z.trans ψ.map_one.symm))⟩
    have := (Fact.out : p.Prime).pos
    have : (((1 + p) ^ n : ℕ) : ℂ_[p]) ≠ 1 := by rw [Nat.cast_ne_one]; exact (Nat.one_lt_pow m (by omega)).ne'
    simpa [u.2.2.2, k, sub_ne_zero] using this
  have n1 : HoldsOffThinSet fun ψ : Pt p U => ψ ≠ 1 := (nt 1 one_ne_zero).elim fun _ t => holdsOffThinSubset_mono t fun ψ _ _ n z => n (z ▸ rfl)
  have iv : ∀ ψ : Pt p U, ψ * inverseCharacterHom ψ = 1 := fun ψ => mul_comm ψ _ ▸ inverseChar_mul_self ψ
  refine ⟨_, D, bf, dz, nt, fun ψ χ c c' n v m w l => ?_, fun M s => ?_⟩
  · obtain ⟨κ, -, k⟩ := kp (U × U) u fw ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _)) ⟨(·, 1), 1, by fun_prop, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩ ⟨(1, ·), 1, by fun_prop, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩
    replace k := (k ⟨ψ.coprod χ, (c.comp continuous_fst).mul (c'.comp continuous_snd)⟩ ψ χ (MonoidHom.coprod_comp_inl ψ χ).symm (MonoidHom.coprod_comp_inr ψ χ).symm).1 v m w l
    obtain ⟨i, n⟩ : ∃ i, (ψ * χ) (x i) ≠ 1 := not_forall.1 fun z => n (MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv h2 u) ((ψ * χ).eqLocus 1) (isClosed_eq (c.mul c') continuous_const) z))
    have : kaPhi ((ψ * χ) ∘ x - 1) (Pi.single i.swap 1) ≠ 0 := by cases i <;> simpa [koszulMap_eq_mu, SurfaceGroupOuterActions.mu, Pi.single_apply, sub_ne_zero, sub_eq_zero, eq_comm (a := (1 : ℂ_[p]))] using n
    exact ((k (_ • Pi.single i.swap 1)).2 ((map_smul (kaPhi _) _ _).trans (div_mul_cancel₀ _ this))).imp fun _ => And.left
  obtain ⟨κ, -, k⟩ := kp U u fv (uc p U) (inverseCharacterHom (uc p U)) ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩ ⟨Inv.inv, 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩
  replace k := fun Ψ : ContinuousCharacterPoint p U => k Ψ Ψ.1 (inverseCharacterHom Ψ.1) rfl rfl
  have pr : ∀ Ψ : ContinuousCharacterPoint p U, ∀ v ∈ ContinuousTwistedCocycles Ψ.1, ∀ c ∈ ContinuousTwistedCocycles (inverseCharacterHom Ψ.1), (∃ b, IsCupProductPrimitive₂ Ψ.1 (inverseCharacterHom Ψ.1) v c b) ↔ matrixBilinForm (fun i j => vl Ψ (κ i j)) x v c = 0 := fun Ψ v m c n => by
    have := (k Ψ).1 v m c n
    simp only [show ∀ w, SurfaceGroupOuterActions.mu ((Ψ.1 * inverseCharacterHom Ψ.1) ∘ x - 1) w = 0 from fun w => by simp [SurfaceGroupOuterActions.mu, show ∀ y, Ψ.1 y * inverseCharacterHom Ψ.1 y = 1 from DFunLike.congr_fun (iv Ψ.1)]] at this
    exact ⟨fun ⟨b, q⟩ => ((this _).1 ⟨b, q, rfl⟩).symm, fun q => ((this 0).2 q.symm).imp fun _ => And.left⟩
  obtain ⟨-, ⟨W, -, -, -, wv, wf⟩, -, t⟩ := ks M fun ψ c => (coboundaries_le_and_le_cocycles_of_sat_eq s c).1
  obtain ⟨-, t, t'⟩ := t M s s
  rw [s] at wv wf
  replace t := holdsOffThinSubset_mono t fun _ _ _ a => a.2.2
  exact ⟨t', (ks _ fun ψ c => le_iInf₂ fun χ e => bc_le_pq e c (coboundaries_le_and_le_cocycles_of_sat_eq s (continuous_of_mul_eq_one e c)).2).1, t, finrank_le_and_orthogonal_le_orthogonalFamily bf dz n1 (fun Ψ => ⟨(z2 Ψ).1, fun n => ((z2 Ψ).2.1 n).1⟩) (fun Ψ => ((k Ψ).2 (iv _)).1) pr s wv (wf _ fun _ => Iff.rfl).1 t⟩
end ProPGrothendieck.VirtuallySolubleAction
