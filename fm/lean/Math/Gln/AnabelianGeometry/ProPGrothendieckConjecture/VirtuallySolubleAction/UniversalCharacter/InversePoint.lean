import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical MvPowerSeries.WithPiTopology
theorem mem_of_bilinear_double_annihilator {K A B : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B] (β : A →ₗ[K] B →ₗ[K] K) (W : Submodule K B) (h : ∀ r, (∀ s, β s r = 0) → r ∈ W) {t}
    (l : ∀ s, (∀ r ∈ W, β s r = 0) → β s t = 0) : t ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W t).1 fun f m => by
  obtain ⟨s, rfl⟩ := (Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range β)).le (dualAnnihilator_anti (fun r o => h r fun s => (mem_dualCoannihilator _).1 o _ (LinearMap.mem_range_self β s)) m)
  exact l s ((mem_dualAnnihilator _).1 m)
theorem valueSpan_inf_of_finrank_eq {A C J : Type} [CommRing A] [IsDomain A] [Field C] (e : A →+* C) (W W' : Submodule A (J → A)) [Module.Finite A W] [Module.Finite A W'] (a : finrank C (vs e W) = finrank A W) (b : finrank C (vs e W') = finrank A W')
    (c : finrank C (vs e (W ⊔ W')) = finrank A ↥(W ⊔ W')) (d : finrank C (vs e (W ⊓ W')) = finrank A ↥(W ⊓ W')) : vs e W ⊓ vs e W' = vs e (W ⊓ W') := by
  refine (eq_of_le_of_finrank_eq (le_inf (vs_mono₂ _ inf_le_left) (vs_mono₂ _ inf_le_right)) ?_).symm
  have r1 := finrank_sup_add_finrank_inf_eq (vs e W) (vs e W')
  have r2 := finrank_map_add_finrank_inf_ker₂ (W ⊔ W') W'.mkQ
  have r3 := finrank_map_add_finrank_inf_ker₂ W W'.mkQ
  rw [ker_mkQ] at r2 r3
  rw [Submodule.map_sup, mkQ_map_self, sup_bot_eq, inf_eq_right.2 le_sup_right] at r2
  rw [← valueSpan_sup] at r1
  omega
section
variable {p : ℕ} [Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] {ψ χ : Pt p U}
def invCharacter (ψ : Pt p U) : Pt p U := ⟨⟨fun y => ψ y⁻¹, by simp⟩, fun y z => by simp [mul_comm]⟩
theorem continuous_invCharacter [IsTopologicalGroup U] (c : Continuous ψ) : Continuous (invCharacter ψ) := c.comp continuous_inv
omit [TopologicalSpace U]
theorem invCharacter_apply (ψ : Pt p U) (y) : invCharacter ψ y = ψ y⁻¹ := rfl
theorem invCharacter_mul_self (ψ : Pt p U) : invCharacter ψ * ψ = 1 := MonoidHom.ext fun y => (ψ.map_mul _ _).symm.trans (by simp)
theorem eq_invCharacter_of_mul_eq_one (k : χ * ψ = 1) : χ = invCharacter ψ := by rw [← mul_one χ, ← invCharacter_mul_self ψ, mul_comm (invCharacter ψ), ← mul_assoc, k, one_mul]
theorem invCharacter_invCharacter (ψ : Pt p U) : invCharacter (invCharacter ψ) = ψ := MonoidHom.ext fun y => congrArg ψ (inv_inv y)
theorem iInf_mul_eq_one_eq_invCharacter (F : Pt p U → Submodule ℂ_[p] (U → ℂ_[p])) (ψ : Pt p U) : ⨅ χ, ⨅ _ : χ * ψ = 1, F χ = F (invCharacter ψ) := le_antisymm (iInf₂_le (invCharacter ψ) (invCharacter_mul_self ψ)) (le_iInf₂ fun χ k => by rw [eq_invCharacter_of_mul_eq_one k])
variable [TopologicalSpace U] {β : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (pr : ∀ s ∈ ContinuousTwistedCocycles (invCharacter ψ), ∀ c ∈ ContinuousTwistedCocycles ψ, (∃ b, IsCupProductPrimitive₂ (invCharacter ψ) ψ s c b) ↔ β s c = 0) {W : Submodule ℂ_[p] (U → ℂ_[p])}
include pr
theorem mem_pq_iff_bilinear_eq_zero (w : W ≤ ContinuousTwistedCocycles (invCharacter ψ)) (c) : c ∈ pq ψ W ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∀ s ∈ W, β s c = 0 := mem_pq_iff₂.trans (and_congr_right fun k => forall₂_congr fun s m =>
  ⟨fun l => (pr s (w m) c k).1 (l _ (invCharacter_mul_self ψ)), fun l χ o => by rw [eq_invCharacter_of_mul_eq_one o]; exact (pr s (w m) c k).2 l⟩)
theorem pq_pq_eq_self [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (n : pq ψ (ContinuousTwistedCocycles (invCharacter ψ)) = TwistedCoboundaries ψ) (b : TwistedCoboundaries ψ ≤ W) (mz : W ≤ ContinuousTwistedCocycles ψ) : pq ψ (pq (invCharacter ψ) W) = W := by
  have w : ∀ s, s ∈ pq (invCharacter ψ) W ↔ s ∈ ContinuousTwistedCocycles (invCharacter ψ) ∧ ∀ t ∈ W, β s t = 0 := fun s => mem_pq_iff₂.trans (and_congr_right fun k => forall₂_congr fun t m => ⟨fun l =>
    (pr s k t (mz m)).1 ((l ψ ((mul_comm _ _).trans (invCharacter_mul_self ψ))).elim fun _ r => ⟨_, pr_swap₃ (mz m) k r⟩), fun l χ r => by
      rw [eq_invCharacter_of_mul_eq_one r, invCharacter_invCharacter]; exact ((pr s k t (mz m)).2 l).elim fun _ r => ⟨_, pr_swap₃ k (mz m) r⟩⟩)
  refine Submodule.ext fun t => (mem_pq_iff_bilinear_eq_zero pr (fun s m => ((w s).1 m).1) t).trans ⟨fun ⟨k, l⟩ => ?_, fun m => ⟨mz m, fun s k => ((w s).1 k).2 t m⟩⟩
  exact mem_of_bilinear_double_annihilator (β.domRestrict₁₂ (ContinuousTwistedCocycles (invCharacter ψ)) (ContinuousTwistedCocycles ψ)) (W.comap (ContinuousTwistedCocycles ψ).subtype) (fun r o => b (n.le ((mem_pq_iff_bilinear_eq_zero pr le_rfl _).2 ⟨r.2, fun s k => o ⟨s, k⟩⟩))) (t := ⟨t, k⟩) fun s m => l _ ((w _).2 ⟨s.2, fun r o => m ⟨r, mz o⟩ o⟩)
end
attribute [local irreducible] invCharacter vl uc bq CocycleSectionsAlongFamily sc ContinuousTwistedCocycles TwistedCoboundaries pq HoldsOffThinSubset BoundedCharacterFunctions
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3200000 in
theorem saturatedFamilies_of_boundedRingNoetherianFactorial (kr : BoundedRingNoetherianFactorial) (kp : PrimitivesFromValuesAndPairing) : SaturatedFamilies₂ := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 hQ h3 h4 h5 U θ M o hθ bM
  obtain rfl : θ = uc p U := MonoidHom.ext fun y => boundedFunctionRing_ext fun Ψ => (hθ Ψ y).trans (vl_uc_apply Ψ y).symm
  obtain ⟨h, x, ω, u⟩ := universalStatement_holds p Q g a b G p2 hQ h3 h4 h5 U o
  have fv := fv_holds₂ (ub_of_uv hQ u)
  have := fv.1
  obtain ⟨_, ⟨_, _⟩, -, -, pd, mp⟩ := kr p U fv
  have c1 : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  obtain ⟨z1, z2, z3⟩ := sectionsFoxVectorsFibres_holds p Q g a b G p2 hQ h3 h4 h5 U h x ω U u fv (uc p U) ⟨id, 1, continuous_id, c1, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩
  simp only [vl_comp_uc] at z2 z3
  have inj : ∀ s ∈ CocycleSectionsAlongFamily (uc p U), s ∘ x = 0 → s = 0 := fun s m e => funext fun y => boundedFunctionRing_ext fun Ψ => ((z2 y).choose_spec.2 Ψ _ (mem_zs_uc_iff.1 m Ψ)).trans (by simp [show ∀ i, s (x i) = 0 from congrFun e])
  have : Module.Finite (Br p U) (CocycleSectionsAlongFamily (uc p U)) := finite_of_comp_eq_zero_imp x inj
  have zs : ∀ (f : Br p U) t, f ≠ 0 → f • t ∈ CocycleSectionsAlongFamily (uc p U) → t ∈ CocycleSectionsAlongFamily (uc p U) := fun f t n m => by
    obtain ⟨s, k, e⟩ := (z1 (t ∘ x)).1 ((mul_eq_zero.1 (show f * _ = 0 by rw [← koszulMap_eq_mu, ← smul_eq_mul, ← map_smul, koszulMap_eq_mu]; exact (z1 _).2 ⟨_, m, rfl⟩)).resolve_left n)
    rwa [← smul_right_injective _ n (sub_eq_zero.1 (inj _ (sub_mem (smul_mem _ f k) m) (funext fun i => by simp [show s (x i) = t (x i) from congrFun e i])))]
  have P0 : (Ideal.span {(0 : Br p U)}).IsPrime := by simpa using Ideal.isPrime_bot
  have rk : ∀ (W : Submodule (Br p U) (U → Br p U)) [Module.Finite (Br p U) W], HoldsOffThinSet fun ψ : Pt p U => ∀ c, finrank ℂ_[p] (vs (vl ⟨ψ, c⟩) W) = finrank (Br p U) W := fun W _ =>
    let ⟨d, n, k⟩ := finrank_valueSpan_eq_off_hypersurface (C := ℂ_[p]) P0 W (.inl rfl); Th_iff_exists_ne_zero_function.2 ⟨d, by simpa using n, fun Ψ o _ => k _ o⟩
  refine ⟨sat_sat₂ bM, ⟨sc M, sc_le_zs, fun _ _ => mem_sc_of_smul_mem, uc_sub_one_mem_sc bM, sat_eq_vs_sc bM, fun F hF => ⟨holdsOffThinSubset_mono (rk (sc M)) fun ψ _ c k => (hF ψ).2 (by rw [← k c, ← sat_eq_vs_sc bM]), fun S hS => ?_⟩⟩,
    fun W w k => holdsOffThinSet_saturation_eq bM w (Th_of_forall_continuous fun ψ _ c => k ⟨ψ, c⟩), fun M' e e' => ?_⟩
  · obtain ⟨f, pf, rfl⟩ := (pd S).1 hS
    have P := (Ideal.span_singleton_prime pf.ne_zero).2 pf
    obtain ⟨d, n, k⟩ := finrank_valueSpan_eq_off_hypersurface (C := ℂ_[p]) P (sc M) (.inr fun t m => mem_sc_of_smul_mem (zs f t pf.ne_zero (mem_sc_iff.1 m).1) pf.ne_zero m)
    obtain ⟨Ψ, l⟩ := (kr p U fv).2.2.1 _ P
    exact Ti_iff_exists_nonvanishing_function.2 ⟨d, ⟨Ψ, ⟨Ψ, l.ge (Ideal.mem_span_singleton_self f), rfl⟩, fun o => n (Ideal.mem_span_singleton.1 (l.le o))⟩, fun Ψ _ o => (hF _).2 (by rw [← k _ o, ← sat_eq_vs_sc bM])⟩
  have v : ∀ {M : Fa p U}, sat M = M → ∀ Ψ : ContinuousCharacterPoint p U, M Ψ.1 = vs (vl Ψ) (sc M) := fun e Ψ => (congrFun e _).symm.trans (sat_eq_vs_sc (fun _ _ => e ▸ le_sup_left) Ψ)
  have bM' : ∀ ψ, TwistedCoboundaries ψ ≤ M' ψ := fun _ => e' ▸ le_sup_left
  let iP (Ψ : ContinuousCharacterPoint p U) : ContinuousCharacterPoint p U := ⟨invCharacter Ψ.1, continuous_invCharacter Ψ.2⟩
  choose ι hι using fun f : Br p U => show ∃ f' : Br p U, ∀ Ψ, vl Ψ f' = vl (iP Ψ) f from let ⟨φ, m, k⟩ := exists_boundedFunction_eq_value f; ⟨bq (mp U (·⁻¹) invCharacter 1 c1 continuous_inv (fun _ _ => (invCharacter_apply _ _).trans (mul_one _).symm) φ m), fun Ψ => (vl_bq_apply _ _).trans (k (iP Ψ))⟩
  have ti : ∀ {R : Pt p U → Prop}, HoldsOffThinSet R → HoldsOffThinSet fun ψ => R (invCharacter ψ) := fun k => let ⟨f, n, l⟩ := Th_iff_exists_ne_zero_function.1 k; Th_iff_exists_ne_zero_function.2 ⟨ι f, let ⟨Ψ, o⟩ := Br_ne_zero_iff_exists_value_ne_zero.1 n; Br_ne_zero_iff_exists_value_ne_zero.2 ⟨iP Ψ, by
    rwa [hι, show iP (iP Ψ) = Ψ from Subtype.ext (invCharacter_invCharacter _)]⟩, fun Ψ o => l (iP Ψ) (by rwa [← hι])⟩
  let θ : U →* Br p U := ⟨⟨fun y => uc p U y⁻¹, by simp⟩, fun y z => by simp [mul_comm]⟩
  obtain ⟨κ, -, kq⟩ := kp p Q g a b G p2 hQ h3 h4 h5 U h x ω U u fv θ (uc p U) ⟨(·⁻¹), 1, continuous_inv, c1, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩ ⟨id, 1, continuous_id, c1, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩
  replace kq := fun Ψ : ContinuousCharacterPoint p U => kq Ψ (invCharacter Ψ.1) Ψ.1 (MonoidHom.ext fun y => (invCharacter_apply _ _).trans (vl_uc_apply Ψ y⁻¹).symm) (vl_comp_uc Ψ).symm
  obtain ⟨β, hβ⟩ : ∃ β : ∀ {A : Type} [CommRing A], (Br p U →+* A) → (U → A) →ₗ[A] (U → A) →ₗ[A] A, ∀ {A : Type} [CommRing A] (e : Br p U →+* A) s t, β e s t = ∑ i, ∑ j, e (κ i j) * s (x i) * t (x j) :=
    ⟨fun {A} _ e => ∑ i, ∑ j, e (κ i j) • (LinearMap.mul A A).compl₁₂ (LinearMap.proj (x i) : (U → A) →ₗ[A] A) (LinearMap.proj (x j) : (U → A) →ₗ[A] A), fun e s t => by simp [mul_assoc, -Fintype.sum_sum_type]⟩
  have pr : ∀ Ψ : ContinuousCharacterPoint p U, ∀ s ∈ ContinuousTwistedCocycles (invCharacter Ψ.1), ∀ c ∈ ContinuousTwistedCocycles Ψ.1, (∃ b, IsCupProductPrimitive₂ (invCharacter Ψ.1) Ψ.1 s c b) ↔ β (vl Ψ) s c = 0 := fun Ψ s m c k => by
    have := fun w => (kq Ψ).1 s m c k w
    simp only [← hβ, invCharacter_mul_self, show ⇑(1 : Pt p U) ∘ x - 1 = 0 from sub_self _, mu, Pi.zero_apply, zero_mul, sub_self, Finset.sum_const_zero] at this
    exact ⟨fun ⟨b, l⟩ => ((this _).1 ⟨b, l, rfl⟩).symm, fun l => ((this 0).2 l.symm).imp fun _ => And.left⟩
  have zl : ∀ {M : Fa p U}, sat M = M → ∀ Ψ : ContinuousCharacterPoint p U, M Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1 := fun e Ψ => (v e Ψ).trans_le (span_le.2 (by rintro _ ⟨s, m, rfl⟩; exact mem_zs_uc_iff.1 (mem_sc_iff.1 m).1 Ψ))
  have fq := fun (M : Fa p U) ψ => iInf_mul_eq_one_eq_invCharacter (fun χ => pq ψ (M χ)) ψ
  have bq' : ∀ {M : Fa p U}, sat M = M → ∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ ≤ ⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (M χ) := fun e ψ c => by
    rw [fq]
    exact fun d k => mem_pq_iff₂.2 ((mem_pq_iff₂.1 (((kq ⟨ψ, c⟩).2 (invCharacter_mul_self ψ)).1.ge k)).imp_right fun l s m => l s (zl e (iP ⟨ψ, c⟩) m))
  have n1 : HoldsOffThinSet fun ψ : Pt p U => ∀ c, ContinuousTwistedCocycles ψ = vs (vl ⟨ψ, c⟩) (CocycleSectionsAlongFamily (uc p U)) := by
    obtain ⟨E, c, l, -⟩ := exists_continuous_eval_hasSum (p := p) (I := Fin h ⊕ Fin h) (fun _ => p) fun _ => by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
    let i : Fin h ⊕ Fin h := .inl ⟨0, by have := u.2.1.1; omega⟩
    refine Th_iff_exists_ne_zero_function.2 ⟨uc p U (x i) - 1, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨E.toMonoidHom.comp ω, c.comp u.2.2.1⟩, by simpa [vl_uc_apply, u.2.2.2, l] using (Fact.out : p.Prime).ne_zero⟩, fun Ψ o _ => ?_⟩
    exact ((z3 Ψ _ rfl).2.1 fun k => o (by simp [vl_uc_apply, k])).1
  have PP : ∀ {M : Fa p U}, sat M = M → HoldsOffThinSet fun ψ => pp M ψ = pq ψ (M (invCharacter ψ)) := fun {M} e => by
    obtain ⟨d, n, k⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (CocycleSectionsAlongFamily (uc p U)) (LinearMap.pi fun s : sc M => β (.id _) (ι ∘ s.1))
    refine holdsOffThinSubset_mono (holdsOffThinSet_saturation_eq (M := fun ψ => ⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (M χ)) (bq' e) (W := CocycleSectionsAlongFamily (uc p U) ⊓ LinearMap.ker (LinearMap.pi fun s : sc M => β (.id _) (ι ∘ s.1))) inf_le_left (holdsOffThinSubset_mono (Th_and_of_isDomain n1 (th_vl_ne_zero n)) fun ψ _ _ o c => ?_)) fun ψ _ _ o => o.trans (fq M ψ)
    rw [k _ (o.2 c) (LinearMap.pi fun s : sc M => β (vl ⟨ψ, c⟩) (vl (iP ⟨ψ, c⟩) ∘ s.1)) fun t _ => funext fun s => by simp [hβ, hι, -Fintype.sum_sum_type], ← o.1 c]
    refine (sup_eq_right.2 (bq' e ψ c)).symm.trans (congrArg _ (Submodule.ext fun t => ?_))
    rw [fq, mem_pq_iff_bilinear_eq_zero (pr ⟨ψ, c⟩) (zl e (iP ⟨ψ, c⟩)), show M (invCharacter ψ) = _ from v e (iP ⟨ψ, c⟩)]
    exact and_congr_right fun _ => ⟨fun l => funext fun s => l _ (comp_mem_valueSpan _ s.2), fun l => (span_le (p := LinearMap.ker ((β _).flip t))).2 (by rintro _ ⟨s, m, rfl⟩; exact congrFun l ⟨s, m⟩)⟩
  refine ⟨fun ψ gp k χ => ?_, ?_, ?_⟩
  · by_cases c : Continuous χ
    · rw [v e ⟨χ, c⟩, v e' ⟨χ, c⟩]
      refine vs_mono₂ _ fun s m => ?_
      obtain ⟨r, n, l⟩ := exists_smul_mem_of_le_of_finrank_le (S := sc M') (T := sc M ⊔ sc M') le_sup_right (by
        rw [← gp.2.2 _ (rk _) gp.2.1, ← gp.2.2 _ (rk _) gp.2.1, valueSpan_sup, ← v e, ← v e', sup_eq_right.2 k]) (mem_sup_left m)
      exact mem_sc_of_smul_mem (mem_sc_iff.1 m).1 n l
    · exact le_top.trans_eq ((sat_eq_top_of_not_continuous c).symm.trans (congrFun e' χ))
  · have : Module.Finite (Br p U) ↥(sc M ⊓ sc M') := finite_of_le_of_isNoetherianRing inf_le_left
    refine Th_and_of_isDomain (holdsOffThinSet_saturation_eq (M := M ⊓ M') (fun ψ c => le_inf (bM ψ c) (bM' ψ)) (W := sc M ⊓ sc M') (inf_le_left.trans sc_le_zs) (holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain (rk (sc M)) (rk (sc M'))) (Th_and_of_isDomain (rk (sc M ⊔ sc M')) (rk (sc M ⊓ sc M')))) fun ψ _ _ o c => ?_))
      (Th_and_of_isDomain (holdsOffThinSet_saturation_eq (M := M ⊔ M') (fun ψ c => le_sup_of_le_left (bM ψ c)) (W := sc M ⊔ sc M') (sup_le sc_le_zs sc_le_zs) (Th_of_forall_continuous fun ψ _ c => ?_)) (holdsOffThinSubset_mono (PP e) fun ψ _ _ o χ k => by rw [eq_invCharacter_of_mul_eq_one k]; exact o))
    · refine (sup_eq_right.2 (le_inf (bM ψ c) (bM' ψ))).symm.trans (congrArg _ ?_)
      rw [v e ⟨ψ, c⟩, v e' ⟨ψ, c⟩]
      exact valueSpan_inf_of_finrank_eq _ _ _ (o.1.1 c) (o.1.2 c) (o.2.1 c) (o.2.2 c)
    · rw [valueSpan_sup, ← v e, ← v e']; exact (sup_eq_right.2 (le_sup_of_le_left (bM ψ c))).symm
  · have e2 : sat (pp M) = pp M := sat_sat₂ (bq' e)
    have : HoldsOffThinSet fun ψ => pp (pp M) ψ = M ψ := holdsOffThinSubset_mono (Th_and_of_isDomain (PP e2) (ti (PP e))) fun ψ _ c o => by
      rw [o.1, o.2, invCharacter_invCharacter]
      have : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := finite_of_comp_eq_zero_imp x fun s m e => funext fun y => ((z2 y).choose_spec.2 ⟨ψ, c⟩ _ m).trans (by simp [show ∀ i, s (x i) = 0 from congrFun e])
      exact pq_pq_eq_self (pr ⟨ψ, c⟩) ((kq ⟨ψ, c⟩).2 (invCharacter_mul_self ψ)).1 (bM ψ c) (zl e ⟨ψ, c⟩)
    exact (sat_sat₂ (bq' e2)).symm.trans (((sat_le_sat_of_th_le (holdsOffThinSubset_mono this fun _ _ _ => le_of_eq)).antisymm (sat_le_sat_of_th_le (holdsOffThinSubset_mono this fun _ _ _ => ge_of_eq))).trans e)
end ProPGrothendieck.VirtuallySolubleAction
