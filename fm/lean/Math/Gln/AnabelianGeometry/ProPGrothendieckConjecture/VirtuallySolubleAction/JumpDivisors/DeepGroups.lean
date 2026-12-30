import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.SplittingRotation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule MonoidHom Module
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] {N : Set (V → V)} {ψ : Pt p V} {A B : Submodule ℂ_[p] (V → ℂ_[p])} {M : Fa p V}
theorem finrank_coboundaries_eq_one₄ (n : ψ ≠ 1) : finrank ℂ_[p] (TwistedCoboundaries ψ) = 1 := finrank_span_singleton fun o => let ⟨y, u⟩ := exists_apply_sub_one_ne_zero_of_ne_one n; u (congrFun o y)
omit [Group V] in
theorem eq_of_le_of_finrank_eq_succ (l : A ≤ B) {r} (a : finrank ℂ_[p] A = r + 1) (b : finrank ℂ_[p] B = r + 1) : A = B :=
  have := Module.finite_of_finrank_eq_succ b; eq_of_le_of_finrank_eq l (a.trans b.symm)
theorem iInf_mul_eq_one_eq_jv (F : Fa p V) (ψ : Pt p V) : ⨅ χ, ⨅ _ : χ * ψ = 1, F χ = F (inverseCharacterByInversion ψ) := iInf_mul_eq_one_eq_invCharacter F ψ
variable [TopologicalSpace V]
theorem yk_eq_self_of_complement (a : IsStableCocycleSubmodule N ψ A) (b : IsStableCocycleSubmodule N ψ B) (i : B ⊓ A ≤ TwistedCoboundaries ψ) (s : ContinuousTwistedCocycles ψ ≤ A ⊔ B) (h : ContinuousTwistedCocycles ψ ≤ yk N ψ (ContinuousTwistedCocycles ψ)) : yk N ψ A = A := by
  have l : yk N ψ A ≤ A := sup_le a.1 (span_le.2 (by rintro _ ⟨k, m, c, o, rfl⟩; exact sub_mem (a.2.2 k m c o) o))
  refine l.antisymm ((le_inf ((a.2.1.trans h).trans (sup_le (le_sup_of_le_right b.1) (span_le.2 ?_))) le_rfl).trans ((sup_inf_assoc_of_le B l).trans_le (sup_le le_rfl (i.trans le_sup_left))))
  rintro _ ⟨k, m, c, o, rfl⟩
  obtain ⟨u, v, w, z, rfl⟩ := mem_sup.1 (s o)
  exact mem_sup.2 ⟨_, mem_sup_right (subset_span ⟨k, m, u, v, rfl⟩), _, sub_mem (b.2.2 k m w z) z, funext fun y => by simp; ring⟩
theorem le_cocycles_of_saturated (s : sat M = M) (c : Continuous ψ) : M ψ ≤ ContinuousTwistedCocycles ψ := ((congrFun s ψ).symm.trans (saturation_eq_span_range_sections (fun ψ _ => coboundaries_le_of_sat_eq s ψ) ψ)).trans_le (span_le.2 (by rintro _ ⟨t, rfl⟩; exact t.2.2.1 ψ c))
theorem IsCharacterFixingGroup.pp [IsTopologicalGroup V] (h : IsCharacterFixingGroup p N) (s : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ)) (c : Continuous ψ) : IsStableCocycleSubmodule N ψ (pp M ψ) :=
  h.sat (fun ψ c => by rw [iInf_mul_eq_one_eq_jv fun χ => VirtuallySolubleAction.pq ψ (M χ)]; exact h.pq c (continuous_jv₂ c) (jv_mul_self ψ) (s _ (continuous_jv₂ c))) c
end
theorem layer_cocycles_eq_vs_and_exists_uv : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → HasFreeFiniteRankHomology p U ∧ HasFreeFiniteRankHomology p (U × U) ∧ (∃ O ≤ U, IsOpenCharacteristicSubgroup O) ∧ (∀ ψ : Pt p U, Gd ψ → ψ ≠ 1) ∧ (∃ ψ : Pt p U, IsGenericPointOf Set.univ ψ) ∧ Module.Finite (Br p U) (CocycleSectionsAlongFamily (uc p U)) ∧
    (∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ≠ 1 → ContinuousTwistedCocycles Ψ.1 = vs (vl Ψ) (CocycleSectionsAlongFamily (uc p U))) ∧ (∃ (h : ℕ) (x : _ → U) (θ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter x θ ∧ jX (p := p) x) ∧ (∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ = pq ψ (ContinuousTwistedCocycles (inverseCharacterByInversion ψ)) ∧ ContinuousTwistedCocycles ψ = pq ψ (TwistedCoboundaries (inverseCharacterByInversion ψ))) ∧
    ∀ M : Fa p U, sat M = M → (∃ r, HoldsOffThinSet (fun ψ => finrank ℂ_[p] (M ψ) = r) ∧ ∀ ψ, Gd ψ → finrank ℂ_[p] (M ψ) = r) ∧ pp (pp M) = M ∧ sat (pp M) = pp M ∧ HoldsOffThinSet (fun ψ => pp M ψ = pq ψ (M (inverseCharacterByInversion ψ))) ∧
      (∀ ψ : Pt p U, Continuous ψ → pp M ψ ≤ pq ψ (M (inverseCharacterByInversion ψ))) ∧ (HoldsOffThinSet (fun ψ => pp M ψ ≤ TwistedCoboundaries ψ) → HoldsOffThinSet fun ψ => ContinuousTwistedCocycles ψ ≤ M ψ) ∧ (HoldsOffThinSet (fun ψ => M ψ ⊓ pp M ψ ≤ TwistedCoboundaries ψ) → HoldsOffThinSet fun ψ => ContinuousTwistedCocycles ψ ≤ M ψ ⊔ pp M ψ) := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 hQ h3 h4 h5 U o
  obtain ⟨h, x, ω, u⟩ := universalStatement_holds p Q g a b G p2 hQ h3 h4 h5 U o
  obtain ⟨f, f', -⟩ := kf_holds p Q g a b G p2 hQ h3 h4 h5 U U o o
  obtain ⟨_, ⟨_, _⟩, gp, -⟩ := boundedRingNoetherianFactorial_holds p U f
  have c1 : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  obtain ⟨-, z2, z3⟩ := sectionsFoxVectorsFibres_holds p Q g a b G p2 hQ h3 h4 h5 U h x ω U u f (uc p U) ⟨_root_.id, 1, continuous_id, c1, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩
  simp only [vl_comp_uc] at z2 z3
  have fi : Module.Finite (Br p U) (CocycleSectionsAlongFamily (uc p U)) := finite_of_comp_eq_zero_imp x fun s m e => funext fun y => boundedFunctionRing_ext fun Ψ => ((z2 y).choose_spec.2 Ψ _ (mem_zs_uc_iff.1 m Ψ)).trans (by simp [show ∀ i, s (x i) = 0 from congrFun e])
  have ks := fun M (s : sat M = M) => saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G p2 hQ h3 h4 h5 U (uc p U) M o vl_uc_apply fun ψ _ => coboundaries_le_of_sat_eq s ψ
  obtain ⟨κ, -, kq⟩ := primitivesFromValuesAndPairing_holds p Q g a b G p2 hQ h3 h4 h5 U h x ω U u f ⟨⟨fun y => uc p U y⁻¹, by simp⟩, fun y z => by simp [mul_comm]⟩ (uc p U) ⟨(·⁻¹), 1, continuous_inv, c1, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩
    ⟨_root_.id, 1, continuous_id, c1, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩
  replace kq := fun Ψ : ContinuousCharacterPoint p U => kq Ψ (inverseCharacterByInversion Ψ.1) Ψ.1 (MonoidHom.ext fun _ => rfl) (vl_comp_uc Ψ).symm
  have pz := fun ψ c => (kq ⟨ψ, c⟩).2 (jv_mul_self ψ)
  have sp : ∀ M : Fa p U, sat M = M → sat (pp M) = pp M := fun M s => sat_sat₂ fun ψ c => by rw [iInf_mul_eq_one_eq_jv fun χ => pq ψ (M χ)]; exact coboundaries_le_pq_of_mul_eq_one c (jv_mul_self ψ) (le_cocycles_of_saturated s (continuous_jv₂ c))
  have tp : ∀ M : Fa p U, sat M = M → HoldsOffThinSet fun ψ => pp M ψ = pq ψ (M (inverseCharacterByInversion ψ)) := fun M s => holdsOffThinSubset_mono ((ks M s).2.2.2 M s s).2.1 fun ψ _ _ k => k.2.2 _ (jv_mul_self ψ)
  have fu : ∀ M : Fa p U, sat M = M → HoldsOffThinSet (fun ψ => pp M ψ ≤ TwistedCoboundaries ψ) → HoldsOffThinSet fun ψ => ContinuousTwistedCocycles ψ ≤ M ψ := fun M s t => holdsOffThinSubset_mono (Th_and_of_isDomain (tp _ (sp M s)) (ti_preimage_jv f t)) fun ψ _ c k => by
    rw [((ks M s).2.2.2 M s s).2.2] at k
    rw [k.1, ← (pz ψ c).2]
    exact span_mono fun _ a => ⟨a.1, fun v m => a.2 v (k.2 m)⟩
  refine ⟨f, f', let ⟨_, _, _, w⟩ := universalStatement_holds p Q g a b G p2 hQ h3 h4 h5 ⊤ isOpen_univ; exists_le_cr_of_ub (ub_of_uv hQ w) o, fun ψ => Gd.ne f (i := .inl ⟨0, zero_lt_two.trans_le u.2.1.1⟩) (j := .inr ⟨0, zero_lt_two.trans_le u.2.1.1⟩)
    (characterFamilyRegularity_of boundedRingNoetherianFactorial_holds p Q g a b G p2 hQ h3 h4 h5 U h x ω U u f (uc p U) _root_.id (.id U) 1 c1 continuous_id continuous_id (fun _ => rfl) fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm) Sum.inr_ne_inl,
    let ⟨Ψ, e⟩ := gp ⊥ Ideal.isPrime_bot; ⟨Ψ.1, Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 e)⟩, fi, fun Ψ n => ((z3 Ψ _ rfl).2.1 n).1, ⟨h, x, ω, u, fun y => (z2 y).imp fun _ k => k.2,
    Sum.elim (fun i => 1 - uc p U (x (.inr i))) fun i => uc p U (x (.inl i)) - 1, fun Ψ w => .trans (iff_of_eq (congrArg (· = 0) ?_)) ((z3 Ψ _ rfl).2.2 w)⟩, fun ψ c => ⟨(pz ψ c).1.symm, (pz ψ c).2.symm⟩,
    fun M s => ⟨?_, ((ks M s).2.2.2 M s s).2.2, sp M s, tp M s, fun ψ => pp_le_pq_jv f (x := x) (κ := κ) (fun Ψ v m c n => ?_) s, fu M s, fun t => ?_⟩⟩
  · rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [vl_uc_apply]; ring
  · obtain ⟨W, -, -, -, -, k⟩ := (ks M s).2.1
    obtain ⟨k1, k2⟩ := k _ fun _ => .rfl
    rw [s] at k1 k2
    exact ⟨_, k1, fun ψ ⟨S, d, e⟩ => e.2.2 _ (d.elim (k2 S) (by rintro rfl; exact k1))⟩
  · have := (kq Ψ).1 v m c n
    rw [jv_mul_self] at this
    simp only [SurfaceGroupOuterActions.mu, Pi.sub_apply, Function.comp_apply, MonoidHom.one_apply, Pi.one_apply, sub_self, zero_mul, Finset.sum_const_zero] at this
    exact ⟨fun ⟨b, k⟩ => ((this _).1 ⟨b, k, rfl⟩).symm, fun k => ((this 0).2 k.symm).imp fun _ => And.left⟩
  · have l : ∀ M' ≤ M ⊔ pp M, sat M' = M' → pp (sat (M ⊔ pp M)) ≤ pp M' := fun M' l e => annihilatorFamily_anti (e.ge.trans (sat_le_sat_of_th_le (Th_of_forall_continuous fun ψ _ => l ψ)))
    exact holdsOffThinSubset_mono (Th_and_of_isDomain (fu _ (sat_sat₂ fun ψ _ => le_sup_of_le_left (coboundaries_le_of_sat_eq s ψ)) (holdsOffThinSubset_mono t fun ψ _ _ k => (le_inf (((l _ le_sup_right (sp M s)).trans_eq ((ks M s).2.2.2 M s s).2.2) ψ) (l _ le_sup_left s ψ)).trans k))
      ((ks M s).2.2.2 _ s (sp M s)).2.1) fun ψ _ _ k => k.1.trans_eq k.2.2.1
theorem dr_mono_antitone {Q : Type} [Group Q] {K K' : Subgroup (MulAut Q)} (l : K' ≤ K) {d d'} (e : d ≤ d') : dr K' d' ≤ dr K d := by
  refine le_trans (b := dr K' d) (Subgroup.map_mono (derivedSeries_antitone _ e)) ?_
  clear e
  induction d with
  | zero => rwa [dr_zero, dr_zero]
  | succ d i => rw [dr_succ, dr_succ]; exact Subgroup.commutator_mono i i
theorem exists_deep_group : ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => HoldsForDeepGroups p G U fun N => IsCharacterFixingGroup p N ∧ (∃ K ≤ HomologyTrivialStabilizer p G U, N = rs K U) ∧ HoldsForDeepGroups p G U fun N' => N' ⊆ N ∧ ∀ g : MulAut U, ⇑g ∈ N → ∀ k ∈ N', g ∘ k ∘ g.symm ∈ N' := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op
  obtain ⟨O, l, c⟩ := (layer_cocycles_eq_vs_and_exists_uv p Q g a b G₀ h1 h2 h3 h4 h5 U op).2.2.1
  have ke := fun U l o => (deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U l o).2
  refine ⟨O, 0, c, fun O' l' d _ c' => ?_⟩
  have n := (dr_le_self d).trans (ke U le op O' (l'.trans l) c').1
  refine ⟨?_, ⟨_, n, rfl⟩, O', d, c', fun W u e v w => ⟨fun _ ⟨k, m, o⟩ => ⟨k, dr_mono_antitone (ke O' ((l'.trans l).trans le) c'.1 W u w).1 v m, o⟩, fun t ⟨k, m, o⟩ s ⟨k', m', o'⟩ =>
    ⟨k * k' * k⁻¹, (Subgroup.mem_normalizer_iff.1 (((ke U le op W ((u.trans l').trans l) w).2.1 e).1 (n m).1) _).1 m', fun y => ?_⟩⟩⟩
  · obtain ⟨r, e, k⟩ := (ke U le op O l c).2.2 _ n
    rw [e]
    refine ⟨⟨1, by simp⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    refine ⟨r t, rfl, (k t).1, ⟨t⁻¹, by simp [MulAut.inv_def]⟩, (k t).2.2, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact ⟨t * s, by simp⟩
  · obtain ⟨y, rfl⟩ := t.surjective y
    simp [o, o']
end ProPGrothendieck.VirtuallySolubleAction
