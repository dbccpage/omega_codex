import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.RelationModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {M : Fa p V} {ψ : Pt p V}
omit [IsTopologicalGroup V] in
theorem coboundaries_le_cocycles (c : Continuous ψ) : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := span_le.2 (Set.singleton_subset_iff.2 (subset_span ⟨c.sub continuous_const, fun u v => by simp only [map_mul]; ring⟩))
omit [IsTopologicalGroup V] in
theorem saturation_le_cocycles (c : Continuous ψ) : sat M ψ ≤ ContinuousTwistedCocycles ψ := sup_le (coboundaries_le_cocycles c) (span_le.2 (by rintro _ ⟨s, -, a, -, rfl⟩; exact a ψ c))
theorem coboundaries_le_iInf_pq (s : sat M = M) (c : Continuous ψ) : TwistedCoboundaries ψ ≤ ⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (M χ) := le_iInf₂ fun χ e => by
  have e1 : ∀ y, χ y * ψ y = 1 := DFunLike.congr_fun e
  have cχ : Continuous χ := (c.comp continuous_inv).congr fun y => by
    change ψ y⁻¹ = _
    rw [← one_mul (ψ y⁻¹), ← e1 y, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  refine span_mono (Set.singleton_subset_iff.2 ⟨coboundaries_le_cocycles c (subset_span rfl), fun v m χ' e' => ?_⟩)
  obtain ⟨a, b⟩ := mem_continuousTwistedCocycles_iff₂.1 (saturation_le_cocycles cχ (s.ge χ m))
  refine ⟨ψ * v, c.mul a, fun x y => ?_⟩
  simp only [Pi.mul_apply, map_mul, b, show χ' x * ψ x = 1 from DFunLike.congr_fun e' x]
  linear_combination ψ y * v y * e1 x
end
section
variable {p : ℕ} [Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] {h : ℕ} {x : Fin h ⊕ Fin h → U} {θ : U →* Br p U} (hθ : ∀ Ψ y, vl Ψ (θ y) = Ψ.1 y)
  (ij : ∀ Ψ : ContinuousCharacterPoint p U, ∀ c ∈ ContinuousTwistedCocycles Ψ.1, (∀ i, c (x i) = 0) → c = 0) (z3 : ∀ Ψ : ContinuousCharacterPoint p U, ∀ s ∈ CocycleSectionsAlongFamily θ, vl Ψ ∘ s ∈ ContinuousTwistedCocycles Ψ.1) {ξ η : Fin h ⊕ Fin h → Br p U} (hξ : ξ = θ ∘ x - 1)
include ij z3 in
theorem zs_eq_of_comp_eq : ∀ s ∈ CocycleSectionsAlongFamily θ, ∀ s' ∈ CocycleSectionsAlongFamily θ, s ∘ x = s' ∘ x → s = s' := fun s m s' m' e => funext fun y => boundedFunctionRing_ext fun Ψ => sub_eq_zero.1
  (congrFun (ij Ψ _ (sub_mem (z3 Ψ s m) (z3 Ψ s' m')) fun i => sub_eq_zero.2 (congrArg (vl Ψ) (congrFun e i))) y)
include hθ hξ in
theorem vl_minor_eq_zero_of_mem_coboundaries (Ψ : ContinuousCharacterPoint p U) (s : U → Br p U) (m : vl Ψ ∘ s ∈ TwistedCoboundaries Ψ.1) (i j) : vl Ψ (ξ i * s (x j) - ξ j * s (x i)) = 0 := by
  obtain ⟨c, e⟩ := mem_span_singleton.1 m
  have e : ∀ y, vl Ψ (s y) = c * (Ψ.1 y - 1) := fun y => (congrFun e y).symm
  simp only [hξ, map_sub, map_mul, e, Pi.sub_apply, Function.comp, Pi.one_apply, map_one, hθ]
  ring
variable {W W' : Submodule (Br p U) (U → Br p U)} (w1 : W ≤ CocycleSectionsAlongFamily θ) (v1 : W' ≤ CocycleSectionsAlongFamily θ)
include hθ hξ ij z3 w1 v1 in
theorem ti_inf_ne_coboundaries_of_not_dvd_minor (gen : ∀ P : Ideal (Br p U), P.IsPrime → ∃ Ψ, RingHom.ker (vl Ψ) = P) {M P : Fa p U} (w4 : ∀ Ψ : ContinuousCharacterPoint p U, M Ψ.1 = vs (vl Ψ) W) (v4 : ∀ Ψ : ContinuousCharacterPoint p U, P Ψ.1 = vs (vl Ψ) W') {f : Br p U} (q : Prime f) {w w' z}
    (m1 : w ∈ W) (m2 : w' ∈ W') (y : w ∘ x + w' ∘ x = f • z) {i j} (n : ¬ f ∣ ξ i * w (x j) - ξ j * w (x i)) : HoldsOffThinSubset (Subtype.val '' {Ψ | vl Ψ f = 0}) fun ψ => M ψ ⊓ P ψ ≠ TwistedCoboundaries ψ := by
  refine Ti_iff_exists_nonvanishing_function.2 ⟨ξ i * w (x j) - ξ j * w (x i), ?_, fun Φ ⟨Φ', z, r⟩ n' o' => n' (vl_minor_eq_zero_of_mem_coboundaries hθ hξ Φ w (o'.le ⟨w4 Φ ▸ comp_mem_valueSpan _ m1, ?_⟩) _ _)⟩
  · obtain ⟨Φ, r⟩ := gen _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
    exact ⟨Φ, ⟨Φ, r.ge (Ideal.mem_span_singleton_self f), rfl⟩, fun z => n (Ideal.mem_span_singleton.1 (r.le z))⟩
  obtain rfl := Subtype.ext r
  rw [eq_neg_of_add_eq_zero_left (ij Φ' _ (add_mem (z3 Φ' w (w1 m1)) (z3 Φ' w' (v1 m2))) fun k => ((map_add ..).symm.trans (congrArg (vl Φ') (congrFun y k))).trans (by
    simp [show vl Φ' f = 0 from z])), v4]
  exact neg_mem (comp_mem_valueSpan _ m2)
end
section
variable {R U C : Type} [CommRing R] [IsDomain R] [Field C] {h : ℕ} {x : Fin h ⊕ Fin h → U} {Z W W' : Submodule R (U → R)} (ij : ∀ s ∈ Z, ∀ s' ∈ Z, s ∘ x = s' ∘ x → s = s') (w1 : W ≤ Z) (v1 : W' ≤ Z)
include ij w1 v1
theorem exists_smul_mem_sup_of_valueSpan_le (_ : IsNoetherianRing R) {e : R →+* C} (i : Function.Injective e) (zs : vs e Z ≤ vs e W ⊔ vs e W') (s) (m : s ∈ Z) : ∃ a : R, a ≠ 0 ∧ a • s ∈ W ⊔ W' := by
  have : Module.Finite R Z := .of_injective (LinearMap.funLeft R R x ∘ₗ Z.subtype) fun s s' e => Subtype.ext (ij _ s.2 _ s'.2 e)
  have : Module.Finite R ↥(W ⊔ W') := .of_injective _ (inclusion_injective (sup_le w1 v1))
  have rk : ∀ (W : Submodule R (U → R)) [Module.Finite R W], finrank C (vs e W) = finrank R W := fun W _ =>
    (finrank_valueSpan_eq_off_hypersurface (f := 0) (by simpa using Ideal.isPrime_bot) W (.inl rfl)).elim fun d a => a.2 _ ((map_ne_zero_iff _ i).2 fun o => a.1 (by rw [o]))
  exact exists_smul_mem_of_le_of_finrank_le (sup_le w1 v1) (by rw [← rk, ← rk]; exact finrank_mono (zs.trans_eq (valueSpan_sup ..).symm)) m
theorem exists_ne_zero_and_le_or_le_of_dvd_minors [CharZero C] (_ : UniqueFactorizationMonoid R) (h2 : 2 ≤ h) {ξ} {β : U → R} (hξ : β ∘ x = ξ) (rq : IsRegularInEveryOrder ξ) (z1 : ∀ w, SurfaceGroupOuterActions.mu ξ w = 0 ↔ ∃ s ∈ Z, s ∘ x = w) (w2 : ∀ (a : R), ∀ s ∈ Z, a ≠ 0 → a • s ∈ W → s ∈ W) (w3 : β ∈ W)
    (v2 : ∀ (a : R), ∀ s ∈ Z, a ≠ 0 → a • s ∈ W' → s ∈ W') (v3 : β ∈ W') (tor : ∀ s ∈ Z, ∃ a : R, a ≠ 0 ∧ a • s ∈ W ⊔ W') (t1 : ∀ w ∈ W, w ∈ W' → ∀ i j, ξ i * w (x j) - ξ j * w (x i) = 0) (e : R →+* C) (e0 : ∀ i, e (ξ i) = 0)
    (no : ∀ f, Prime f → e f = 0 → ∀ w ∈ W, ∀ w' ∈ W', ∀ z, w ∘ x + w' ∘ x = f • z → ∀ i j, f ∣ ξ i * w (x j) - ξ j * w (x i)) : (∃ l, ξ l ≠ 0) ∧ (Z ≤ W ∨ Z ≤ W') := by
  let η : _ → R := Sum.elim (fun i => -ξ (.inr i)) fun i => ξ (.inl i)
  have mu : ∀ w, η ⬝ᵥ w = 0 ↔ ∃ s ∈ Z, s ∘ x = w := fun w => by
    rw [← z1, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Eq.congr_left (Finset.sum_congr rfl fun i _ => by simp only [η, Sum.elim_inl, Sum.elim_inr]; ring)
  have rη : IsRegularInEveryOrder η := rq_of_signed_reindex rq Sum.swap_leftInverse.injective (by rintro (i | i); exacts [.inr rfl, .inl rfl])
  have n4 : 4 ≤ Fintype.card (Fin h ⊕ Fin h) := by simp; omega
  let L := LinearMap.funLeft R R x
  have S : ∀ W ≤ Z, (∀ (a : R), ∀ s ∈ Z, a ≠ 0 → a • s ∈ W → s ∈ W) → β ∈ W → isSaturatedRelationSubmodule ξ η (W.map L) := fun W w1 w2 w3 =>
    ⟨fun _ ⟨s, m, e⟩ => (mu _).2 ⟨s, w1 m, e⟩, ⟨_, w3, hξ⟩, fun a w n o ⟨s', m', e⟩ => by
      obtain ⟨s, m, rfl⟩ := (mu w).1 o
      exact ⟨s, w2 a s m n (ij s' (w1 m') _ (smul_mem _ a m) e ▸ m'), rfl⟩⟩
  let l : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have x0 : ξ l ≠ 0 := fun o => one_ne_zero (koszul_eq_zero_of_mul_eq_zero rq l (by rw [o, zero_mul]) : (1 : R) = 0)
  choose s s1 s2 using fun i j => (mu _).1 (dotProduct_koszulRelation (η := η) i j)
  choose d d1 d2 using fun a b => tor _ (s1 a b)
  obtain ⟨D, D1, D2⟩ := exists_map_ne_zero_of_prime_cancel e (P := fun d => ∀ i j, d • koszulRelation η i j ∈ W.map L ⊔ W'.map L) (fun f q o c m i j => by
      obtain ⟨_, ⟨w, m1, rfl⟩, _, ⟨w', m2, rfl⟩, y⟩ := mem_sup.1 (m i j)
      rw [mul_smul] at y
      exact mem_sup_of_dvd_minors rq (by omega) (S W w1 w2 w3) (S W' v1 v2 v3) q.ne_zero (mem_map_of_mem m1) (mem_map_of_mem m2) y (no f q o w m1 w' m2 _ y))
    (Finset.prod_ne_zero_iff.2 fun (k : _ × _) (_ : k ∈ Finset.univ) => d1 k.1 k.2) fun i j => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j)), mul_smul, ← Submodule.map_sup, ← s2]
      exact smul_mem _ _ (mem_map_of_mem (f := L) (d2 i j))
  have zz : ∀ W ≤ Z, (∀ w, η ⬝ᵥ w = 0 → w ∈ W.map L) → Z ≤ W := fun W w1 o s m => by
    obtain ⟨s', m', e⟩ := o _ ((mu _).2 ⟨s, m, rfl⟩)
    exact ij s' (w1 m') s m e ▸ m'
  refine ⟨⟨l, x0⟩, (relationModule_le_or_le_of_mem_sup e rη (by rintro (i | i) <;> simp [η, e0]) n4 (S W w1 w2 w3) (S W' v1 v2 v3) x0 ?_ D1 D2).imp (zz W w1) (zz W' v1)⟩
  rintro _ ⟨w, m, rfl⟩ ⟨w', m', y⟩
  obtain rfl := ij w' (v1 m') w (w1 m) y
  exact ((koszulExactAtEnds_holds _ _ ξ rq).2 (by omega)).1 _ fun i j => sub_eq_zero.1 (t1 w' m m' i j)
end
theorem ne_one_and_cocycleSections_le_or_le {p : ℕ} [Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] (fv : HasFreeFiniteRankHomology p U) {h : ℕ} {x : Fin h ⊕ Fin h → U} {θ : U →* Br p U} (hθ : ∀ Ψ y, vl Ψ (θ y) = Ψ.1 y)
    (ij : ∀ Ψ : ContinuousCharacterPoint p U, ∀ c ∈ ContinuousTwistedCocycles Ψ.1, (∀ i, c (x i) = 0) → c = 0) (z3 : ∀ Ψ : ContinuousCharacterPoint p U, ∀ s ∈ CocycleSectionsAlongFamily θ, vl Ψ ∘ s ∈ ContinuousTwistedCocycles Ψ.1) {ξ : Fin h ⊕ Fin h → Br p U} (hξ : ξ = θ ∘ x - 1) (h2 : 2 ≤ h) (rq : IsRegularInEveryOrder ξ)
    (z1 : ∀ w, SurfaceGroupOuterActions.mu ξ w = 0 ↔ ∃ s ∈ CocycleSectionsAlongFamily θ, s ∘ x = w) {M : Fa p U} {W W'} (w1 : W ≤ CocycleSectionsAlongFamily θ) (w2 : ∀ (a : Br p U), ∀ s ∈ CocycleSectionsAlongFamily θ, a ≠ 0 → a • s ∈ W → s ∈ W) (w3 : ⇑θ - 1 ∈ W) (w4 : ∀ Ψ : ContinuousCharacterPoint p U, M Ψ.1 = vs (vl Ψ) W)
    (v1 : W' ≤ CocycleSectionsAlongFamily θ) (v2 : ∀ (a : Br p U), ∀ s ∈ CocycleSectionsAlongFamily θ, a ≠ 0 → a • s ∈ W' → s ∈ W') (v3 : ⇑θ - 1 ∈ W') (v4 : ∀ Ψ : ContinuousCharacterPoint p U, pp M Ψ.1 = vs (vl Ψ) W') {Ψ : ContinuousCharacterPoint p U} (i : Function.Injective (vl Ψ))
    (zs : vs (vl Ψ) (CocycleSectionsAlongFamily θ) ≤ M Ψ.1 ⊔ pp M Ψ.1) (t1 : M Ψ.1 ⊓ pp M Ψ.1 = TwistedCoboundaries Ψ.1) (no : ¬ ∃ S, (IsPrimeDivisorOfDisc S ∧ HoldsOffThinSubset S fun ψ => M ψ ⊓ pp M ψ ≠ TwistedCoboundaries ψ) ∧ 1 ∈ S) : Ψ.1 ≠ 1 ∧ (CocycleSectionsAlongFamily θ ≤ W ∨ CocycleSectionsAlongFamily θ ≤ W') := by
  obtain ⟨nr, ⟨_, uf⟩, gen, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p U fv
  have ij' := zs_eq_of_comp_eq ij z3
  have ev : ∀ Ψ i, vl Ψ (ξ i) = Ψ.1 (x i) - 1 := fun Ψ i => by rw [hξ, ← hθ]; rfl
  rw [w4, v4] at zs
  have a1 := exists_smul_mem_sup_of_valueSpan_le ij' w1 v1 nr i zs
  have a2 : ∀ w ∈ W, w ∈ W' → ∀ i j, ξ i * w (x j) - ξ j * w (x i) = 0 := fun w m m' a b => i ((vl_minor_eq_zero_of_mem_coboundaries hθ hξ Ψ w (t1.le ⟨(w4 Ψ).ge (comp_mem_valueSpan _ m), (v4 Ψ).ge (comp_mem_valueSpan _ m')⟩) a b).trans (vl Ψ).map_zero.symm)
  have a3 := exists_ne_zero_and_le_or_le_of_dvd_minors ij' w1 v1 uf h2 (β := ⇑θ - 1) hξ.symm rq z1 w2 w3 v2 v3 a1 a2 (vl ⟨1, continuous_const⟩) (fun i => (ev _ i).trans (sub_self _))
  obtain ⟨⟨l, n⟩, o⟩ := a3 fun f q o w m w' m' z y a b => by_contra fun n => no ⟨_, ⟨(pd _).2 ⟨f, q, rfl⟩, ti_inf_ne_coboundaries_of_not_dvd_minor hθ ij z3 hξ w1 v1 gen w4 v4 q m m' y n⟩, _, o, rfl⟩
  exact ⟨fun o => n (i ((ev Ψ l).trans (by rw [o, (vl Ψ).map_zero]; exact sub_self _))), o⟩
theorem ni_of_ks (ks : SaturatedFamilies₂) : NoIdempotentAtTrivialCharacter := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op M sM th
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U op
  have fv := fv_holds₂ (ub_of_uv h2 u)
  obtain ⟨-, ⟨_, -⟩, gen, -⟩ := boundedRingNoetherianFactorial_holds p U fv
  let θ := uc p U
  have o1 : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  obtain ⟨z1, z2, z3⟩ := sectionsFoxVectorsFibres_holds p Q g a b G₀ h1 h2 h3 h4 h5 U h x χ U u fv θ ⟨id, 1, continuous_id, o1, fun _ _ => (mul_one _).symm⟩
  replace z3 := fun Ψ : ContinuousCharacterPoint p U => z3 Ψ Ψ.1 rfl
  have rq := characterFamilyRegularity_of boundedRingNoetherianFactorial_holds p Q g a b G₀ h1 h2 h3 h4 h5 U h x χ U u fv θ id (.id _) 1 o1 continuous_id continuous_id (fun _ => rfl) fun _ _ => (mul_one _).symm
  replace ks := fun M => ks p Q g a b G₀ h1 h2 h3 h4 h5 U θ M op fun _ _ => rfl
  have bl : ∀ {M : Fa p U}, sat M = M → ∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ := fun s ψ _ => s ▸ le_sup_left
  have sp : ∀ {M : Fa p U}, sat M = M → sat (pp M) = pp M := fun s => (ks _ fun _ => coboundaries_le_iInf_pq s).1
  have k := fun {M M' : Fa p U} (s : sat M = M) s' => (ks M (bl s)).2.2.2 M' s s'
  obtain ⟨Ψ, i⟩ := gen ⊥ Ideal.isPrime_bot
  rw [← RingHom.injective_iff_ker_eq_bot] at i
  have gp := Gp_univ_iff_value_injective.2 i
  obtain ⟨t1, t2, t3⟩ := gp.2.2 _ th
  have sN := (ks (M ⊔ pp M) fun ψ c => (bl sM ψ c).trans le_sup_left).1
  have sZ := (ks ContinuousTwistedCocycles fun _ => coboundaries_le_cocycles).1
  have zs : vs (vl Ψ) (CocycleSectionsAlongFamily θ) ≤ M Ψ.1 ⊔ pp M Ψ.1 := by
    have := annihilatorFamily_anti ((k (sp sN) (sp sZ)).1 _ gp ((le_inf ((annihilatorFamily_anti ((sp sM).ge.trans (i1_sat fun _ _ _ => mem_sup_right)) _).trans ((k sM sM).2.2.le _))
      (annihilatorFamily_anti (sM.ge.trans (i1_sat fun _ _ _ => mem_sup_left)) _)).trans (t1.le.trans le_sup_left))) Ψ.1
    rw [(k sZ sZ).2.2, (k sN sN).2.2, (gp.2.2 _ (k sM (sp sM)).2.1).2.1] at this
    refine (span_le.2 ?_).trans this
    rintro _ ⟨s, m, rfl⟩
    choose φ f1 f2 using fun y => exists_boundedFunction_eq_value (s y)
    have f3 : ∀ ω : Pt p U, Continuous ω → (φ · ω) ∈ ContinuousTwistedCocycles ω := fun ω c => by
      convert (z3 ⟨ω, c⟩).1 s m using 1
      exact funext fun y => f2 y ⟨ω, c⟩
    exact mem_sup_right (subset_span ⟨fun ω y => φ y ω, f1, f3, Th_of_forall_continuous f3, funext fun y => (f2 y Ψ).symm⟩)
  obtain ⟨W, w1, w2, w3, w4, -⟩ := (ks M (bl sM)).2.1
  obtain ⟨W', v1, v2, v3, v4, -⟩ := (ks _ (bl (sp sM))).2.1
  rw [sM] at w4
  rw [sp sM] at v4
  by_contra no
  obtain ⟨n, o⟩ := ne_one_and_cocycleSections_le_or_le fv (fun _ _ => rfl) (fun Ψ c m o => funext fun y => (z2 y).elim fun α a => (a.2 Ψ c m).trans (by simp [o])) (fun Ψ => (z3 Ψ).1) rfl u.2.1.1 rq z1 w1 w2 w3 w4 v1 v2 v3 v4 i zs t1 no
  have mz : M Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1 := sM ▸ saturation_le_cocycles Ψ.2
  have zz : ∀ W, CocycleSectionsAlongFamily θ ≤ W → ContinuousTwistedCocycles Ψ.1 ≤ vs (vl Ψ) W := fun W o => ((z3 Ψ).2.1 n).1.trans_le (span_mono (Set.image_mono o))
  exact o.elim (fun o => t3 (mz.antisymm ((zz W o).trans (w4 Ψ).ge))) fun o => t2 ((inf_eq_left.2 (mz.trans ((zz W' o).trans (v4 Ψ).ge))).symm.trans t1)
theorem nonSplitting_of_saturatedFamilies : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion → SaturatedFamilies₂ → NoIdempotentAtTrivialCharacter := fun _ => ni_of_ks
end ProPGrothendieck.VirtuallySolubleAction
