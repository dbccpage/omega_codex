import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.RelationModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Module Submodule Topology
open scoped Classical
theorem exists_finrank_span_le_near_point {A C J : Type} [CommRing A] [Field C] (e₀ : A →+* C) (T : Set (J → A)) [Module.Finite C (span C ((e₀ ∘ ·) '' T))] : ∃ d, e₀ d ≠ 0 ∧ ∀ e : A →+* C, e d ≠ 0 →
    ∀ B : Submodule C (J → C), Module.Finite C B → (∀ t ∈ T, e ∘ t ∈ B) → finrank C (span C ((e₀ ∘ ·) '' T)) ≤ finrank C B := by
  obtain ⟨f, m, -, l⟩ := exists_fun_fin_finrank_span_eq C ((e₀ ∘ ·) '' T)
  choose t m k using m
  obtain ⟨τ, h⟩ := exists_det_ne_zero_of_dotProduct_injective (fun j k => e₀ (t k j)) fun σ q => funext (Fintype.linearIndependent_iff.1 l σ (funext fun j => by simpa [dotProduct, mul_comm, ← k] using q j))
  refine ⟨(Matrix.of fun i k => t k (τ i)).det, (e₀.map_det _).trans_ne h, fun e o B _ b => ?_⟩
  have : LinearIndependent C fun k => (⟨_, b _ (m k)⟩ : B) := Fintype.linearIndependent_iff.2 fun σ q => congrFun (Matrix.eq_zero_of_mulVec_eq_zero ((e.map_det _).symm.trans_ne o) (funext fun i => by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun (congrArg Subtype.val q) (τ i)))
  simpa using this.fintype_card_le_finrank
section
variable {C E : Type} [Field C] [AddCommGroup E] [Module C E] {A A' B Z : Submodule C E} [FiniteDimensional C Z] (e : A ⊔ A' = Z)
include e
theorem finrank_add_finrank_inf_eq : finrank C Z + finrank C ↥(A ⊓ A') = finrank C A + finrank C A' := by
  have := finiteDimensional_of_le (le_sup_left.trans e.le)
  have := finiteDimensional_of_le (le_sup_right.trans e.le)
  rw [← e, finrank_sup_add_finrank_inf_eq]
theorem inf_eq_and_le_finrank_of_finrank_add_eq (l : B ≤ A) (l' : B ≤ A') {r r'} (a : finrank C A ≤ r) (a' : finrank C A' ≤ r') (h : finrank C Z + finrank C B = r + r') : A ⊓ A' = B ∧ r ≤ finrank C A ∧ r' ≤ finrank C A' := by
  have := finiteDimensional_of_le (inf_le_sup.trans e.le)
  have b := finrank_mono (le_inf l l')
  have := finrank_add_finrank_inf_eq e
  exact ⟨(eq_of_le_of_finrank_le (le_inf l l') (by omega)).symm, by omega, by omega⟩
end
section
variable {A C J : Type} [CommRing A] [Field C] {Z W W' : Submodule A (J → A)}
theorem exists_finrank_vs_le_vs (e₀ : A →+* C) (T : Submodule A (J → A)) [Module.Finite A T] : ∃ d, e₀ d ≠ 0 ∧ ∀ e : A →+* C, e d ≠ 0 → finrank C (vs e₀ T) ≤ finrank C (vs e T) := by
  have : Module.Finite C (span C ((e₀ ∘ ·) '' (T : Set (J → A)))) := finite_valueSpan e₀ T
  obtain ⟨d, a, b⟩ := exists_finrank_span_le_near_point e₀ (T : Set (J → A))
  exact ⟨d, a, fun e o => b e o (vs e T) (finite_valueSpan e T) fun _ m => comp_mem_valueSpan e m⟩
variable [IsNoetherianRing A]
theorem finite_of_le_of_comp_eq_zero {I : Type} [Finite I] (x : I → J) (h : ∀ s ∈ Z, s ∘ x = 0 → s = 0) : ∀ T ≤ Z, Module.Finite A T := fun T l =>
  .of_injective (LinearMap.funLeft A A x ∘ₗ T.subtype) ((injective_iff_map_eq_zero _).2 fun s o => Subtype.ext (h _ (l s.2) o))
theorem valueSpan_le_valueSpan_sup_of_no_pole [IsDomain A] [UniqueFactorizationMonoid A] [Module.Finite A Z] [Module.Finite A ↥(W ⊔ W')] (e g : A →+* C) (g1 : ∀ d, d ≠ 0 → g d ≠ 0) {ξ : J → A} {y} (y0 : e (ξ y) ≠ 0)
    (w1 : W ≤ Z) (w2 : ∀ a : A, ∀ s ∈ Z, a ≠ 0 → a • s ∈ W → s ∈ W) (w3 : ξ ∈ W) (y1 : W' ≤ Z) (y2 : ∀ a : A, ∀ s ∈ Z, a ≠ 0 → a • s ∈ W' → s ∈ W') (y3 : ξ ∈ W') (t : vs g (W ⊔ W') = vs g Z)
    (dz : ∀ f : A, f ≠ 0 → ∀ t ∈ Z, (∀ z, f ∣ t z) → ∃ u ∈ Z, f • u = t) (dv : ∀ f, Prime f → e f = 0 → ∀ w ∈ W, ∀ w' ∈ W', (∀ z, f ∣ w z + w' z) → ∀ z, f ∣ ξ y * w z - w y * ξ z) : vs e Z ≤ vs e (W ⊔ W') := by
  refine span_le.2 ?_
  rintro _ ⟨s, m, rfl⟩
  have P : (Ideal.span {(0 : A)}).IsPrime := by simpa using Ideal.isPrime_bot
  obtain ⟨d, d0, k⟩ := exists_smul_mem_of_le_of_finrank_le (sup_le w1 y1) (by
    obtain ⟨c, c0, r⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P Z (.inl rfl)
    obtain ⟨c', c1, r'⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P (W ⊔ W') (.inl rfl)
    rw [← r _ (g1 c (by simpa using c0)), ← r' _ (g1 c' (by simpa using c1)), t]) m
  obtain ⟨d, d0, c, c0, k⟩ := exists_map_ne_zero_of_prime_cancel e (P := fun d => ∃ c, e c ≠ 0 ∧ (d * c) • s ∈ W ⊔ W') (fun f q z d ⟨c, c0, k⟩ => by
    obtain ⟨w, m1, w', m2, k⟩ := mem_sup.1 k
    have a : ∀ z, w z + w' z = f * d * c * s z := congrFun k
    have b := dv f q z w m1 w' m2 fun z => ⟨_, (a z).trans (by rw [mul_assoc, mul_assoc])⟩
    have n1 := sub_mem (W.smul_mem (ξ y) m1) (W.smul_mem (w y) w3)
    have n2 := sub_mem (W'.smul_mem (ξ y) m2) (W'.smul_mem (w' y) y3)
    obtain ⟨u, u1, u2⟩ := dz f q.ne_zero _ (w1 n1) b
    obtain ⟨u', v1, v2⟩ := dz f q.ne_zero _ (y1 n2) fun z => by
      convert dvd_sub (dvd_mul_right f (ξ y * d * c * s z - d * c * s y * ξ z)) (b z) using 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ξ y * a z - ξ z * a y
    refine ⟨c * ξ y, by rw [map_mul]; exact mul_ne_zero c0 y0, mem_sup.2 ⟨_, add_mem (w2 f u u1 q.ne_zero (u2 ▸ n1)) (W.smul_mem (d * c * s y) w3), u', y2 f u' v1 q.ne_zero (v2 ▸ n2), funext fun z => mul_left_cancel₀ q.ne_zero ?_⟩⟩
    have a1 := congrFun u2 z
    have a2 := congrFun v2 z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 ⊢
    linear_combination a1 + a2 + ξ y * a z - ξ z * a y) d0 ⟨1, by simp, by simpa using k⟩
  refine (smul_mem_iff _ (mul_ne_zero d0 c0)).1 ?_
  convert comp_mem_valueSpan e k using 1
  ext; simp
end
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V]
def inverseCharacter₂ (ψ : Pt p V) : Pt p V := ⟨⟨fun y => ψ y⁻¹, by simp⟩, by simp [mul_comm]⟩
theorem finrank_coboundaries_eq_one₂ {ψ : Pt p V} (n : ψ ≠ 1) : finrank ℂ_[p] (TwistedCoboundaries ψ) = 1 := finrank_span_singleton fun o => n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun o y))
variable [TopologicalSpace V] [IsTopologicalGroup V]
theorem mem_ch_of_isOpen_le_ker {ψ : Pt p V} {O : Subgroup V} (o : IsOpen (O : Set V)) (h : O ≤ ψ.ker) : ψ ∈ FiniteOrderCharacters₂ p V := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  mem_of_superset ((o.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)) fun y m => show ψ y = ψ x by rw [← mul_inv_cancel_left x y, map_mul, show ψ (x⁻¹ * y) = 1 from h m, mul_one]
variable (v : HasFreeFiniteRankHomology p V)
include v
theorem th_comp_of_twisted_pullback {j : V → V} {ω : Pt p V → Pt p V} {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p V) (c : Continuous j) (h : ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y) (s : ∀ ψ : Pt p V, Continuous ψ → ∃ χ : Pt p V, Continuous χ ∧ ω χ = ψ) {R} (t : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (ω ψ) := by
  have := v.1
  obtain ⟨φ, m, ⟨ψ, -, a, n⟩, k⟩ := t
  obtain ⟨χ, b, rfl⟩ := s ψ a
  exact ⟨_, (boundedRingNoetherianFactorial_holds p V v).2.2.2.2.2 V j ω ζ z c h φ m, ⟨χ, trivial, b, n⟩, fun ψ _ a => k _ trivial (((a.comp c).mul z.continuous).congr fun y => (h ψ y).symm)⟩
theorem exists_generic_point_of_divisor {S : Set (Pt p V)} (a : IsPrimeDivisorOfDisc S) : ∃ (f : Br p V) (Φ : ContinuousCharacterPoint p V), RingHom.ker (vl Φ) = Ideal.span {f} ∧ S = Subtype.val '' {Ψ | vl Ψ f = 0} ∧ Φ.1 ∈ S ∧ (∀ g (Ψ : ContinuousCharacterPoint p V), Ψ.1 ∈ S → vl Ψ g ≠ 0 → vl Φ g ≠ 0) ∧ ∀ R, HoldsOffThinSubset S R → R Φ.1 := by
  obtain ⟨-, ⟨_, -⟩, gp, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p V v
  obtain ⟨f, q, rfl⟩ := (pd _).1 a
  obtain ⟨Φ, e⟩ := gp _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
  have m : Φ.1 ∈ Subtype.val '' {Ψ | vl Ψ f = 0} := ⟨Φ, e.ge (Ideal.mem_span_singleton_self f), rfl⟩
  have k : ∀ g (Ψ : ContinuousCharacterPoint p V), Ψ.1 ∈ Subtype.val '' {Ψ | vl Ψ f = 0} → vl Ψ g ≠ 0 → vl Φ g ≠ 0 := fun g Ψ o n z =>
    n (Ideal.mem_of_dvd (RingHom.ker (vl Ψ)) (Ideal.mem_span_singleton.1 (e.le z)) (Subtype.val_injective.mem_set_image.1 o :))
  exact ⟨f, Φ, e, rfl, m, k, fun R t => let ⟨g, ⟨Ψ, o, n⟩, h⟩ := Ti_iff_exists_nonvanishing_function.1 t; h Φ m (k g Ψ o n)⟩
theorem exists_point_ker_vl_eq_bot : ∃ Γ : ContinuousCharacterPoint p V, RingHom.ker (vl Γ) = Ideal.span {0} ∧ (∀ d, d ≠ 0 → vl Γ d ≠ 0) ∧ ∀ R, HoldsOffThinSet R → R Γ.1 := by
  obtain ⟨-, ⟨_, -⟩, gp, -⟩ := boundedRingNoetherianFactorial_holds p V v
  obtain ⟨Γ, e⟩ := gp ⊥ inferInstance
  exact ⟨Γ, e.trans (Ideal.span_singleton_eq_bot.2 rfl).symm, fun d n z => n (e.le z), (Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 e)).2.2⟩
omit v
theorem not_mem_finiteOrderCharacters_of_ker_principal : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∀ (Φ : ContinuousCharacterPoint p U) f, RingHom.ker (vl Φ) = Ideal.span {f} → Φ.1 ∉ FiniteOrderCharacters₂ p U := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U op Φ f e m
  obtain ⟨n, x, χ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U op
  have v := fv_holds₂ (ub_of_uv h2 u)
  have := v.1
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U v
  have z : inverseCharacter₂ Φ.1 ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (g := Φ.1) (f := Inv.inv) m continuous_inv
  choose c hc using fun y => exists_padicAlgCl_eq_of_mem_finite_range (IsLocallyConstant.range_finite z) (Set.mem_range_self y)
  have k : ∀ (Ψ : ContinuousCharacterPoint p U) y, vl Ψ (c y • uc p U y) = Ψ.1 y * inverseCharacter₂ Φ.1 y := fun Ψ y => show c y • Ψ.1 y = _ by rw [Algebra.smul_def, hc, mul_comm]
  let θ : U →* Br p U := ⟨⟨fun y => c y • uc p U y, boundedFunctionRing_ext fun Ψ => (k Ψ 1).trans (by simp)⟩, fun s t => boundedFunctionRing_ext fun Ψ => by rw [k, map_mul (vl Ψ), k, k, map_mul, map_mul, mul_mul_mul_comm]⟩
  have r := characterFamilyRegularity_of boundedRingNoetherianFactorial_holds p Q g a b G h1 h2 h3 h4 h5 U n x χ U u v θ id (.id _) _ z continuous_id continuous_id (fun _ => rfl) k
  have d : ∀ i, f ∣ (θ ∘ x - 1 : _ → Br p U) i := fun i => Ideal.mem_span_singleton.1 (e.le ((map_sub ..).trans (sub_eq_zero.2 ((k _ _).trans ((map_mul ..).symm.trans (by simp))))))
  generalize θ ∘ x - 1 = ξ at r d
  let i : Fin n := ⟨0, by have := u.2.1.1; omega⟩
  obtain ⟨s, hs⟩ := d (.inl i)
  obtain ⟨t, ht⟩ := d (.inr i)
  have r0 := r ∅ (.inl i) id 1
  have r1 := r {.inl i} (.inr i) (by simp) s
  simp only [Set.image_singleton, Ideal.mem_span_singleton, hs, ht, Set.image_empty, Ideal.span_empty, Ideal.mem_bot, one_mul, one_ne_zero] at r0 r1
  obtain ⟨q, hq⟩ := r1 ⟨t, by ring⟩
  have : f * q = 1 := mul_left_cancel₀ (right_ne_zero_of_mul r0) (by linear_combination -hq)
  simpa [show vl Φ f = 0 from e.ge (Ideal.mem_span_singleton_self f)] using congrArg (vl Φ) this
set_option maxHeartbeats 800000 in
theorem sup_eq_iff_not_mem_polar_divisors (ks : SaturatedFamilies₂) : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ (U : Subgroup Q) (M : Fa p U), IsOpen (U : Set Q) → sat M = M → sat (pp M) = pp M → HoldsOffThinSet (fun ψ => M ψ ⊓ pp M ψ = TwistedCoboundaries ψ) →
    HasFreeFiniteRankHomology p U ∧ ∃ W W', ∀ Ψ : ContinuousCharacterPoint p U, (M Ψ.1 = vs (vl Ψ) W ∧ pp M Ψ.1 = vs (vl Ψ) W' ∧ M Ψ.1 ⊔ pp M Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1 ∧ FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles Ψ.1)) ∧ (Ψ.1 ≠ 1 → (ContinuousTwistedCocycles Ψ.1 ≤ M Ψ.1 ⊔ pp M Ψ.1 ↔ ∀ S ∈ ProjectorPolarDivisors M, Ψ.1 ∉ S) ∧
      (ContinuousTwistedCocycles Ψ.1 ≤ M Ψ.1 ⊔ pp M Ψ.1 → M Ψ.1 ⊓ pp M Ψ.1 = TwistedCoboundaries Ψ.1 ∧ ∀ Φ : ContinuousCharacterPoint p U, finrank ℂ_[p] (M Φ.1) ≤ finrank ℂ_[p] (M Ψ.1) ∧ finrank ℂ_[p] (pp M Φ.1) ≤ finrank ℂ_[p] (pp M Ψ.1))) := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U M op sM sP tv
  obtain ⟨n, x, χ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U op
  have ub := ub_of_uv h2 u
  have v := fv_holds₂ ub
  refine ⟨v, ?_⟩
  obtain ⟨_, ⟨_, _⟩, gp, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p U v
  obtain ⟨z1, -, z2⟩ := sectionsFoxVectorsFibres_holds p Q g a b G h1 h2 h3 h4 h5 U n x χ U u v (uc p U) ⟨id, 1, continuous_id, .const 1, fun _ _ => (mul_one _).symm⟩
  replace z2 := fun Ψ => z2 Ψ Ψ.1 (MonoidHom.ext fun _ => rfl)
  have bl : ∀ {N : Fa p U}, sat N = N → ∀ ψ, TwistedCoboundaries ψ ≤ N ψ := fun r χ => r ▸ le_sup_left
  replace ks := fun (N : Fa p U) (h : ∀ ψ, TwistedCoboundaries ψ ≤ N ψ) => ks p Q g a b G h1 h2 h3 h4 h5 U (uc p U) N op (fun _ _ => rfl) fun ψ _ => h ψ
  obtain ⟨-, ⟨W, w1, w2, w3, w4, -⟩, -, k1⟩ := ks M (bl sM)
  obtain ⟨-, ⟨W', y1, y2, y3, y4, -⟩, -⟩ := ks _ (bl sP)
  obtain ⟨-, k1, k2⟩ := k1 _ sM sP
  have sN := (ks (M ⊔ pp M) fun ψ => (bl sM ψ).trans le_sup_left).1
  have k3 := ((ks _ (bl sN)).2.2.2 _ sN sN).2.2
  rw [sM] at w4
  rw [sP] at y4
  replace w4 : ∀ Ψ : ContinuousCharacterPoint p U, M Ψ.1 = vs (vl Ψ) W := w4
  replace y4 : ∀ Ψ : ContinuousCharacterPoint p U, pp M Ψ.1 = vs (vl Ψ) W' := y4
  obtain ⟨Γ, g0, g1, g2⟩ := exists_point_ker_vl_eq_bot v
  have Γ1 : Γ.1 ≠ 1 := fun o => not_mem_finiteOrderCharacters_of_ker_principal p Q g a b G h1 h2 h3 h4 h5 U op Γ _ g0 (o ▸ .const 1)
  have fd : ∀ ψ : Pt p U, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := let ⟨_, _, _, _, x, _, _, _, d⟩ := v; i1_fd x d
  have su : ∀ Ψ, M Ψ.1 ⊔ pp M Ψ.1 = vs (vl Ψ) (W ⊔ W') := fun Ψ => by rw [valueSpan_sup, w4 Ψ, y4 Ψ]
  have le : ∀ Ψ : ContinuousCharacterPoint p U, M Ψ.1 ⊔ pp M Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1 := fun Ψ => (su Ψ).trans_le (span_le.2 fun _ ⟨s, m, e⟩ => e ▸ (z2 Ψ).1 s (sup_le w1 y1 m))
  have ij : ∀ s ∈ CocycleSectionsAlongFamily (uc p U), s ∘ x = 0 → s = 0 := fun s m o => funext fun y => boundedFunctionRing_ext fun Ψ =>
    (congrFun (cocycle_eq_zero_of_comp_eq_zero ub _ ((z2 Ψ).1 s m) (funext fun i => (congrArg (vl Ψ) (congrFun o i)).trans (map_zero _))) y).trans (map_zero _).symm
  have fi := finite_of_le_of_comp_eq_zero x ij
  have := fi _ le_rfl
  have := fi W w1
  have := fi W' y1
  have := fi _ (sup_le w1 y1)
  have sc := fun (T : Submodule (Br p U) (U → Br p U)) [Module.Finite (Br p U) T] Ψ => exists_finrank_vs_le_vs (vl Ψ) T
  have mx : ∀ (T : Submodule (Br p U) (U → Br p U)) [Module.Finite (Br p U) T] Ψ, finrank ℂ_[p] (vs (vl Ψ) T) ≤ finrank ℂ_[p] (vs (vl Γ) T) := fun T _ Ψ =>
    (sc T Ψ).elim fun d h => h.2 _ (g1 d (Br_ne_zero_iff_exists_value_ne_zero.2 ⟨Ψ, h.1⟩))
  have tΓ : ContinuousTwistedCocycles Γ.1 ≤ M Γ.1 ⊔ pp M Γ.1 := by
    rw [← (g2 _ k1).2.1, ← k3, ((z2 Γ).2.1 Γ1).1]
    refine span_le.2 fun _ ⟨s, m, e⟩ => mem_sup_right (subset_span ?_)
    choose φ f1 f2 using fun y => exists_boundedFunction_eq_value (s y)
    have f3 : ∀ χ : Pt p U, Continuous χ → (fun y => φ y χ) ∈ ContinuousTwistedCocycles χ := fun χ c => (funext fun y => f2 y ⟨χ, c⟩ : (fun y => φ y χ) = _) ▸ (z2 ⟨χ, c⟩).1 s m
    refine ⟨fun χ y => φ y χ, f1, f3, holdsOffThinSubset_mono (th_comp_of_twisted_pullback v (ω := inverseCharacter₂) (ζ := 1) (.const 1) continuous_inv (fun _ _ => (mul_one _).symm) (fun ψ c => ⟨inverseCharacter₂ ψ, c.comp continuous_inv, MonoidHom.ext fun y => congrArg ψ (inv_inv y)⟩) tv)
      fun ψ _ c t => (mem_iInf _).2 fun ω => (mem_iInf _).2 fun o => subset_span ⟨f3 ψ c, fun w m ω' o' => ?_⟩, e.symm.trans (funext fun y => (f2 y Γ).symm)⟩
    have i : ∀ {ω : Pt p U}, ω * ψ = 1 → ω = inverseCharacter₂ ψ := fun {ω} o => MonoidHom.ext fun y => by
      rw [← mul_one (ω y), ← map_one ψ, ← mul_inv_cancel y, map_mul, ← mul_assoc, show ω y * ψ y = 1 from DFunLike.congr_fun o y, one_mul]; rfl
    rw [← i o'] at t
    rw [i o, ← i o'] at m
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 (t.le ⟨k2.le _ (annihilatorFamily_anti (sP.ge.trans (i1_sat fun _ _ _ => mem_sup_right)) _ m), annihilatorFamily_anti (sM.ge.trans (i1_sat fun _ _ _ => mem_sup_left)) _ m⟩)
    obtain ⟨c1, c2⟩ := mem_Zc_iff_continuous_cocycle.1 (f3 ψ c)
    refine ⟨fun y => -r * φ y ψ, continuous_const.mul c1, fun s t => ?_⟩
    have := show ω' s * ψ s = 1 from DFunLike.congr_fun o' s
    simp only [c2, Pi.smul_apply, smul_eq_mul]
    ring
  have m1 : ∀ Φ : ContinuousCharacterPoint p U, finrank ℂ_[p] (M Φ.1) ≤ finrank ℂ_[p] (M Γ.1) := fun Φ => by rw [w4 Φ, w4 Γ]; exact mx W Φ
  have m2 : ∀ Φ : ContinuousCharacterPoint p U, finrank ℂ_[p] (pp M Φ.1) ≤ finrank ℂ_[p] (pp M Γ.1) := fun Φ => by rw [y4 Φ, y4 Γ]; exact mx W' Φ
  have dm := finrank_add_finrank_inf_eq ((le Γ).antisymm tΓ)
  have tg : M Γ.1 ⊓ pp M Γ.1 = TwistedCoboundaries Γ.1 := (g2 _ tv :)
  rw [tg, finrank_coboundaries_eq_one₂ Γ1, ((z2 Γ).2.1 Γ1).2] at dm
  have tr : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 ≠ 1 → ContinuousTwistedCocycles Ψ.1 ≤ M Ψ.1 ⊔ pp M Ψ.1 → M Ψ.1 ⊓ pp M Ψ.1 = TwistedCoboundaries Ψ.1 ∧ ∀ Φ : ContinuousCharacterPoint p U, finrank ℂ_[p] (M Φ.1) ≤ finrank ℂ_[p] (M Ψ.1) ∧ finrank ℂ_[p] (pp M Φ.1) ≤ finrank ℂ_[p] (pp M Ψ.1) := fun Ψ o t => by
    obtain ⟨a, b, c⟩ := inf_eq_and_le_finrank_of_finrank_add_eq ((le Ψ).antisymm t) (bl sM Ψ.1) (bl sP Ψ.1) (m1 Ψ) (m2 Ψ) (by rw [finrank_coboundaries_eq_one₂ o, ((z2 Ψ).2.1 o).2, dm])
    exact ⟨a, fun Φ => ⟨(m1 Φ).trans b, (m2 Φ).trans c⟩⟩
  refine ⟨W, W', fun Ψ => ⟨⟨w4 Ψ, y4 Ψ, le Ψ, fd _⟩, fun o => ⟨⟨fun t S s m => ?_, fun h => ?_⟩, tr Ψ o⟩⟩⟩
  · obtain ⟨f, Φ, e, -, -, k, l⟩ := exists_generic_point_of_divisor v s.1
    have Φ1 : Φ.1 ≠ 1 := fun o => not_mem_finiteOrderCharacters_of_ker_principal p Q g a b G h1 h2 h3 h4 h5 U op Φ _ e (o ▸ .const 1)
    obtain ⟨d, d0, r⟩ := sc (W ⊔ W') Ψ
    refine l _ s.2 (tr Φ Φ1 (eq_of_le_of_finrank_le (le Φ) ?_).ge).1
    rw [((z2 Φ).2.1 Φ1).2, ← ((z2 Ψ).2.1 o).2, ← (le Ψ).antisymm t, su Ψ, su Φ]
    exact r _ (k d Ψ m d0)
  obtain ⟨y, y0⟩ : ∃ y, vl Ψ ((⇑(uc p U) - 1 : U → Br p U) y) ≠ 0 := not_forall.1 fun k => o (MonoidHom.ext fun y => sub_eq_zero.1 (k y))
  rw [((z2 Ψ).2.1 o).1, su Ψ]
  refine valueSpan_le_valueSpan_sup_of_no_pole (vl Ψ) (vl Γ) g1 y0 w1 w2 w3 y1 y2 y3 (by rw [← su Γ, (le Γ).antisymm tΓ, ((z2 Γ).2.1 Γ1).1]; rfl) (fun f f0 t m d => ?_) fun f q z w m w' m' e i => by_contra fun nd => ?_
  · choose r hr using d
    obtain ⟨u, u1, u2⟩ := (z1 (r ∘ x)).1 (mul_left_cancel₀ f0 (by
      rw [mul_zero, ← (z1 _).2 ⟨_, m, rfl⟩]
      simp only [SurfaceGroupOuterActions.mu, Function.comp_apply, hr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring))
    exact ⟨u, u1, sub_eq_zero.1 (ij _ (sub_mem (smul_mem _ f u1) m) (funext fun i => sub_eq_zero.2 ((congrArg (f * ·) (congrFun u2 i)).trans (hr _).symm)))⟩
  obtain ⟨Φ, k⟩ := gp _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
  refine h _ ⟨(pd _).2 ⟨f, q, rfl⟩, Ti_iff_exists_nonvanishing_function.2 ⟨_, ⟨Φ, ⟨Φ, k.ge (Ideal.mem_span_singleton_self f), rfl⟩, fun o => nd (Ideal.mem_span_singleton.1 (k.le o))⟩, fun Θ t1 t2 t3 => t2 ?_⟩⟩ ⟨Ψ, z, rfl⟩
  have t1 : f ∈ RingHom.ker (vl Θ) := (Subtype.val_injective.mem_set_image.1 t1 :)
  have ng : vl Θ ∘ w = -(vl Θ ∘ w') := funext fun z => eq_neg_of_add_eq_zero_left ((map_add ..).symm.trans (Ideal.mem_of_dvd _ (e z) t1))
  obtain ⟨r, o⟩ := mem_span_singleton.1 (t3.le ⟨(w4 Θ).ge (comp_mem_valueSpan _ m), ng ▸ neg_mem ((y4 Θ).ge (comp_mem_valueSpan _ m'))⟩)
  have o : ∀ z, vl Θ (w z) = r * vl Θ ((⇑(uc p U) - 1 : U → Br p U) z) := fun z => (congrFun o z).symm
  rw [map_sub, map_mul, map_mul, o, o]
  ring
end ProPGrothendieck.VirtuallySolubleAction
