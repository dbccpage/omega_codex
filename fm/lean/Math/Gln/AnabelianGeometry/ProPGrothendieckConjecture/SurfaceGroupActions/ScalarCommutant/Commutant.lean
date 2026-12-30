import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.TwoCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.CommutantAlgebra

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type} {V : Subgroup X.Q} {M : OnePunctureFrame X} {o : Fin M.C.g}
def extendSeriesFamilyByZero (c : V → PS p σ) : X.Q → PS p σ := fun q I => ex V (c · I) q
theorem extendSeriesFamilyByZero_spec (c : V → PS p σ) : (∀ v : V, extendSeriesFamilyByZero c v = c v) ∧ ∀ x ∉ V, extendSeriesFamilyByZero c x = 0 := ⟨fun v => funext fun _ => extend_apply_coe_subgroup _ v, fun _ m => funext fun _ => dif_neg m⟩
theorem word_matrix_mulVec_char_sub_one_eq_zero (an : LogarithmConvergenceBounds₂) [Fintype σ] {y : σ → V} {ch : V →* PS p σ} {c} (u : IsUniversalCharacterData y ch c) (e : ∀ v, ch v 0 = 1) : extendSeriesFamilyByZero ch ∈ seriesValuedFunctionSpace X σ ∧ (∀ k, extendSeriesFamilyByZero (c k) ∈ seriesValuedFunctionSpace X σ) ∧
    (∀ x ∈ V, ∀ z ∈ V, extendSeriesFamilyByZero ch (x * z) = extendSeriesFamilyByZero ch x * extendSeriesFamilyByZero ch z ∧ ∀ k, extendSeriesFamilyByZero (c k) (x * z) = extendSeriesFamilyByZero (c k) x + extendSeriesFamilyByZero ch x * extendSeriesFamilyByZero (c k) z) ∧
    ∀ w (_ : IsBoundedBiderivation (ev w)), (∀ f, IsZeroExtendedHom V f → ev w f = 0) → mt y c (ev w) *ᵥ (fun l => ch (y l) - 1) = 0 := by
  have o := u.1
  have m : ∀ x ∈ V, ∀ z ∈ V, extendSeriesFamilyByZero ch (x * z) = extendSeriesFamilyByZero ch x * extendSeriesFamilyByZero ch z ∧ ∀ k, extendSeriesFamilyByZero (c k) (x * z) = extendSeriesFamilyByZero (c k) x + extendSeriesFamilyByZero ch x * extendSeriesFamilyByZero (c k) z := fun x a z b => by
    lift x to V using a
    lift z to V using b
    simp only [← V.coe_mul, (extendSeriesFamilyByZero_spec _).1, map_mul, (u.2.2.2.2.2 _).1, true_and, implies_true]
  have t := coeffDegreeBelow_succ_of_invariant o (H := 1) (σ := σ) (fun _ _ _ => rfl) 0
  have a : extendSeriesFamilyByZero ch ∈ seriesValuedFunctionSpace X σ := (coeffDegreeBelow_succ_of_cocycle (F := extendSeriesFamilyByZero ch) (χ := extendSeriesFamilyByZero ch) (a := 0) (a' := 0) (fun I => continuous_extend_of_isOpen o (u.2.2.2.1 I).1) t t fun x b => ⟨(extend_apply_coe_subgroup _ ⟨x, b⟩).trans (e _), fun z => by
    by_cases d : z ∈ V
    · simp [(m x b z d).1]
    · simp [(extendSeriesFamilyByZero_spec _).2 z d, (extendSeriesFamilyByZero_spec _).2 (x * z) (by rwa [V.mul_mem_cancel_left b])]⟩).mem an o
  have b (k) : extendSeriesFamilyByZero (c k) ∈ seriesValuedFunctionSpace X σ := fun I => let ⟨_, δ, d, s⟩ := u.exists_An_cocycle_coeff_growth 2⁻¹ (by norm_num) (by norm_num); ⟨_, δ, d, s k I⟩
  have o1 : extendSeriesFamilyByZero ch 1 = 1 := ((extendSeriesFamilyByZero_spec _).1 1).trans ch.map_one
  refine ⟨a, b, m, fun w g h => funext fun l => ?_⟩
  have k := sub_mem (character_mem_operatorKernelSubmodule an g o h (continuous_of_mem_seriesValuedFunctionSpace a) (extendSeriesFamilyByZero_spec _).2 (fun x a z b => (m x a z b).1) o1 ⟨a 0, (g.2.2.1 _ (a 0)).2.2.1 (by
    convert (indicator_isLocallyConstant_and_degreeBelow_one o).1 with x
    by_cases d : x ∈ V <;> simp [ctI, extendSeriesFamilyByZero, ex, d, e])⟩) (show 1 ∈ _ from fun I => ⟨t.mem an o I, (g.2.2.1 _ (t.mem an o I)).2.2.1 (.const _)⟩)
  refine (coeffwise_operator_eq_sum_mul_of_eqOn an g (ev_ev an w) o _ b (fun I => (k I).1) (fun v d => sub_eq_zero.1 ?_) _ (y l).2).symm.trans (funext fun I => congrFun (k I).2 _)
  refine (ctG_range_of_Fz o u.2.1).c (F := fun v => extendSeriesFamilyByZero ch v - 1 - ∑ k, extendSeriesFamilyByZero (c k) v * (ch (y k) - 1)) (((continuous_of_mem_seriesValuedFunctionSpace a).sub continuous_const).sub (continuous_finsetSum _ fun k _ => (continuous_of_mem_seriesValuedFunctionSpace (b k)).mul continuous_const)) o1 (fun x a z b => ?_) ?_ v d
  · simp only [m x a z b, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  · rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, (u.2.2.2.2.2 _).2]
theorem exists_injective_rootsOfUnity_mul_eq_succ {ε : rootsOfUnity p ℂ_[p]} (h : ε ≠ 1) : ∃ ζ : ZMod p → rootsOfUnity p ℂ_[p], ζ.Injective ∧ ∀ j, ε * ζ j = ζ (j + 1) := by
  have e := orderOf_eq_prime (p := p) (Subtype.ext ((mem_rootsOfUnity _ _).1 ε.2)) h
  refine ⟨fun j => ε ^ j.val, fun i j a => ?_, fun j => ?_⟩
  · simpa only [pow_eq_pow_iff_modEq, e, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] using a
  · simp only [← pow_succ', pow_eq_pow_iff_modEq, e, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_succ]
theorem coeff_zero_and_coeff_one_mul {U : Type} [CommRing U] (a b : PowerSeries U) : (a * b).coeff 0 = a.coeff 0 * b.coeff 0 ∧ (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
set_option maxHeartbeats 400000 in
theorem commutant_of_AN_K0_RP_UC_RC_CB : LogarithmConvergenceBounds₂ → K0 → FamiliesFromGenerators₂ → UniversalCharacterExists₂ → CommutantIndependentOfCentre → FirstOrderTiedBlocks → CharacterLineNonsplitStatement := by
  intro an k0 _ _ rc cb p _ X M o L V ε l h z ir ni e1 sp σ _ y ch' c' u'
  obtain _ | _ := subsingleton_or_nontrivial σ
  · exact fun Z _ _ => ⟨1, 0, one_ne_zero, fun k l m => by rw [Subsingleton.elim k l]⟩
  have O := u'.1
  have := OpenImageReduction.compactSpace_open_subgroup O
  obtain ⟨ch, c, u1, u2, u3⟩ := unipotent_step_of_familiesFromGenerators familiesFromGenerators_holds p V σ y (isFreeProPOn_open_subgroup X V O).1 u'.2.1
  have e0 (v) := ((u2 0).2 v).2
  have u : IsUniversalCharacterData y ch c := ⟨O, u'.2.1, fun k => by rw [e0, u1, map_one], fun I => ⟨(u2 I).1, fun k => ((u3 k).2.1 I).1⟩, by simp only [e0]; exact .const _,
    fun k => ⟨(u3 k).1, fun l => by simp [(u3 k).2.2, eq_comm]⟩⟩
  refine rc p X σ V y ch ch' c c' u u' fun Z z1 z2 => ?_
  obtain ⟨ζ, i, s⟩ := exists_injective_rootsOfUnity_mul_eq_succ e1
  simp only [CharacterLine.CocycleExtensionSplits₂, not_forall] at sp
  choose d d1 d2 using sp
  have g := (k0 p X).2.2.1
  have kl := fun w : L.W => L.word_kills_hom_and_mem_operatorKernel h z an i w.2 (g w)
  obtain ⟨a1, a2, a3, a4⟩ := word_matrix_mulVec_char_sub_one_eq_zero an u e0
  have gy := ctG_range_of_Fz O u.2.1
  obtain ⟨φ, f1, f2⟩ := exists_substitution_coeff_eq_finite_sum (fun k => .C (L.ch 1 (y k)) * (1 + .C (C (L.c ε l (y k) 0)) * .X) - 1) fun k => by
    refine (show ∀ f : PS p Unit, constantCoeff f = 0 → f 0 = 0 from fun _ => id) _ ?_
    simp [show constantCoeff (L.ch 1 (y k)) = 1 from L.rootOfUnity_character_one (y k)]
  replace f1 : ∀ k, φ (ch (y k)) = _ := fun k => by rw [u1, map_add, f1, map_one, add_sub_cancel]
  have b (n F) (a : F ∈ seriesValuedFunctionSpace X σ) := map_mem_and_commutes_coeffwise_operator (φ := fun f => (φ f).coeff n) (f2 n) a
  have := fun n => continuous_of_mem_seriesValuedFunctionSpace (b n _ a1).1
  have cs (n) (r : σ → PS p Unit) := continuous_finsetSum Finset.univ fun k _ => (continuous_of_mem_seriesValuedFunctionSpace (b n _ (a2 k)).1).mul (continuous_const (y := r k))
  have := L.continuous_rootOfUnity_seriesCharacter
  have : Continuous fun x => (C (L.c ε l x 0) : PS p Unit) := WithPiTopology.continuous_C.comp ((L.con ε 0).2 l)
  have o1 : extendSeriesFamilyByZero ch 1 = 1 := ((extendSeriesFamilyByZero_spec _).1 1).trans ch.map_one
  have q (x) (a : x ∈ V) (y) : L.c ε l (x * y) 0 = L.c ε l x 0 + L.c ε l y 0 := by simpa only [CharacterLine.twistedCocycleFamily, L.rootOfUnity_character_trivial_on_subgroup h z _ x a, one_mul] using (L.twistedCocycleFamily_cocycle (fun _ => ε) (some (0, l))).2 x y
  have p0 (v) (m : v ∈ V) : (φ (extendSeriesFamilyByZero ch v)).coeff 0 = L.ch 1 v := sub_eq_zero.1 (gy.z (F := fun v => (φ (extendSeriesFamilyByZero ch v)).coeff 0 - L.ch 1 v) (α := L.ch 1) (β := fun v => (φ (extendSeriesFamilyByZero ch v)).coeff 0)
    (by fun_prop) (by simp [o1]) (fun x a y b => by simp only [a3 x a y b, map_mul, coeff_zero_and_coeff_one_mul]; ring) (by rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, f1]) v m)
  have p1 (v) (m : v ∈ V) : (φ (extendSeriesFamilyByZero ch v)).coeff 1 = C (L.c ε l v 0) * L.ch 1 v := sub_eq_zero.1 (gy.z (F := fun v => (φ (extendSeriesFamilyByZero ch v)).coeff 1 - C (L.c ε l v 0) * L.ch 1 v) (α := L.ch 1) (β := L.ch 1)
    (by fun_prop) (by simp [o1, PowerSeries.coeff_one, show L.c ε l 1 0 = 0 by simpa using q 1 V.one_mem 1]) (fun x a y b => by simp only [a3 x a y b, map_mul, coeff_zero_and_coeff_one_mul, p0 _ a, p0 _ b, q x a, map_add]; ring)
    (by rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, f1, PowerSeries.coeff_one, mul_comm]) v m)
  have r0 (η k v) (m : v ∈ V) : L.c η k v = ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 0 * L.c η k (y j) := sub_eq_zero.1 (gy.c (F := fun v => L.c η k v - ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 0 * L.c η k (y j)) (β := L.ch 1)
    ((L.continuous_line_cocycle η k).sub (cs _ _)) (map_one _) (fun x a y b => by simp only [a3 x a y b, map_mul, coeff_zero_and_coeff_one_mul, p0 _ a, map_add, L.cocycleIdentity₂, L.line_character_eq_one_root_of_mem h z η x a, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring)
    (by rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, (u3 _).2.2, apply_ite φ, apply_ite (PowerSeries.constantCoeff)]) v m)
  have tw := fun η => L.two_character_sum_eq_mul_character_sub_one h z an (d1 η)
  have r1 (η k v) (m : v ∈ V) : d η k v = ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 1 * L.c η k (y j) + ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 0 * d η k (y j) := sub_eq_zero.1 (gy.c
    (F := fun v => d η k v - (∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 1 * L.c η k (y j) + ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 0 * d η k (y j))) (β := L.ch 1)
    ((continuous_of_mem_seriesValuedFunctionSpace ((tw η).1 k)).sub ((cs _ _).add (cs _ _))) (map_one _) (fun x a y b => by
      simp only [a3 x a y b, map_mul, coeff_zero_and_coeff_one_mul, p0 _ a, p1 _ a, map_add, (d1 η k).2.2, L.line_character_eq_one_root_of_mem h z η x a, L.line_character_eq_one_root_of_mem h z (ε * η) x a, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← r0 η k y b, smul_eq_C_mul]; ring)
    (by rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, (u3 _).2.2, apply_ite φ, apply_ite (PowerSeries.constantCoeff), apply_ite (PowerSeries.coeff 1), PowerSeries.coeff_one]) v m)
  let G : Option (ZMod p × M.J o) → X.Q → PS p Unit := fun j => j.elim (L.ch 1 · - 1) fun j => L.c (ζ j.1) j.2
  have G1 (j x y) : G j (x * y) = G j x + j.elim (L.ch 1) (fun j => (L.ch ∘ ζ) j.1) x * G j y := by
    cases j
    · simp only [G, Option.elim, map_mul]; ring
    · exact L.cocycleIdentity₂ ..
  have := NoZeroDivisors.to_isDomain (PS p σ)
  have := NoZeroDivisors.to_isDomain (PS p Unit)
  refine (exists_smul_sub_scalar_row_symm cb p φ (fun l => ch (y l) - 1) (fun w : L.W => mt y c (ev w)) (fun w => a4 w (g w) (kl w).1) (of fun m j => G j (y m))
    (of fun m j => j.elim (C (L.c ε l (y m) 0) * L.ch 1 (y m)) fun j => d (ζ j.1) j.2 (y m)) (fun m => by simp [G, f1, PowerSeries.coeff_one, mul_comm]) (fun x a => ?_) ?_
    (fun j => L.ch (ζ j) (M.z (.inl o)) - 1) (fun j => L.line_character_generator_sub_one_ne_zero _) (fun j w => L.A (ζ j) w)
    (fun j w => of fun m k => (L.ch (ζ j) (M.z (.inl o)) - 1) * cf (ev w) (d (ζ j) k) (M.z m) - L.c ε l (M.z m) 0 • cf (ev w) (L.c (ζ j) k) (M.z (.inl o))) (fun w j k => ?_)
    (fun j k Z a => (schur_intertwiner_eq_scalar L ir ni _ _ Z fun w m => a ⟨w, m⟩).imp fun s a => ⟨a.1, fun n => a.2 (i.ne n.symm)⟩) (fun j t S n => ?_) Z (fun k m => z1 k m m) fun w => z2 w (kl w).1).elim
    fun t ⟨t', t0, a⟩ => (u.exists_Bo_sub_scalar_of_smul t0 a).elim fun t a => ⟨1, t, one_ne_zero, by rwa [one_smul]⟩
  · refine eq_zero_of_sum_mul_eq_zero_on_subgroup₂ h z (L.ch ∘ ζ) (L.ch 1) (Function.Injective.comp (.of_comp (f := constantCoeff.toMonoidHom.comp) L.root_character_injective) i) G G1
      (fun k => by simp [G, L.val, k.2, -Function.comp_apply, Function.comp_def L.ch]) (fun n => L.twistedCocycleFamily_none_pow_ne_zero ζ ((congrArg (coeff _) (sub_eq_zero.1 n)).trans ((coeff_one _).trans (by simp)))) x
      (gy.c (β := L.ch 1) (continuous_finsetSum _ fun j _ => continuous_const.mul (by cases j; exacts [(L.continuous_rootOfUnity_seriesCharacter 1).sub continuous_const, L.continuous_line_cocycle _ _])) (map_one _) (fun v m w _ => ?_) ?_)
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [G1, show j.elim (L.ch 1) (fun j => (L.ch ∘ ζ) j.1) v = L.ch 1 v by cases j; exacts [rfl, L.line_character_eq_one_root_of_mem h z _ v m]]; ring
    · rintro _ ⟨k, rfl⟩; simpa only [mulVec, dotProduct, of_apply, mul_comm, Pi.zero_apply] using congrFun a k
  · rw [← Module.finrank_fintype_fun_eq_card ℂ_[p], ← Module.finrank_fintype_fun_eq_card ℂ_[p]]
    refine LinearMap.finrank_le_finrank_of_surjective (f := (of fun j k => L.twistedCocycleFamily ζ j (y k)).vecMulLinear) fun r => ?_
    obtain ⟨x, a⟩ := L.exists_eq_sum_twistedCocycleFamily h z i (f := fun v => ∑ k, r k * constantCoeff (extendSeriesFamilyByZero (c k) v)) (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply 0).comp (continuous_of_mem_seriesValuedFunctionSpace (a2 k)))) fun x a y b => by
      simp [a3 x a y b, show constantCoeff (extendSeriesFamilyByZero ch x) = 1 from (extend_apply_coe_subgroup (ch · 0) ⟨x, a⟩).trans (e0 _), mul_add, Finset.sum_add_distrib]
    exact ⟨x, funext fun k => (a _ (y k).2).symm.trans (by simp [(extendSeriesFamilyByZero_spec _).1, (u3 _).2.2, apply_ite constantCoeff])⟩
  · obtain ⟨β, β', a⟩ := (tw (ζ j)).2 w (g w) (kl w).2 k
    refine ⟨β, β', fun m => ?_⟩
    have E : EvOp (ev w.1) := ev_ev (X := X) an w.1
    have n' (k) : mt y c (ev w) m k = cf (ev w) (extendSeriesFamilyByZero (c k)) (y m) := rfl
    have n (n k) := (b n _ (a2 k)).2 _ E (y m)
    have n0 := coeffwise_operator_eq_sum_mul_of_eqOn an (g w.1) E O _ (fun k => (b 0 _ (a2 k)).1) (((L.coeffDegreeBelow_two_character_and_cocycle h z (ζ j)).2 k).mem an O) (r0 _ k) _ (y m).2
    have n1 := coeffwise_operator_eq_sum_mul_of_eqOn an (g w.1) E O (F := Sum.elim (fun k q => (φ (extendSeriesFamilyByZero (c k) q)).coeff 1) fun k q => (φ (extendSeriesFamilyByZero (c k) q)).coeff 0) (Sum.elim (fun m => L.c (ζ j) k (y m)) fun m => d (ζ j) k (y m))
      (by rintro (k | k) <;> exact (b _ _ (a2 k)).1) ((tw (ζ j)).1 k) (by simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using r1 _ k) _ (y m).2
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at n1
    simpa only [n', n, of_apply, G, Option.elim, Finset.sum_add_distrib, ← n0, ← n1, s, L.line_character_eq_one_root_of_mem h z (ζ _) _ (y m).2] using a (y m)
  · by_contra! a
    exact d2 (ζ j) ⟨t, S, n, fun w m k k' _ => by rw [s, ← a ⟨w, m⟩]; rfl⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
