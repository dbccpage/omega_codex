import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LeadingTerms.CentraliserIndependence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LeadingTerms.CentraliserAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.LinearSystemDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Commutant.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.M (s3O s3_X mk_cl cf)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X Y : Fr p} {V : Subgroup X.Q}
theorem twisted_cocycle_loop_relation {R : Type} [CommRing R] (M : OnePunctureMarking X) (o : Fin M.C.g) (χ : X.Q →* R) {F m H : X.Q → R} (hb : χ (M.z (.inr o)) = 1) (e : ∀ x y, F (x * y) = F x + χ x * F y + m x * H y) : χ M.x = 1 ∧
    F M.x + m (M.z (.inr o)) * H (M.z (.inl o)) + m M.x * H (M.z (.inr o) * M.z (.inl o)) = (χ (M.z (.inl o)) - 1) * F (M.z (.inr o)) + m (M.z (.inl o)) * H (M.z (.inr o)) := by
  have r : M.x = M.z (.inl o) * M.z (.inr o) * (M.z (.inl o))⁻¹ * (M.z (.inr o))⁻¹ := by
    obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact M.lop.1.trans (by simp [rel])
  generalize M.x = x, M.z (.inl o) = a, M.z (.inr o) = b at *
  have c : χ x = 1 := by rw [r, map_mul, map_mul, map_mul, mul_right_comm (χ a), ← map_mul, mul_assoc, ← map_mul]; simp
  have := e x (b * a)
  rw [show x * (b * a) = a * b by rw [r]; group, e, e, c, hb] at this
  exact ⟨c, by linear_combination -this⟩
theorem LineCharacters.coefficient_difference_eq_mul {M : OnePunctureMarking X} {o : Fin M.C.g} (L : LineCharacters M o) (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V) (an : LogarithmConvergenceBounds₂) (hx : ∀ (w : WordCombination X) f, HasGeometricDecay f → ev w f M.x = 0) {ε ζ} (l : M.J o) (hl : l = ⟨.inr o, Sum.inr_ne_inl⟩)
    {d : X.Q → PS p Unit} (a : d ∈ seriesValuedFunctionSpace X Unit) (s : ∀ x y, d (x * y) = d x + L.ch (ε * ζ) x * d y + L.c ε l x 0 • (L.ch ζ x * L.c ζ l y)) (w) (g : IsBoundedBiderivation (ev w))
    (t : ∀ η, ⇑(L.ch η) ∈ evR X Unit (operatorKernelSubmodule g) ∧ ∀ k, (L.c η k · 0) ∈ operatorKernelSubmodule g) : L.cocycleCoeffMatrix ζ w l l = 0 ∧ (L.ch (ε * ζ) (M.z (.inl o)) - 1) *
      ((L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) d (M.z l) - L.c ε l (M.z l) 0 • cf (ev w) (L.c ζ l) (M.z (.inl o))) = C (1 - ε.1 : ℂ_[p]) * L.α ζ w := by
  have c := ((L.character_and_cocycle_order_two h z ζ).2 l).mem an h.2.2.1
  have e1 := coeffwise_operator_cocycle_eq (a := 0) an g c c (t ζ).1 (zero_mem _) (by simp [L.cocycleMul])
  have e2 := coeffwise_operator_cocycle_eq (a := fun x => L.c ε l x 0 • L.ch ζ x) an g a c (t (ε * ζ)).1 (fun I => operatorKernelSubmodule_mul_mem ((t ε).2 l) ((t ζ).1 I)) (by simp [s])
  have b (η) : L.ch η (M.z (.inr o)) = 1 := (L.val η _).1.trans (if_neg Sum.inr_ne_inl)
  obtain ⟨x1, f1⟩ := twisted_cocycle_loop_relation M o _ (b ζ) e1
  have f2 := (twisted_cocycle_loop_relation M o _ (b _) e2).2
  have f3 := (twisted_cocycle_loop_relation M o (L.constCoeffCharacter ε) (F := (L.c ε l · 0)) (m := 0) (H := 0) ((L.constCoeffCharacter_generator ε _).trans (if_neg Sum.inr_ne_inl)) fun x y =>
    ((L.constCocycleFamily_continuous_cocycle (fun _ => ε) (some (0, l))).2 x y).trans (by simp [LineCharacters.constCocycleFamily])).2
  have k1 : cf (ev w) (L.c ζ l) M.x = 0 := funext fun I => hx w _ (c I)
  have k2 : cf (ev w) d M.x = 0 := funext fun I => hx w _ (a I)
  have v1 : L.c ε l (M.z (.inr o)) 0 = 1 := by rw [(L.val ε _).2, if_pos (by rw [hl])]; exact (constantCoeff (σ := Unit) (R := ℂ_[p])).map_one
  have v2 : L.c ε l (M.z (.inl o)) 0 = 0 := by rw [(L.val ε _).2, if_neg l.2.symm]; rfl
  simp only [k1, Pi.zero_apply, zero_mul, add_zero] at f1
  have f0 := (mul_eq_zero.1 f1.symm).resolve_left (L.lineCharacter_generator_sub_one_ne_zero ζ)
  simp only [Pi.zero_apply, zero_mul, add_zero, v1, mul_one, L.constCoeffCharacter_generator, if_true] at f3
  simp only [k2, e1, f0, v1, v2, f3, b, x1, Pi.zero_apply, smul_eq_C_mul, L.lineCharacter_mul_root, L.constCoeffCharacter_generator, if_true, map_sub, map_one, map_zero] at f2
  subst hl
  refine ⟨f0, ?_⟩
  simp only [v1, one_smul, L.lineCharacter_mul_root, L.constCoeffCharacter_generator, if_true, map_sub, map_one, LineCharacters.α]
  linear_combination (1 - L.ch ζ (M.z (.inl o))) * f2
theorem exists_cup_primitive (rp : FamiliesFromGenerators₂) {M : OnePunctureMarking Y} {o : Fin M.C.g} (L : LineCharacters M o) (ε ζ : rootsOfUnity p ℂ_[p]) (l k : M.J o) : (∀ I, (HasGeometricDecay fun y => L.ch ζ y I) ∧ HasGeometricDecay fun y => L.c ζ k y I) ∧
    ∃ d : Y.Q → PS p Unit, (∀ I, HasGeometricDecay fun y => d y I) ∧ (∀ i, d (M.z i) = 0) ∧ ∀ x y, d (x * y) = d x + L.ch (ε * ζ) x * d y + L.c ε l x 0 • (L.ch ζ x * L.c ζ k y) := by
  have v : ∀ ζ i, L.ch ζ (Y.z (M.e i)) = _ := fun ζ i => (L.val ζ i).1
  have v' : ∀ ζ k i, L.c ζ k (Y.z (M.e i)) = _ := fun ζ k i => (L.val ζ i).2 k
  have nb : ∀ ζ i, L.ch ζ (Y.z i) ∈ s3O p Unit := fun ζ => M.e.surjective.forall.2 fun i => by
    rw [v]
    split_ifs
    exacts [smul_mem_integral_series_of_norm_le (by simpa using (IsUltrametricDist.norm_add_le_max (ζ.1 - 1 : ℂ_[p]) 1).trans (max_le (norm_rootOfUnity_sub_one_lt_one ζ).le norm_one.le)) (add_mem (one_mem _) (s3_X _)), one_mem _]
  have nc : ∀ i, ‖constantCoeff (L.c ε l (Y.z i))‖ ≤ 1 := M.e.surjective.forall.2 fun i => by rw [v']; split_ifs <;> simp
  have b0 : ∀ ζ i, ‖constantCoeff (L.ch ζ (Y.z i)) - 1‖ < 1 := fun ζ => M.e.surjective.forall.2 fun i => by
    rw [v]; split_ifs <;> simp [norm_rootOfUnity_sub_one_lt_one]
  have e : ∀ x, L.ch (ε * ζ) x = constantCoeff (L.ch ε x) • L.ch ζ x := mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{x | L.ch (ε * ζ) x = constantCoeff (L.ch ε x) • L.ch ζ x}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul, map_mul, map_mul, map_mul, s, t, smul_mul_smul_comm]⟩, by simp⟩
    (mk_cl (fun I => (L.con _ I).1) fun I => (L.con ε 0).1.mul (L.con ζ I).1) (M.e.surjective.forall.2 fun i => show _ = _ by simp only [v]; split_ifs <;> simp [mul_smul])
  obtain ⟨h, d, d1, d2, d3⟩ := exists_corner_cocycle_geometricDecay rp (m := fun x => constantCoeff (L.c ε l x) • L.ch ζ x) (fun I => (L.con (ε * ζ) I).1) (fun I => (L.con ζ I).1) (fun I => ((L.con ε 0).2 l).mul (L.con ζ I).1)
    (fun I => (L.con ζ I).2 k) (nb _) (nb _) (fun i => smul_mem_integral_series_of_norm_le (nc i) (nb _ i)) (b0 _) (b0 _) (fun x y => by simp only [L.cocycleMul, e, map_add, map_mul, smul_eq_C_mul]; ring) (L.cocycleMul ζ k)
  exact ⟨h, d, d1, fun i => d2 _, fun x y => by rw [d3, smul_mul_assoc]; rfl⟩
set_option maxHeartbeats 400000 in
theorem independentFormsCriterion_of_leadingTermCalculus : LeadingTermCalculus → IndependentFormsCriterion := by
  intro sk p _ X M o L V h np σ _ y ch' c' u'
  have an := unipotent_an_holds
  have k0 := unipotent_k0_holds
  have rc := onePunctureCommutant_RC_of_AN_K0 an k0
  have z : ∀ i ≠ .inl o, M.z i ∈ V := let ⟨o', z⟩ := h.2.2.2; Subsingleton.elim (α := Fin 1) o' o ▸ z
  have pp : p.Prime := Fact.out
  obtain ⟨ε, e1⟩ : ∃ ε : rootsOfUnity p ℂ_[p], ε ≠ 1 := by
    have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 pp.ne_zero⟩
    obtain ⟨ζ, e⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
    exact ⟨e.toRootsOfUnity, fun a => e.ne_one pp.one_lt (by simpa using congrArg (fun x => (x.1 : ℂ_[p])) a)⟩
  have hl (l : M.J o) : l = ⟨.inr o, Sum.inr_ne_inl⟩ := by
    rcases l with ⟨i | i, n⟩
    exacts [(n (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))).elim, Subtype.ext (congrArg Sum.inr (Subsingleton.elim (α := Fin 1) _ _))]
  have : Unique (M.J o) := ⟨⟨_⟩, hl⟩
  obtain ⟨l⟩ : Nonempty (M.J o) := inferInstance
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
  choose d d0 using fun η k => (exists_cup_primitive unipotent_rp_holds L ε η l k).2
  have d1 := fun η k => And.intro (fun I => let ⟨_, _, _, a⟩ := (d0 η k).1 I; a.1) (d0 η k).2
  have g := (k0 p X).2.2.1
  have kl := fun w : L.W => L.mem_operatorKernelSubmodule_of_biderivation h z an i w.2 (g w)
  obtain ⟨a1, a2, a3, a4⟩ := word_matrix_mulVec_char_sub_one_eq_zero an u e0
  have gy := ctG_range_of_Fz O u.2.1
  obtain ⟨φ, f1, f2⟩ := exists_substitution_coeff_eq_finite_sum (fun k => .C (L.ch 1 (y k)) * (1 + .C (C (L.c ε l (y k) 0)) * .X) - 1) fun k => by
    refine (show ∀ f : PS p Unit, constantCoeff f = 0 → f 0 = 0 from fun _ => id) _ ?_
    simp [show constantCoeff (L.ch 1 (y k)) = 1 from L.constCoeffCharacter_one (y k)]
  replace f1 : ∀ k, φ (ch (y k)) = _ := fun k => by rw [u1, map_add, f1, map_one, add_sub_cancel]
  have b (n F) (a : F ∈ seriesValuedFunctionSpace X σ) := map_mem_and_commutes_coeffwise_operator (φ := fun f => (φ f).coeff n) (f2 n) a
  have := fun n => continuous_of_mem_seriesValuedFunctionSpace (b n _ a1).1
  have cs (n) (r : σ → PS p Unit) := continuous_finsetSum Finset.univ fun k _ => (continuous_of_mem_seriesValuedFunctionSpace (b n _ (a2 k)).1).mul (continuous_const (y := r k))
  have := L.continuous_ch₃
  have : Continuous fun x => (C (L.c ε l x 0) : PS p Unit) := WithPiTopology.continuous_C.comp ((L.con ε 0).2 l)
  have o1 : extendSeriesFamilyByZero ch 1 = 1 := ((extendSeriesFamilyByZero_spec _).1 1).trans ch.map_one
  have q (x) (a : x ∈ V) (y) : L.c ε l (x * y) 0 = L.c ε l x 0 + L.c ε l y 0 := by simpa only [LineCharacters.constCocycleFamily, L.constCoeffCharacter_eq_one_of_mem h z _ x a, one_mul] using (L.constCocycleFamily_continuous_cocycle (fun _ => ε) (some (0, l))).2 x y
  have p0 (v) (m : v ∈ V) : (φ (extendSeriesFamilyByZero ch v)).coeff 0 = L.ch 1 v := sub_eq_zero.1 (gy.z (F := fun v => (φ (extendSeriesFamilyByZero ch v)).coeff 0 - L.ch 1 v) (α := L.ch 1) (β := fun v => (φ (extendSeriesFamilyByZero ch v)).coeff 0)
    (by fun_prop) (by simp [o1]) (fun x a y b => by simp only [a3 x a y b, map_mul, coeff_zero_and_coeff_one_mul]; ring) (by rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, f1]) v m)
  have p1 (v) (m : v ∈ V) : (φ (extendSeriesFamilyByZero ch v)).coeff 1 = C (L.c ε l v 0) * L.ch 1 v := sub_eq_zero.1 (gy.z (F := fun v => (φ (extendSeriesFamilyByZero ch v)).coeff 1 - C (L.c ε l v 0) * L.ch 1 v) (α := L.ch 1) (β := L.ch 1)
    (by fun_prop) (by simp [o1, PowerSeries.coeff_one, show L.c ε l 1 0 = 0 by simpa using q 1 V.one_mem 1]) (fun x a y b => by simp only [a3 x a y b, map_mul, coeff_zero_and_coeff_one_mul, p0 _ a, p0 _ b, q x a, map_add]; ring)
    (by rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, f1, PowerSeries.coeff_one, mul_comm]) v m)
  have r0 (η k v) (m : v ∈ V) : L.c η k v = ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 0 * L.c η k (y j) := sub_eq_zero.1 (gy.c (F := fun v => L.c η k v - ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 0 * L.c η k (y j)) (β := L.ch 1)
    ((L.continuous_lineCocycle η k).sub (cs _ _)) (map_one _) (fun x a y b => by simp only [a3 x a y b, map_mul, coeff_zero_and_coeff_one_mul, p0 _ a, map_add, L.cocycleMul, L.lineCharacter_eq_of_mem h z η x a, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring)
    (by rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, (u3 _).2.2, apply_ite φ, apply_ite (PowerSeries.constantCoeff)]) v m)
  have tw := fun η => L.weighted_cocycle_sum_eq_mul_character_sub_one h z an (d1 η)
  have r1 (η k v) (m : v ∈ V) : d η k v = ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 1 * L.c η k (y j) + ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 0 * d η k (y j) := sub_eq_zero.1 (gy.c
    (F := fun v => d η k v - (∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 1 * L.c η k (y j) + ∑ j, (φ (extendSeriesFamilyByZero (c j) v)).coeff 0 * d η k (y j))) (β := L.ch 1)
    ((continuous_of_mem_seriesValuedFunctionSpace ((tw η).1 k)).sub ((cs _ _).add (cs _ _))) (map_one _) (fun x a y b => by
      simp only [a3 x a y b, map_mul, coeff_zero_and_coeff_one_mul, p0 _ a, p1 _ a, map_add, (d1 η k).2.2, L.lineCharacter_eq_of_mem h z η x a, L.lineCharacter_eq_of_mem h z (ε * η) x a, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← r0 η k y b, smul_eq_C_mul]; ring)
    (by rintro _ ⟨k, rfl⟩; simp [(extendSeriesFamilyByZero_spec _).1, (u3 _).2.2, apply_ite φ, apply_ite (PowerSeries.constantCoeff), apply_ite (PowerSeries.coeff 1), PowerSeries.coeff_one]) v m)
  let G : Option (ZMod p × M.J o) → X.Q → PS p Unit := fun j => j.elim (L.ch 1 · - 1) fun j => L.c (ζ j.1) j.2
  have G1 (j x y) : G j (x * y) = G j x + j.elim (L.ch 1) (fun j => (L.ch ∘ ζ) j.1) x * G j y := by
    cases j
    · simp only [G, Option.elim, map_mul]; ring
    · exact L.cocycleMul ..
  have le := fun j (w : L.W) => L.coefficient_difference_eq_mul h z an (sk p X M).2.2.2.2.2 l (hl l) ((tw (ζ j)).1 l) (d1 _ l).2.2 w (g w) (kl w).2
  have := NoZeroDivisors.to_isDomain (PS p σ)
  have := NoZeroDivisors.to_isDomain (PS p Unit)
  refine (exists_smul_sub_scalar_minors_eq p φ (fun l => ch (y l) - 1) (fun w : L.W => mt y c (ev w)) (fun w => a4 w (g w) (kl w).1) (of fun m j => G j (y m))
    (of fun m j => j.elim (C (L.c ε l (y m) 0) * L.ch 1 (y m)) fun j => d (ζ j.1) j.2 (y m)) (fun m => by simp [G, f1, PowerSeries.coeff_one, mul_comm]) (fun x a => ?_) ?_
    (fun j => L.ch (ζ j) (M.z (.inl o)) - 1) (fun j => L.lineCharacter_generator_sub_one_ne_zero _) (fun j w => L.cocycleCoeffMatrix (ζ j) w)
    (fun j w => of fun m k => (L.ch (ζ j) (M.z (.inl o)) - 1) * cf (ev w) (d (ζ j) k) (M.z m) - L.c ε l (M.z m) 0 • cf (ev w) (L.c (ζ j) k) (M.z (.inl o))) (fun w j k => ?_)
    (fun j w k m => by rw [Subsingleton.elim k l, Subsingleton.elim m l]; exact (le j w).1) (fun j j' k n r t a => ?_) Z (fun k m => z1 k m m) fun w => z2 w (kl w).1).elim
    fun t ⟨t', t0, a⟩ => (u.exists_Bo_sub_scalar_of_smul t0 a).elim fun t a => ⟨1, t, one_ne_zero, by rwa [one_smul]⟩
  · refine eq_zero_of_sum_mul_eq_zero_on_subgroup h z (L.ch ∘ ζ) (L.ch 1) (Function.Injective.comp (.of_comp (f := constantCoeff.toMonoidHom.comp) L.lineCharacter_inj) i) G G1
      (fun k => by simp [G, L.val, k.2, -Function.comp_apply, Function.comp_def L.ch]) (fun n => L.constCocycleFamily_none_pow_ne_zero ζ ((congrArg (coeff _) (sub_eq_zero.1 n)).trans ((coeff_one _).trans (by simp)))) x
      (gy.c (β := L.ch 1) (continuous_finsetSum _ fun j _ => continuous_const.mul (by cases j; exacts [(L.continuous_ch₃ 1).sub continuous_const, L.continuous_lineCocycle _ _])) (map_one _) (fun v m w _ => ?_) ?_)
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [G1, show j.elim (L.ch 1) (fun j => (L.ch ∘ ζ) j.1) v = L.ch 1 v by cases j; exacts [rfl, L.lineCharacter_eq_of_mem h z _ v m]]; ring
    · rintro _ ⟨k, rfl⟩; simpa only [mulVec, dotProduct, of_apply, mul_comm, Pi.zero_apply] using congrFun a k
  · rw [← Module.finrank_fintype_fun_eq_card ℂ_[p], ← Module.finrank_fintype_fun_eq_card ℂ_[p]]
    refine LinearMap.finrank_le_finrank_of_surjective (f := (of fun j k => L.constCocycleFamily ζ j (y k)).vecMulLinear) fun r => ?_
    obtain ⟨x, a⟩ := L.additive_eq_sum_constCocycleFamily h z i (f := fun v => ∑ k, r k * constantCoeff (extendSeriesFamilyByZero (c k) v)) (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply 0).comp (continuous_of_mem_seriesValuedFunctionSpace (a2 k)))) fun x a y b => by
      simp [a3 x a y b, show constantCoeff (extendSeriesFamilyByZero ch x) = 1 from (extend_apply_coe_subgroup (ch · 0) ⟨x, a⟩).trans (e0 _), mul_add, Finset.sum_add_distrib]
    exact ⟨x, funext fun k => (a _ (y k).2).symm.trans (by simp [(extendSeriesFamilyByZero_spec _).1, (u3 _).2.2, apply_ite constantCoeff])⟩
  · obtain ⟨β, β', a⟩ := (tw (ζ j)).2 w (g w) (kl w).2 k
    refine ⟨β, β', fun m => ?_⟩
    have E : EvOp (ev w.1) := ev_ev (X := X) an w.1
    have n' (k) : mt y c (ev w) m k = cf (ev w) (extendSeriesFamilyByZero (c k)) (y m) := rfl
    have n (n k) := (b n _ (a2 k)).2 _ E (y m)
    have n0 := coeffwise_operator_eq_sum_mul_of_eqOn an (g w.1) E O _ (fun k => (b 0 _ (a2 k)).1) (((L.character_and_cocycle_order_two h z (ζ j)).2 k).mem an O) (r0 _ k) _ (y m).2
    have n1 := coeffwise_operator_eq_sum_mul_of_eqOn an (g w.1) E O (F := Sum.elim (fun k q => (φ (extendSeriesFamilyByZero (c k) q)).coeff 1) fun k q => (φ (extendSeriesFamilyByZero (c k) q)).coeff 0) (Sum.elim (fun m => L.c (ζ j) k (y m)) fun m => d (ζ j) k (y m))
      (by rintro (k | k) <;> exact (b _ _ (a2 k)).1) ((tw (ζ j)).1 k) (by simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using r1 _ k) _ (y m).2
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at n1
    simpa only [n', n, of_apply, G, Option.elim, Finset.sum_add_distrib, ← n0, ← n1, s, L.lineCharacter_eq_of_mem h z (ζ _) _ (y m).2] using a (y m)
  · obtain rfl := Subsingleton.elim l k
    have c0 : (C (1 - ε.1 : ℂ_[p]) : PS p Unit) ≠ 0 := fun q => e1 (Subtype.ext (Units.ext (sub_eq_zero.1 (by simpa using congrArg constantCoeff q)).symm))
    refine (mul_eq_zero.1 (np (ζ j') (ζ j) (r * (L.ch (ε * ζ j) (M.z (.inl o)) - 1)) (t * (L.ch (ε * ζ j') (M.z (.inl o)) - 1)) (i.ne n.symm) fun w m => mul_left_cancel₀ c0 ?_)).resolve_right (L.lineCharacter_generator_sub_one_ne_zero _)
    have a := a ⟨w, m⟩
    simp only [of_apply] at a
    linear_combination (L.ch (ε * ζ j) (M.z (.inl o)) - 1) * (L.ch (ε * ζ j') (M.z (.inl o)) - 1) * a - r * (L.ch (ε * ζ j) (M.z (.inl o)) - 1) * (le j' ⟨w, m⟩).2 + t * (L.ch (ε * ζ j') (M.z (.inl o)) - 1) * (le j ⟨w, m⟩).2
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
