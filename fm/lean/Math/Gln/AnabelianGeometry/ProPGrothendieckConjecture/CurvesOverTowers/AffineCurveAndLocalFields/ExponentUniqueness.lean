import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PadicInt IntermediateField
variable {p : ℕ} [Fact p.Prime] {ζ : ℕ → Qb p} {σ : padicAbsGaloisGroup p} {x : ℂ_[p]}
theorem kummer_exponent_unique₂ (z : IsCompatibleRootsOfUnity₃ p ζ) {a b : ℤ_[p]} (h : HasKummerExponent ζ σ x a) (h' : HasKummerExponent ζ σ x b) : a = b := ext_of_toZModPow.1 fun m => by
  obtain ⟨y, e⟩ := padicComplex_exists_pow_pow_eq (r := p) x m
  exact zmod_eq_of_compatibleRoot_pow_val_eq z (mul_right_cancel₀ (ne_zero_of_pow_pow_eq_of_ne_zero h.1 e) ((h.2 m y e).symm.trans (h'.2 m y e)))
theorem norm_coe_Qb (v : Qb p) : ‖(v : ℂ_[p])‖ = ‖v‖ := norm_algebraMap' ℂ_[p] v
theorem galois_smul_exp (p2 : p ≠ 2) (σ : padicAbsGaloisGroup p) {v : Qb p} (n : ‖v‖ ≤ (p : ℝ)⁻¹) : σ • exp (v : ℂ_[p]) = exp ((σ v : Qb p) : ℂ_[p]) :=
  (act_exp ex_holds₂ p2 norm_one.le norm_padicAbsGalois_smul σ (by rwa [norm_coe_Qb])).trans (congrArg exp (padicAbsGalois_smul_coe σ v))
theorem galois_map_padic_smul (σ : padicAbsGaloisGroup p) (c : ℚ_[p]) (v : Qb p) : σ (c • v) = c • σ v := σ.toLinearEquiv.map_smul c v
theorem exp_coe_add_of_norm_le_inv (p2 : p ≠ 2) {v w : Qb p} (n : ‖v‖ ≤ (p : ℝ)⁻¹) (n' : ‖w‖ ≤ (p : ℝ)⁻¹) : exp ((v + w : Qb p) : ℂ_[p]) = exp (v : ℂ_[p]) * exp (w : ℂ_[p]) := by
  rw [← ((ex_holds₂ p ℂ_[p] p2 norm_one.le).1 _ _ (by rwa [norm_coe_Qb]) (by rwa [norm_coe_Qb])).2.2 (.all _ _)]
  exact congrArg exp (map_add (algebraMap (Qb p) ℂ_[p]) v w)
theorem norm_padicInt_smul_le_inv (c : ℤ_[p]) {v : Qb p} (n : ‖v‖ ≤ (p : ℝ)⁻¹) : ‖(c : ℚ_[p]) • v‖ ≤ (p : ℝ)⁻¹ := by
  rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans n
theorem exp_mem_range_algebraic (p2 : p ≠ 2) {v : Qb p} (n : ‖v‖ ≤ (p : ℝ)⁻¹) : ∃ u : Qb p, (u : ℂ_[p]) = exp (v : ℂ_[p]) := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) v)
  let f := ((IsScalarTower.toAlgHom ℚ_[p] (Qb p) ℂ_[p]).comp ℚ_[p]⟮v⟯.val).toLinearMap
  obtain ⟨u, hu⟩ := (LinearMap.range f).closed_of_finiteDimensional.mem_of_tendsto ((ex_holds₂ p ℂ_[p] p2 norm_one.le).1 (v : ℂ_[p]) 0 (by rwa [norm_coe_Qb]) (by simp)).1.tendsto_sum_nat
    (.of_forall fun k => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨AdjoinSimple.gen ℚ_[p] v ^ i, map_pow (algebraMap (Qb p) ℂ_[p]) v i⟩)
  exact ⟨u.1, hu⟩
section
variable (ka : KummerExponentsExist) (p2 : p ≠ 2) (z : IsCompatibleRootsOfUnity₃ p ζ)
include ka p2 z
theorem exists_hasKummerExponent_exp_of_fixed (f : ∀ m, σ (ζ m) = ζ m) {v : Qb p} (n : ‖v‖ ≤ (p : ℝ)⁻¹) (e : σ v = v) : ∃ a : ℤ_[p], HasKummerExponent ζ σ (exp (v : ℂ_[p])) a :=
  (((ka p p2 p).2 ζ z σ _).1 f (exp_unit ex_holds₂ p2 norm_one.le (by rwa [norm_coe_Qb])).ne_zero (by rw [galois_smul_exp p2 σ n, e])).exists
theorem Ka_pow_succ {a : ℤ_[p]} (h : HasKummerExponent ζ σ x a) (n : ℕ) : HasKummerExponent ζ (σ ^ (n + 1)) x (((n + 1 : ℕ) : ℤ_[p]) * a) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact (((ka p p2 p).2 ζ z _ _).2 _ _ ih).2.1 _ h
theorem Ka_exp_smul (f : ∀ m, σ (ζ m) = ζ m) {v : Qb p} (n : ‖v‖ ≤ (p : ℝ)⁻¹) (e : σ v = v) {b : ℤ_[p]} (h : HasKummerExponent ζ σ (exp (v : ℂ_[p])) b) (c : ℤ_[p]) :
    HasKummerExponent ζ σ (exp (((c : ℚ_[p]) • v : Qb p) : ℂ_[p])) (c * b) := by
  choose k hk using fun c : ℤ_[p] => exists_hasKummerExponent_exp_of_fixed ka p2 z f (norm_padicInt_smul_le_inv c n) (by rw [galois_map_padic_smul, e])
  let κ : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.mk' k fun c d => kummer_exponent_unique₂ z (hk _) (by
    rw [PadicInt.coe_add, add_smul, exp_coe_add_of_norm_le_inv p2 (norm_padicInt_smul_le_inv c n) (norm_padicInt_smul_le_inv d n)]
    exact (((ka p p2 p).2 ζ z _ _).2 _ _ (hk c)).1 _ (hk d))
  have k1 : κ 1 = b := kummer_exponent_unique₂ z (hk 1) (by simpa using h)
  have : κ c = c * b := ext_of_toZModPow.1 fun m => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (appr_spec m c)
    have e : c = c.appr m • (1 : ℤ_[p]) + p ^ m • r := by simp [← hr]
    have o : ((p ^ m : ℕ) : ZMod (p ^ m)) = 0 := ZMod.natCast_self _
    generalize c.appr m = j at e
    rw [e, map_add, map_nsmul, map_nsmul, k1]
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, o, zero_mul, add_zero, mul_one]
  exact this ▸ hk c
omit ka p2 in
theorem Ka_conj {γ : padicAbsGaloisGroup p} {χ b : ℤ_[p]} (c : ∀ m, γ (ζ m) = ζ m ^ (toZModPow m χ).val) (h : HasKummerExponent ζ σ (γ⁻¹ • x) b) : HasKummerExponent ζ (γ * σ * γ⁻¹) x (χ * b) := by
  refine ⟨fun o => h.1 (by rw [o]; exact map_zero (galoisExtendCompletion _)), fun m y e => ?_⟩
  rw [padicGalois_mul_smul, padicGalois_mul_smul, h.2 m (γ⁻¹ • y) (by rw [← padicComplex_galois_smul_pow, e]), padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, mul_inv_cancel, show (1 : padicAbsGaloisGroup p) • y = y from instMulSemiringActionAbsGaloisPadicComplex.one_smul y, padicComplex_galois_smul_pow, padicAbsGalois_smul_coe, c, map_mul, ZMod.val_mul,
    ← pow_eq_pow_mod _ (isPrimitiveRoot_of_Zs z m).pow_eq_one, pow_mul]
  exact congrArg (· ^ _ * y) (map_pow (algebraMap (Qb p) ℂ_[p]) _ _)
theorem hasKummerExponent_exp_smul_sub_zero {γ : padicAbsGaloisGroup p} {χ : ℤ_[p]} (c : ∀ m, γ (ζ m) = ζ m ^ (toZModPow m χ).val) (f : ∀ m, σ (ζ m) = ζ m) {v : Qb p} (n : ‖v‖ ≤ (p : ℝ)⁻¹) (e : σ v = v) (e' : σ (γ⁻¹ v) = γ⁻¹ v)
    (h : HasKummerExponent ζ (γ * σ * γ⁻¹ * σ⁻¹) (exp (v : ℂ_[p])) (0 : ℤ_[p])) : ‖(χ : ℚ_[p]) • γ⁻¹ v - v‖ ≤ (p : ℝ)⁻¹ ∧ HasKummerExponent ζ σ (exp (((χ : ℚ_[p]) • γ⁻¹ v - v : Qb p) : ℂ_[p])) (0 : ℤ_[p]) := by
  have n' : ‖γ⁻¹ v‖ ≤ (p : ℝ)⁻¹ := by rwa [isom_bar]
  obtain ⟨a, ha⟩ := exists_hasKummerExponent_exp_of_fixed ka p2 z f n e
  obtain ⟨b, hb⟩ := exists_hasKummerExponent_exp_of_fixed ka p2 z f n' e'
  have h1 := (((ka p p2 p).2 ζ z _ _).2 _ _ h).2.1 _ ha
  rw [inv_mul_cancel_right, zero_add] at h1
  obtain rfl := kummer_exponent_unique₂ z h1 (Ka_conj z c (by rwa [galois_smul_exp p2 _ n]))
  have h2 := (((ka p p2 p).2 ζ z _ _).2 _ _ (Ka_exp_smul ka p2 z f n' e' hb χ)).1 _ (Ka_exp_smul ka p2 z f n e ha (-1))
  rw [← exp_coe_add_of_norm_le_inv p2 (norm_padicInt_smul_le_inv _ n') (norm_padicInt_smul_le_inv _ n), neg_one_mul, add_neg_cancel, PadicInt.coe_neg, PadicInt.coe_one, neg_one_smul, ← sub_eq_add_neg] at h2
  exact ⟨by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_padicInt_smul_le_inv _ n') (by rwa [norm_neg])), h2⟩
end
theorem eq_zero_of_smul_galois_sub_twice (δ : padicAbsGaloisGroup p) (c : ℚ_[p]) {v w : Qb p} (e : c • δ v - v = w) (e' : c • δ w - w = 0) : w = 0 := by
  have : IsGalois ℚ_[p] (Qb p) := IsAlgClosure.isGalois _ _
  have : Finite (_ ⧸ MulAction.stabilizer (padicAbsGaloisGroup p) v) := Subgroup.quotient_finite_of_isOpen _ (stabilizer_isOpen_of_isIntegral v)
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := MulAction.stabilizer (padicAbsGaloisGroup p) v) Subgroup.index_ne_zero_of_finite δ
  replace hm : (δ ^ m) v = v := hm
  rw [sub_eq_zero] at e'
  have k (j : ℕ) : c ^ j • (δ ^ j) w = w ∧ c ^ j • (δ ^ j) v = v + (j : ℚ_[p]) • w := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ', AlgEquiv.mul_apply, mul_smul, ← galois_map_padic_smul δ (c ^ j), ih.1, ih.2, e', true_and]
      rw [map_add, galois_map_padic_smul, smul_add, smul_comm c (j : ℚ_[p]), e', sub_eq_iff_eq_add.1 e, Nat.cast_succ, add_smul, one_smul]
      abel
  have hw : (δ ^ m) w = w := by
    rw [← e, map_sub, galois_map_padic_smul, ← AlgEquiv.mul_apply, ← pow_succ, pow_succ', AlgEquiv.mul_apply, hm]
  by_contra w0
  obtain ⟨k1, k2⟩ := k m
  rw [hw] at k1
  rw [hm, smul_left_injective _ w0 (k1.trans (one_smul _ _).symm), one_smul, left_eq_add] at k2
  exact smul_ne_zero (Nat.cast_ne_zero.2 m0.ne') w0 k2
def scaledKummerExponentCondition (ζ : ℕ → Qb p) (A : Subgroup (padicAbsGaloisGroup p)) (W : Submodule ℚ_[p] (Qb p)) : Prop := ∀ v ∈ W, ∃ c : ℚ_[p], c ≠ 0 ∧ ‖c • v‖ ≤ (p : ℝ)⁻¹ ∧ ∀ σ ∈ A, HasKummerExponent ζ σ (exp ((c • v : Qb p) : ℂ_[p])) (0 : ℤ_[p])
theorem key_fg_of_scaledKummerExponentCondition_inf (ka : KummerExponentsExist) (p2 : p ≠ 2) (z : IsCompatibleRootsOfUnity₃ p ζ) {γ : padicAbsGaloisGroup p} {χ : ℤ_[p]} (c : ∀ m, γ (ζ m) = ζ m ^ (toZModPow m χ).val) {E : Submodule ℚ_[p] (Qb p)} {N : Subgroup (padicAbsGaloisGroup p)}
    (hN : ∀ σ ∈ N, γ * σ * γ⁻¹ ∈ N ∧ (∀ m, σ (ζ m) = ζ m) ∧ ∀ v ∈ E, σ v = v) (st : ∀ v ∈ E, γ⁻¹ v ∈ E) {D : Qb p →ₗ[ℚ_[p]] Qb p} (hD : ∀ v, D v = (χ : ℚ_[p]) • γ⁻¹ v - v) (DE : E.map D ≤ E)
    (b : ∀ W, scaledKummerExponentCondition ζ N W → W.FG) (n : ℕ) : ∀ A : Subgroup (padicAbsGaloisGroup p), Birational₂.IsSubnormalUpToFiniteIndex n A → γ ∈ A → ∀ W ≤ E.map D, scaledKummerExponentCondition ζ (A ⊓ N) W → W.FG := by
  induction n with
  | zero =>
    rintro _ rfl - W - h
    exact b W (by rwa [top_inf_eq] at h)
  | succ n ih =>
    rintro B ⟨-, A, le, o | o, sA⟩ g W l h
    · refine ih A sA (le g) W l fun v m => (h v m).imp fun c q => ⟨q.1, q.2.1, fun σ ⟨s, r⟩ => ?_⟩
      obtain ⟨j, j0, -, hj, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero o s
      obtain ⟨a, ha⟩ := exists_hasKummerExponent_exp_of_fixed ka p2 z (hN σ r).2.1 q.2.1 ((hN σ r).2.2 _ (E.smul_mem c (DE (l m))))
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 j0
      rwa [(mul_eq_zero.1 (kummer_exponent_unique₂ z (Ka_pow_succ ka p2 z ha j) (q.2.2 (σ ^ (j + 1)) ⟨hj, N.pow_mem r _⟩))).resolve_left (Nat.cast_ne_zero.2 j0.ne')] at ha
    · refine Submodule.fg_of_fg_map_of_fg_inf_ker D (ih A sA (le g) _ (Submodule.map_mono (l.trans DE)) ?_) ?_
      · rintro _ ⟨v, m, rfl⟩
        obtain ⟨a, a0, a1, a2⟩ := h v m
        have m' := E.smul_mem a (DE (l m))
        have S := fun σ (s : σ ∈ A ⊓ N) => hasKummerExponent_exp_smul_sub_zero ka p2 z c (hN σ s.2).2.1 a1 ((hN σ s.2).2.2 _ m') ((hN σ s.2).2.2 _ (st _ m'))
          (a2 _ ⟨by
            have := B.mul_mem g ((Subgroup.normal_subgroupOf_iff le).1 o _ _ (B.inv_mem g) s.1)
            rwa [← mul_assoc, ← mul_assoc] at this, N.mul_mem (hN σ s.2).1 (N.inv_mem s.2)⟩)
        refine ⟨a, a0, ?_⟩
        rw [← D.map_smul, hD]
        exact ⟨(S 1 (one_mem _)).1, fun σ s => (S σ s).2⟩
      · rw [show W ⊓ LinearMap.ker D = ⊥ from (Submodule.eq_bot_iff _).2 fun w ⟨m, o⟩ => (l m).elim fun v q => eq_zero_of_smul_galois_sub_twice _ _ ((hD v).symm.trans q.2) ((hD w).symm.trans o)]
        exact Submodule.fg_bot
theorem lieExtensionStabilizerUnit_of_divisibleUnitsBound (ka : KummerExponentsExist) (lb : LieExtensionDivisibleUnitsBound) : LieExtensionStabilizerUnit := by
  intro p _ p2 n d ζ B H U ρ z sn cρ cH ix hU
  by_contra! N
  have : IsGalois ℚ_[p] (Qb p) := IsAlgClosure.isGalois _ _
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have op : ∀ V : Subgroup (padicAbsGaloisGroup p), IsOpen (V : Set (padicAbsGaloisGroup p)) → V.relIndex B ≠ 0 := fun V o => by
    have : Finite (_ ⧸ V) := Subgroup.quotient_finite_of_isOpen _ o
    exact fun e => Subgroup.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero e)
  have fH : (fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, cH⟩
  obtain ⟨δ, ⟨dU, dB⟩, dH⟩ : ∃ δ ∈ U.toSubgroup ⊓ B, δ ∉ H := by
    by_contra! o
    exact op U U.isOpen (by rw [← Subgroup.inf_relIndex_right]; exact Subgroup.relIndex_eq_zero_of_le_left o ix)
  obtain ⟨γ, rfl⟩ := inv_surjective δ
  replace dU : γ ∈ U := (inv_mem_iff (H := U.toSubgroup)).1 dU
  replace dB : γ ∈ B := inv_mem_iff.1 dB
  rw [← fH, IntermediateField.mem_fixingSubgroup_iff] at dH
  push Not at dH
  obtain ⟨x, xE, hx⟩ := dH
  have _ (i : ℕ) : HasEnoughRootsOfUnity (Qb p) (p ^ i) := ⟨⟨ζ i, (z i).1⟩, rootsOfUnity.isCyclic _ _⟩
  obtain ⟨χ, c⟩ : ∃ χ : ℤ_[p], ∀ m, γ (ζ m) = ζ m ^ (toZModPow m χ).val := ⟨_, fun m => cyclotomicCharacter.spec p γ.toRingEquiv _ (z m).1.pow_eq_one⟩
  let E := (fixedField H).toSubalgebra.toSubmodule
  have mE : ∀ v, v ∈ E ↔ ∀ h ∈ H, h v = v := fun v => mem_fixedField_iff H v
  have st : ∀ v ∈ E, γ⁻¹ v ∈ E := fun v m => (mE _).2 fun h o => γ.injective (((mE v).1 m _ ((hU ⟨γ, dU⟩).1 h o)).trans (γ.apply_symm_apply v).symm)
  let D : Qb p →ₗ[ℚ_[p]] Qb p := (χ : ℚ_[p]) • γ⁻¹.toLinearMap - LinearMap.id
  have hD : ∀ v, D v = (χ : ℚ_[p]) • γ⁻¹ v - v := fun _ => rfl
  have DE : E.map D ≤ E := by
    rintro _ ⟨v, m, rfl⟩
    exact E.sub_mem (E.smul_mem _ (st v m)) m
  have inf : ¬ (E.map D).FG := fun g => by
    have : FiniteDimensional ℚ_[p] (fixedField H) := Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker D (s := E) g (Submodule.fg_of_fg_map_injective (LinearMap.mulRight ℚ_[p] (γ⁻¹ x - x))
      (mul_left_injective₀ (sub_ne_zero.2 hx)) (g.of_le (by
        rintro _ ⟨v, ⟨m, o⟩, rfl⟩
        refine ⟨v * x, (fixedField H).mul_mem m xE, ?_⟩
        rw [hD, map_mul, ← smul_mul_assoc, sub_eq_zero.1 ((hD v).symm.trans o), LinearMap.mulRight_apply, mul_sub]))))
    exact op H (fH ▸ (fixedField H).fixingSubgroup_isOpen) ix
  refine inf (key_fg_of_scaledKummerExponentCondition_inf ka p2 z c (N := ρ.ker.map (SubgroupClass.subtype U)) ?_ st hD DE (fun W h => ?_) n B sn dB _ le_rfl fun v m => ?_)
  · rintro _ ⟨σ, r, rfl⟩
    exact ⟨⟨_, ρ.normal_ker.conj_mem σ r ⟨γ, dU⟩, by rw [map_mul, map_mul, map_inv]; rfl⟩, ((hU σ).2 r).2, fun v m => (mE v).1 m _ ((hU σ).2 r).1⟩
  · by_contra g
    obtain ⟨k, hk⟩ := lb p p2 d ζ U ρ z cρ
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := ℚ_[p]) (M := W) (n := k) ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun o => g (Module.Finite.iff_fg.1 (Module.rank_lt_aleph0_iff.1 o))))
    choose a a0 a1 a2 using fun i => h _ (v i).2
    exact hk (fun i => a i • (v i).1) (fun i => ⟨by rw [← le_div_iff₀ p0, one_div]; exact a1 i, fun σ r => a2 i σ ⟨σ, r, rfl⟩⟩) ((hv.map' W.subtype W.ker_subtype).units_smul fun i => .mk0 _ (a0 i))
  obtain ⟨a, a0, a1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := (p : ℝ)⁻¹ / (‖v‖ + 1)) (by positivity)
  have q : ‖a • v‖ ≤ (p : ℝ)⁻¹ := by
    rw [lt_div_iff₀ (by positivity)] at a1
    rw [norm_smul]; nlinarith
  obtain ⟨u, hu⟩ := exp_mem_range_algebraic p2 q
  refine ⟨a, norm_pos_iff.1 a0, q, ?_⟩
  rintro _ ⟨s, σ, r, rfl⟩
  rw [← hu]
  refine N σ u s r (fun h o => (algebraMap (Qb p) ℂ_[p]).injective ((padicAbsGalois_smul_coe h u).symm.trans ?_)) ?_
  · rw [hu, galois_smul_exp p2 h q, (mE _).1 (E.smul_mem a (DE m)) h o]; exact hu.symm
  · rw [← le_div_iff₀ p0, one_div, ← norm_algebraMap' ℂ_[p], map_sub, map_one, show algebraMap _ _ u = _ from hu, exp_norm ex_holds₂ p2 norm_one.le (by rwa [norm_coe_Qb]), norm_coe_Qb]
    exact q
end ProPGrothendieck.CurvesOverTowers
