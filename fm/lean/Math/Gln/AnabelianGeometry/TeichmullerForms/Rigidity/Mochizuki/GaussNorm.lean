import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Parameters
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.AbsoluteValues

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Polynomial IntermediateField AbsoluteValues

namespace GaussPoint

section
variable (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (t : Ω) [ht : IsParameter k t]

theorem isFunctionField_adjoin : IsFunctionField k k⟮t⟯ := by
  have : IsFunctionField k (RatFunc k) := ⟨_, RatFunc.transcendental_X,
    .of_finrank_eq_succ (finrank_eq_one_iff_eq_top.2 RatFunc.adjoin_X)⟩
  let e := RatFunc.algEquivOfTranscendental t ht.1
  rw [isFunctionField_iff] at this ⊢
  exact ⟨(Algebra.EssFiniteType.iff_of_algEquiv e).1 this.1, e.trdeg_eq ▸ this.2⟩

theorem isAlgebraic_of_eq {L : Type} [Field L] [Algebra L Ω] {s : L} (hs : algebraMap L Ω s = t)
    (hk : ∀ c, algebraMap k Ω c ∈ Set.range (algebraMap L Ω)) : Algebra.IsAlgebraic L Ω := by
  have : k⟮t⟯.toSubfield ≤ (algebraMap L Ω).fieldRange :=
    adjoin_le_subfield _ _ (Set.range_subset_iff.2 hk) (Set.singleton_subset_iff.2 ⟨s, hs⟩)
  let f : k⟮t⟯ →+* L := (algebraMap L Ω).rangeRestrictFieldEquiv.symm.toRingHom.comp (Subfield.inclusion this)
  exact ⟨fun x => (ht.2.1 x).ringHom_of_comp_eq f (RingHom.id Ω) f.injective
    (RingHom.ext fun y => RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _)⟩

theorem isParameter_of_eq {L : Type} [Field L] [Algebra k L] [Algebra L Ω] [IsScalarTower k L Ω]
    [IsFunctionField k L] {s : L} (hs : algebraMap L Ω s = t) : IsParameter k s :=
  .of_transcendental ((transcendental_algebraMap_iff (algebraMap L Ω).injective).1 (hs ▸ ht.1))

end

variable {k Ω Ω' : Type} [NormedField k] [Field Ω] [Algebra k Ω] [Field Ω'] [Algebra k Ω'] {t : Ω}
  {v : AbsoluteValue Ω ℝ}

theorem apply_self (hv : IsGaussValuation k t v) : v t = 1 := by simpa using hv.map_sub 0

theorem isGaussValuation_inv (hv : IsGaussValuation k t v) : IsGaussValuation k t⁻¹ v := by
  refine ⟨hv.1, hv.2, fun c => ?_⟩
  obtain rfl | hc := eq_or_ne c 0
  · simp [apply_self hv]
  have ht : t ≠ 0 := v.ne_zero_iff.1 (by simp [apply_self hv])
  have : t⁻¹ - algebraMap k Ω c = algebraMap k Ω (-c) * (t - algebraMap k Ω c⁻¹) / t := by
    have : algebraMap k Ω c ≠ 0 := by simpa
    rw [map_neg, map_inv₀]; field_simp; ring
  rw [this, map_div₀, map_mul, hv.2, hv.3, apply_self hv]
  simp [mul_max_of_nonneg, hc, max_comm]

theorem isGaussValuation_iff_of_extends (φ : Ω →+* Ω') (σ : k ≃+* k) (hσ : ∀ c, ‖σ c‖ = ‖c‖)
    (hφ : ∀ c, φ (algebraMap k Ω c) = algebraMap k Ω' (σ c)) {w : AbsoluteValue Ω' ℝ} (hw : IsNonarchimedean w)
    (h : ∀ x, w (φ x) = v x) : IsGaussValuation k (φ t) w ↔ IsGaussValuation k t v :=
  ⟨fun H => ⟨fun x y => by simpa only [← h, map_add] using hw _ _, fun c => by rw [← h, hφ, H.2, hσ],
      fun c => by rw [← h, map_sub, hφ, H.3, hσ]⟩,
    fun H => ⟨hw, σ.surjective.forall.2 fun c => by rw [← hφ, h, H.2, hσ],
      σ.surjective.forall.2 fun c => by rw [← hφ, ← map_sub, h, H.3, hσ]⟩⟩

theorem isGaussValuation_algHom (φ : Ω →ₐ[k] Ω') {w : AbsoluteValue Ω' ℝ} (hw : IsNonarchimedean w)
    (h : ∀ x, w (φ x) = v x) : IsGaussValuation k (φ t) w ↔ IsGaussValuation k t v :=
  isGaussValuation_iff_of_extends φ.toRingHom (.refl k) (fun _ => rfl) φ.commutes hw h

variable [IsUltrametricDist k]

variable (k t) in
theorem exists_isGaussValuation [ht : IsParameter k t] : ∃ v, IsGaussValuation k t v := by
  let n := polynomialNorm (E := k) one_pos
  let f := RatFunc.liftMonoidWithZeroHom n.toMonoidWithZeroHom fun P hP => by
    simpa using nonZeroDivisors.ne_zero hP
  have hf (P : k[X]) : f (algebraMap _ _ P) = n P := by simp [f, RatFunc.liftMonoidWithZeroHom_apply]
  have nonneg (x) : 0 ≤ f x := by rw [← x.num_div_denom, map_div₀, hf, hf]; positivity
  have ultra : IsNonarchimedean f := fun x y => by
    induction x using RatFunc.induction_on with | _ P Q hQ
    induction y using RatFunc.induction_on with | _ P' Q' hQ'
    rw [div_add_div _ _ (by simpa) (by simpa), ← map_mul, ← map_mul, ← map_mul, ← map_add]
    simp only [map_div₀, hf]
    grw [show n (_ + _) ≤ max (n _) (n _) from isNonarchimedean_polynomialNorm one_pos _ _]
    rw [← max_div_div_right (n.nonneg _)]
    simp only [map_mul, mul_div_mul_right _ _ (n.ne_zero hQ'), mul_div_mul_left _ _ (n.ne_zero hQ), le_rfl]
  let u : AbsoluteValue (RatFunc k) ℝ := ⟨f.toMulHom, nonneg, fun _ => map_eq_zero f,
    fun x y => (ultra x y).trans (max_le_add_of_nonneg (nonneg x) (nonneg y))⟩
  let e := RatFunc.algEquivOfTranscendental t ht.1
  have := ht.2
  obtain ⟨w, hw, h⟩ := exists_extension (isNonarchimedean_comp (v := u) ultra e.symm.toRingHom) Ω
  have key (P : k[X]) : w (aeval t P) = n P := by
    have : w (e (algebraMap _ _ P)).1 = f (e.symm (e _)) := h (e (algebraMap _ _ P))
    rw [e.symm_apply_apply, hf] at this
    simpa [e] using this
  exact ⟨w, hw, fun c => by simpa [n] using key (C c), fun c =>
    Eq.trans (by simp) ((key _).trans (polynomialNorm_X_sub_C one_pos c))⟩

variable [IsAlgClosed k]

theorem apply_aeval (hv : IsGaussValuation k t v) (P : k[X]) : v (aeval t P) = polynomialNorm one_pos P := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp [map_multiset_prod, hv.2, hv.3]

theorem exists_forall_apply_eq {x : Ω} (hx : x ∈ k⟮t⟯) : ∃ c : k, ∀ v, IsGaussValuation k t v → v x = ‖c‖ := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k x).1 hx
  obtain ⟨i, hi⟩ := exists_eq_polynomialNorm one_pos P
  obtain ⟨j, hj⟩ := exists_eq_polynomialNorm one_pos Q
  exact ⟨P.coeff i / Q.coeff j, fun v hv => by simp [apply_aeval hv, hi, hj]⟩

variable (k t) [ht : IsParameter k t]

theorem exists_finset_apply_eq (x : Ω) : ∃ s : Finset k, ∀ v, IsGaussValuation k t v → ∃ c ∈ s, ‖c‖ = v x := by
  classical
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨{0}, by simp⟩
  obtain ⟨P, hP, root⟩ := ht.2.1 x
  choose c hc using fun i j => exists_forall_apply_eq (div_mem (P.coeff i).2 (P.coeff j).2)
  choose! r hr using fun (a : k) n (hn : 0 < n) => IsAlgClosed.exists_pow_nat_eq a hn
  refine ⟨.image₂ (fun i j => r (c i j) (j - i)) P.support P.support, fun v hv => ?_⟩
  rw [aeval_def, eval₂_eq_sum] at root
  obtain ⟨i, hi, j, hj, hij, h⟩ := exists_eq_of_sum_eq_zero hv.1 (f := fun i => P.coeff i * x ^ i)
    (support_nonempty.2 hP) (by simp [hx]) root
  refine ⟨_, Finset.mem_image₂_of_mem hi hj, (pow_left_inj₀ (norm_nonneg _) (v.nonneg _) (Nat.sub_ne_zero_of_lt hij)).1 ?_⟩
  rw [← norm_pow, hr _ _ (Nat.sub_pos_of_lt hij), ← hc i j v hv, pow_sub₀ _ (v.ne_zero hx) hij.le, map_div₀,
    ← div_eq_mul_inv, div_eq_div_iff (by simpa using hj) (by simp [hx])]
  simpa [mul_comm] using h

theorem finite_range (x : Ω) : (Set.range fun v : {v // IsGaussValuation k t v} => v.1 x).Finite :=
  let ⟨s, hs⟩ := exists_finset_apply_eq k t x
  (s.finite_toSet.image norm).subset (Set.range_subset_iff.2 fun v => hs v.1 v.2)

end GaussPoint
open GaussPoint

variable {k Ω Ω' : Type} [NormedField k] [Field Ω] [Algebra k Ω] [Field Ω'] [Algebra k Ω'] {t : Ω}

variable (k t) in
theorem gaussNorm_nonneg (x : Ω) : 0 ≤ gaussNorm k t x := Real.iSup_nonneg fun v => v.1.nonneg x

variable (k t) in
theorem gaussNorm_neg (x : Ω) : gaussNorm k t (-x) = gaussNorm k t x := by simp [gaussNorm]

variable (k t) in
theorem gaussNorm_smul (c : k) (x : Ω) : gaussNorm k t (c • x) = ‖c‖ * gaussNorm k t x :=
  (iSup_congr fun v => by rw [Algebra.smul_def, map_mul, v.2.2]).trans (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

variable (k t) in
theorem gaussNorm_inv_parameter : gaussNorm k t⁻¹ = gaussNorm k t := funext fun _ =>
  (Equiv.subtypeEquivRight fun _ => ⟨fun h => inv_inv t ▸ isGaussValuation_inv h, isGaussValuation_inv⟩).iSup_congr
    fun _ => rfl

variable [IsUltrametricDist k] [IsAlgClosed k] [IsParameter k t]

theorem IsGaussValuation.le_gaussNorm {v : AbsoluteValue Ω ℝ} (hv : IsGaussValuation k t v) (x : Ω) :
    v x ≤ gaussNorm k t x := le_ciSup (finite_range k t x).bddAbove ⟨v, hv⟩

variable (k t)

theorem exists_eq_gaussNorm (x : Ω) : ∃ v, IsGaussValuation k t v ∧ v x = gaussNorm k t x :=
  have := nonempty_subtype.2 (exists_isGaussValuation k t)
  let ⟨v, hv⟩ := (Set.range_nonempty _).csSup_mem (finite_range k t x)
  ⟨v.1, v.2, hv⟩

variable {k t} in
theorem GaussPoint.le_of_forall {x : Ω} {δ : ℝ} (h : ∀ v, IsGaussValuation k t v → v x ≤ δ) : gaussNorm k t x ≤ δ :=
  let ⟨v, hv, e⟩ := exists_eq_gaussNorm k t x; e ▸ h v hv

variable {k t} in
theorem GaussPoint.eq_of_forall {x : Ω} {δ : ℝ} (h : ∀ v, IsGaussValuation k t v → v x = δ) : gaussNorm k t x = δ :=
  let ⟨v, hv, e⟩ := exists_eq_gaussNorm k t x; e ▸ h v hv

theorem gaussNorm_eq_zero {x : Ω} : gaussNorm k t x = 0 ↔ x = 0 :=
  let ⟨v, _, e⟩ := exists_eq_gaussNorm k t x; e ▸ v.eq_zero

theorem gaussNorm_algebraMap (c : k) : gaussNorm k t (algebraMap k Ω c) = ‖c‖ := eq_of_forall fun _ hv => hv.2 c

theorem gaussNorm_self : gaussNorm k t t = 1 := eq_of_forall fun _ => apply_self

theorem gaussNorm_add_le (x y : Ω) : gaussNorm k t (x + y) ≤ max (gaussNorm k t x) (gaussNorm k t y) :=
  le_of_forall fun _ hv => (hv.1 x y).trans (max_le_max (hv.le_gaussNorm x) (hv.le_gaussNorm y))

theorem gaussNorm_mul_le (x y : Ω) : gaussNorm k t (x * y) ≤ gaussNorm k t x * gaussNorm k t y :=
  le_of_forall fun v hv => (map_mul v x y).trans_le <|
    mul_le_mul (hv.le_gaussNorm x) (hv.le_gaussNorm y) (v.nonneg y) (gaussNorm_nonneg k t x)

theorem gaussNorm_pow (x : Ω) (n : ℕ) : gaussNorm k t (x ^ n) = gaussNorm k t x ^ n := by
  obtain ⟨v, hv, e⟩ := exists_eq_gaussNorm k t x
  exact le_antisymm (le_of_forall fun w hw => by grw [map_pow, hw.le_gaussNorm])
    (by simpa [e] using hv.le_gaussNorm (x ^ n))

theorem exists_norm_eq_gaussNorm (x : Ω) : ∃ c : k, ‖c‖ = gaussNorm k t x :=
  let ⟨v, hv, e⟩ := exists_eq_gaussNorm k t x
  let ⟨_, hs⟩ := exists_finset_apply_eq k t x
  (hs v hv).imp fun _ h => h.2.trans e

theorem gaussNorm_map (φ : Ω →+* Ω') [IsParameter k (φ t)] (σ : k ≃+* k) (hσ : ∀ c, ‖σ c‖ = ‖c‖)
    (hφ : ∀ c, φ (algebraMap k Ω c) = algebraMap k Ω' (σ c)) (x : Ω) :
    gaussNorm k (φ t) (φ x) = gaussNorm k t x := by
  refine le_antisymm (le_of_forall fun w hw => ?_) (le_of_forall fun v hv => ?_)
  · exact ((isGaussValuation_iff_of_extends (v := w.comp φ.injective) φ σ hσ hφ hw.1 fun _ => rfl).1 hw).le_gaussNorm x
  let := φ.toAlgebra
  have := isAlgebraic_of_eq k (φ t) (s := t) rfl (σ.surjective.forall.2 fun c => ⟨_, hφ c⟩)
  obtain ⟨w, hw, h⟩ := exists_extension hv.1 Ω'
  exact h x ▸ ((isGaussValuation_iff_of_extends φ σ hσ hφ hw h).2 hv).le_gaussNorm _

namespace GaussPoint

theorem algHom_eq (φ : Ω →ₐ[k] Ω') {t' : Ω'} [ht : IsParameter k t'] (h : φ t = t') (x : Ω) :
    gaussNorm k t' (φ x) = gaussNorm k t x := by
  subst h
  have : IsParameter k (φ.toRingHom t) := ht
  exact gaussNorm_map k t φ.toRingHom (.refl k) (fun _ => rfl) φ.commutes x

theorem sum_le {ι : Type} {s : Finset ι} {f : ι → Ω} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i ∈ s, gaussNorm k t (f i) ≤ δ) :
    gaussNorm k t (∑ i ∈ s, f i) ≤ δ :=
  Finset.sum_induction _ (gaussNorm k t · ≤ δ) (fun x y hx hy => (gaussNorm_add_le k t x y).trans (max_le hx hy))
    (((gaussNorm_eq_zero k t).2 rfl).trans_le hδ) h

variable [CharZero k]

theorem normalizedTrace_le {L : Type} [Field L] [CharZero L] [Algebra k L] [Algebra L Ω] [IsScalarTower k L Ω]
    [Algebra.IsAlgebraic L Ω] {s : L} (hs : algebraMap L Ω s = t) {x : Ω} {d : ℕ} (hd : (minpoly L x).natDegree ≤ d) :
    gaussNorm k t (algebraMap L Ω (Algebra.normalizedTrace L Ω x)) ≤ ‖(d.factorial : k)‖⁻¹ * gaussNorm k t x := by
  have hx := Algebra.IsIntegral.isIntegral (R := L) x
  have key : gaussNorm k t (algebraMap L Ω (minpoly L x).nextCoeff) ≤ gaussNorm k t x := by
    let E := AlgebraicClosure Ω
    rw [← algHom_eq k t (IsScalarTower.toAlgHom k Ω E) (t' := algebraMap Ω E t) rfl, IsScalarTower.toAlgHom_apply,
      ← IsScalarTower.algebraMap_apply, ← nextCoeff_map (algebraMap L E).injective,
      (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic ((minpoly.monic hx).map _), gaussNorm_neg]
    classical
    rw [Multiset.sum_eq_sum_coe]
    refine sum_le k _ (gaussNorm_nonneg k t x) fun r _ => ?_
    obtain ⟨φ, hφ⟩ := exists_algHom_of_splits_of_aeval (F := L) (K := E)
      (fun y : Ω => ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩) (mem_aroots.1 (Multiset.coe_mem (x := r))).2
    exact hφ ▸ (algHom_eq k t (φ.restrictScalars k) (hs ▸ φ.commutes s) x).le
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (minpoly.natDegree_pos hx) hd
  rw [Algebra.normalizedTrace_minpoly, map_inv_natCast_smul (algebraMap L Ω) L k, gaussNorm_smul, map_neg, gaussNorm_neg, norm_inv]
  refine mul_le_mul (inv_anti₀ (by simpa using d.factorial_ne_zero) ?_) key (gaussNorm_nonneg ..) (by positivity)
  grw [hm, Nat.cast_mul, norm_mul, IsUltrametricDist.norm_natCast_le_one k m, mul_one]

theorem exists_bounded_ne_zero (Z : Submodule k Ω) [FiniteDimensional k Z] {z : Z} (hz : z ≠ 0) :
    ∃ f : Z →ₗ[k] k, f z ≠ 0 ∧ ∃ K, ∀ x : Z, ‖f x‖ ≤ K * gaussNorm k t x.1 := by
  classical
  obtain ⟨tr, _⟩ := ‹IsParameter k t›
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional k Z›
  let L := adjoin k⟮t⟯ (s : Set Ω)
  have : FiniteDimensional k⟮t⟯ L := finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have hL : Z ≤ (L.restrictScalars k).toSubmodule := hs ▸ Submodule.span_le.2 (subset_adjoin k⟮t⟯ _)
  let τ := (Algebra.normalizedTrace k⟮t⟯ Ω).restrictScalars k ∘ₗ .mulLeft k z.1⁻¹ ∘ₗ Z.subtype
  let e := RatFunc.algEquivOfTranscendental t tr
  let b := Module.finBasis k Z
  obtain ⟨⟨Q, hQ⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) fun i => e.symm (τ (b i))
  choose P hP using h
  have eq : (aeval t).toLinearMap ∘ₗ b.constr k P = .mulLeft k (aeval t Q) ∘ₗ k⟮t⟯.val.toLinearMap ∘ₗ τ := b.ext fun i => by
    have := congrArg (fun y => (e y).1) (hP i)
    simp only [Algebra.smul_def, map_mul, e.apply_symm_apply] at this
    simpa [e, -Module.Basis.constr_apply_fintype] using this
  replace eq (x : Z) : aeval t (b.constr k P x) = aeval t Q * algebraMap _ Ω (Algebra.normalizedTrace k⟮t⟯ Ω (z.1⁻¹ * x)) :=
    LinearMap.congr_fun eq x
  have : b.constr k P z = Q := transcendental_iff_injective.1 tr <| by
    rw [eq, inv_mul_cancel₀ (by simpa), ← map_one (algebraMap k⟮t⟯ Ω), Algebra.normalizedTrace_algebraMap_apply_eq_self]
    simp
  refine ⟨lcoeff k Q.natDegree ∘ₗ b.constr k P, ?_,
    gaussNorm k t (aeval t Q) * (‖((Module.finrank k⟮t⟯ L).factorial : k)‖⁻¹ * gaussNorm k t z.1⁻¹), fun x => ?_⟩
  · rw [LinearMap.comp_apply, this]
    simpa using nonZeroDivisors.ne_zero hQ
  have coeff := le_polynomialNorm one_pos (b.constr k P x) Q.natDegree
  rw [one_pow, mul_one, ← eq_of_forall (t := t) fun _ hv => apply_aeval hv _, eq] at coeff
  have deg := minpoly.natDegree_le (A := k⟮t⟯) (⟨z.1⁻¹ * x, L.mul_mem (L.inv_mem (hL z.2)) (hL x.2)⟩ : L)
  rw [minpoly_eq] at deg
  have := gaussNorm_nonneg k t (aeval t Q)
  refine coeff.trans ?_
  grw [gaussNorm_mul_le, normalizedTrace_le k t (s := AdjoinSimple.gen k t) (x := z.1⁻¹ * x) rfl deg, gaussNorm_mul_le]
  simp only [mul_assoc, le_rfl]

end GaussPoint

theorem exists_norm_apply_le [CharZero k] (Z : Submodule k Ω) [FiniteDimensional k Z] (f : Z →ₗ[k] k) :
    ∃ K > 0, ∀ x : Z, ‖f x‖ ≤ K * gaussNorm k t x.1 := by
  let W : Submodule k (Module.Dual k Z) :=
    { carrier := {f | ∃ K, ∀ x : Z, ‖f x‖ ≤ K * gaussNorm k t x.1}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨K, h⟩ ⟨K', h'⟩ => ⟨K + K', fun x => by grw [LinearMap.add_apply, norm_add_le, h, h', add_mul]⟩
      smul_mem' := fun c _ ⟨K, h⟩ => ⟨‖c‖ * K, fun x => by grw [LinearMap.smul_apply, norm_smul, h, mul_assoc]⟩ }
  have := Submodule.span_eq_top_of_ne_zero (s := (W : Set (Module.Dual k Z))) fun z hz =>
    (exists_bounded_ne_zero k t Z hz).imp fun _ => And.symm
  obtain ⟨K, h⟩ : f ∈ W := (W.span_eq ▸ this).ge trivial
  exact ⟨max K 1, by positivity, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (gaussNorm_nonneg ..))⟩

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
