import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
open Polynomial
namespace ArtinSoluble.CA
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem mem_range_of_flat [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Module.Flat A B] {K : Type} [Field K] [Algebra B K]
    [FaithfulSMul B K] [FaithfulSMul A B] (hB : ∀ P : Ideal A, P.IsPrime → (P.map (algebraMap A B)).IsRadical) {z : K}
    (hz : IsIntegral B z) {d : A} (d0 : d ≠ 0) (hd : algebraMap B K (algebraMap A B d) * z ∈ (algebraMap B K).range) :
    z ∈ (algebraMap B K).range := by
  have inj := FaithfulSMul.algebraMap_injective B K
  obtain ⟨J, hJ⟩ : ∃ J : K → Ideal A, ∀ z a, a ∈ J z ↔ algebraMap B K (algebraMap A B a) * z ∈ (algebraMap B K).range :=
    ⟨fun z => ⟨⟨⟨{a | algebraMap B K (algebraMap A B a) * z ∈ (algebraMap B K).range},
      fun ⟨u, a⟩ ⟨v, b⟩ => ⟨u + v, by simp [a, b, add_mul]⟩⟩, 0, by simp⟩,
      fun c _ ⟨u, a⟩ => ⟨algebraMap A B c * u, by simp [a, mul_assoc]⟩⟩, fun _ _ => .rfl⟩
  suffices 1 ∈ J z by simpa only [hJ, map_one, one_mul] using this
  by_contra h
  obtain ⟨z, ⟨hz, hd, h1⟩, H⟩ := exists_maximalFor_of_wellFoundedGT (fun z => IsIntegral B z ∧ d ∈ J z ∧ 1 ∉ J z) J
    ⟨z, hz, (hJ _ _).2 hd, h⟩
  have hP : (J z).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 h1, fun {a b} h => or_iff_not_imp_right.2 fun k => by
    have e a : a ∈ J (algebraMap B K (algebraMap A B b) * z) ↔ a * b ∈ J z := by simp only [hJ, map_mul, mul_assoc]
    have l a (h : a ∈ J z) := (e a).2 (Ideal.mul_mem_right _ _ h)
    exact H ⟨isIntegral_algebraMap.mul hz, l d hd, by rwa [e, one_mul]⟩ l ((e a).2 h)⟩
  have dK : algebraMap B K (algebraMap A B d) ≠ 0 := by simpa
  obtain ⟨r, hr, r0⟩ := SetLike.exists_of_lt <| Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors
    (I := (J z).map (Ideal.Quotient.mk (.span {d}))) <| Set.disjoint_left.2 fun x hx reg => by
      obtain ⟨x, hx', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
      obtain ⟨u, hu⟩ := (hJ _ _).1 hd
      obtain ⟨v, hv⟩ := (hJ _ _).1 hx'
      obtain ⟨n, a, y, e1, e2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := ![x, -d]) (x := ![u, v])
        (inj (by simp [Algebra.smul_def, hu, hv]; ring))
      obtain ⟨w, hw⟩ : algebraMap A B d ∣ u := (Finset.dvd_sum fun j _ => by
        rw [Algebra.smul_def]
        refine (_root_.map_dvd _ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (reg.1 _ ?_))).mul_right _
        simpa using congrArg (Ideal.Quotient.mk (.span {d})) (e2 j)).trans (e1 0).symm.dvd
      exact h1 ((hJ _ _).2 ⟨w, mul_left_cancel₀ dK (by rw [← map_mul, ← hw, hu]; simp)⟩)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hr a (h : a ∈ J z) : d ∣ r * a := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (Submodule.mem_annihilator.1 hr _ (Ideal.mem_map_of_mem _ h))
  have key a (h : a ∈ J z) : ∃ s ∈ J z, r * a = d * s := by
    obtain ⟨s, hs⟩ := hr a h
    obtain ⟨u, hu⟩ := (hJ _ _).1 h
    obtain ⟨F, m, e⟩ := hz
    have e := scaleRoots_eval₂_eq_zero _ e (s := algebraMap A B a)
    rw [← hu, eval₂_at_apply, map_eq_zero_iff _ inj, eval_eq_sum_range, Finset.sum_range_succ, natDegree_scaleRoots,
      coeff_scaleRoots_natDegree, m.leadingCoeff, one_mul] at e
    have hm : u ∈ (J z).map (algebraMap A B) := hB _ hP ⟨F.natDegree, by
      rw [eq_neg_of_add_eq_zero_right e]
      refine neg_mem (sum_mem fun i hi => Ideal.mul_mem_right _ _ ?_)
      rw [coeff_scaleRoots]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_map_of_mem _ h) _ (by simpa using hi))⟩
    have : (J z).map (algebraMap A B) ≤ Submodule.comap (LinearMap.mulLeft B (algebraMap A B r)) (Ideal.span {algebraMap A B d}) :=
      Ideal.map_le_iff_le_comap.2 fun a h => Ideal.mem_span_singleton.2 (by simpa using _root_.map_dvd (algebraMap A B) (hr a h))
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (this hm)
    refine ⟨s, (hJ _ _).2 ⟨w, mul_left_cancel₀ dK ?_⟩, hs⟩
    rw [← map_mul, ← hw, LinearMap.mulLeft_apply, map_mul, hu]
    simp only [← mul_assoc, ← map_mul, hs]
  have (n : ℕ) : ∃ s ∈ J z, d * r ^ n = d ^ n * s := by
    induction n with
    | zero => exact ⟨d, hd, by simp⟩
    | succ n ih => obtain ⟨a, h, e⟩ := ih; exact (key a h).imp fun s k => ⟨k.1, by linear_combination r * e + d ^ n * k.2⟩
  exact r0 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (dvd_of_pow_dvd d0 d0 fun n => (this n).imp fun _ h => h.2))

def NormalMod (J : Ideal B) : Prop := J.IsPrime ∧ IsIntegrallyClosed (B ⧸ J)

theorem normalMod_ker {D : Type} [CommRing D] [IsDomain D] [IsIntegrallyClosed D] {f : B →+* D} (h : Function.Surjective f) :
    NormalMod (RingHom.ker f) := ⟨RingHom.ker_isPrime f, .of_equiv (f.quotientKerEquivOfSurjective h).symm⟩

theorem NormalMod.of_sup [IsNoetherianRing B] [Module.Flat A B] {J : Ideal A} [J.IsPrime] {u : A}
    (hj : algebraMap A B u ∈ Ideal.jacobson ⊥) (h : NormalMod ((.span {u} ⊔ J : Ideal A).map (algebraMap A B))) :
    NormalMod (J.map (algebraMap A B)) := by
  by_cases hu : u ∈ J
  · rwa [sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 hu)] at h
  have r1 : IsSMulRegular (A ⧸ J) u := fun a b e => mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.1 hu)
    (by simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using e)
  have r2 := (((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B J).restrictScalars A).toLinearEquiv.isSMulRegular_congr u).2 (r1.lTensor B)
  have r3 : Ideal.Quotient.mk (J.map (algebraMap A B)) (algebraMap A B u) ∈ nonZeroDivisors _ :=
    mem_nonZeroDivisors_iff_left.2 fun x e => r2.right_eq_zero_of_smul ((Algebra.smul_def _ _).trans e)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at h
  generalize J.map (algebraMap A B) = P at h r3
  generalize algebraMap A B u = v at h r3 hj
  obtain ⟨_, _⟩ := h
  have le : P ≤ .span {v} ⊔ P := le_sup_right
  have hk : ∀ a, Ideal.Quotient.factor le a = 0 ↔ Ideal.Quotient.mk P v ∣ a := Ideal.Quotient.mk_surjective.forall.2 fun a => by
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton]
  have j : Ideal.span {Ideal.Quotient.mk P v} ≤ Ideal.jacobson ⊥ := (Ideal.span_singleton_le_iff_mem _).2 <|
    Ideal.mem_jacobson_bot.2 (Ideal.Quotient.mk_surjective.forall.2 fun a => (Ideal.mem_jacobson_bot.1 hj a).map (Ideal.Quotient.mk P))
  have := IsHausdorff.of_le_jacobson _ (B ⧸ P) j
  have := isDomain_of_reduction _ _ hk r3
  exact ⟨(Ideal.Quotient.isDomain_iff_prime _).1 this, isIntegrallyClosed_of_reduction _ (Ideal.Quotient.factor_surjective le) _ hk j⟩

open IsLocalRing in
theorem isIntegrallyClosed_of_fibre [IsNoetherianRing B] [Module.Flat A B] [IsLocalRing A] {V : Type} [CommRing V] [IsDomain V]
    [IsLocalRing V] {v : V} (hv : maximalIdeal V = .span {v}) {n : ℕ} (e : A ≃+* MvPowerSeries (Fin n) V)
    (hj : (maximalIdeal A).map (algebraMap A B) ≤ Ideal.jacobson ⊥) (h : NormalMod ((maximalIdeal A).map (algebraMap A B))) :
    IsIntegrallyClosed B := by
  let P (D : Type) [CommRing D] := ∀ f : A →+* D, Function.Surjective f → NormalMod ((RingHom.ker f).map (algebraMap A B))
  have step {D D' : Type} [CommRing D] [CommRing D'] [IsDomain D] [IsDomain D'] (g : D →+* D') (hg : Function.Surjective g) (u : D)
      (hu : RingHom.ker g = .span {u}) (h : P D') : P D := fun f hf => by
    obtain ⟨u, rfl⟩ := hf u
    have := RingHom.ker_isPrime f
    have k : RingHom.ker (g.comp f) = .span {u} ⊔ RingHom.ker f := by
      rw [← Ideal.comap_map_of_surjective' f hf, Ideal.map_span, Set.image_singleton, ← hu]; rfl
    exact .of_sup (hj (Ideal.mem_map_of_mem _ (le_maximalIdeal (RingHom.ker_ne_top (g.comp f))
      (k.ge (Ideal.mem_sup_left (Ideal.mem_span_singleton_self u)))))) (k ▸ h (g.comp f) (hg.comp hf))
  have iso {D D' : Type} [CommRing D] [CommRing D'] (g : D ≃+* D') (h : P D') : P D := fun f hf =>
    RingHom.ker_equiv_comp f g ▸ h (g.toRingHom.comp f) (g.surjective.comp hf)
  have (n : ℕ) : P (MvPowerSeries (Fin n) V) := by
    induction n with
    | zero => exact iso (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv (step _ residue_surjective v (ker_residue.trans hv)
        fun f hf => by rwa [ker_eq_maximalIdeal f hf])
    | succ n ih => exact iso (MvPowerSeries.finSuccEquiv V n).toRingEquiv (step _ PowerSeries.constantCoeff_surj PowerSeries.X
        (by ext; simp [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]) ih)
  have := this n e e.surjective
  rw [RingHom.ker_coe_equiv, Ideal.map_bot] at this
  exact this.2.of_equiv (RingEquiv.quotientBot B)

variable [IsDomain A] [IsDomain B] [IsIntegrallyClosed A] [FaithfulSMul A B] [Module.Finite A B] [CharZero A]
attribute [local instance] FractionRing.liftAlgebra

variable (A B) in
theorem exists_generic_generator : ∃ (θ : B) (F : A[X]), aeval θ F = 0 ∧ aeval θ (derivative F) ≠ 0 ∧
    ∀ b : B, ∃ c : A, c ≠ 0 ∧ ∃ Q : A[X], aeval θ Q = c • b := by
  have inj := IsFractionRing.injective B (FractionRing B)
  obtain ⟨x, hx⟩ := Field.exists_primitive_element (FractionRing A) (FractionRing B)
  obtain ⟨⟨θ, _, c, hc, rfl⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) x
  have top : Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) θ} = ⊤ := by
    rw [eq_top_iff, ← Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic x) hx]
    refine Algebra.adjoin_singleton_le ((Submodule.smul_mem_iff (Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) θ}).toSubmodule
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing A) hc)).1 (Algebra.subset_adjoin ?_))
    rw [Set.mem_singleton_iff, ← e, algebraMap_smul, Algebra.smul_def, mul_comm]; rfl
  refine ⟨θ, minpoly A θ, minpoly.aeval _ _, fun h => ?_, fun b => ?_⟩
  · refine (Algebra.IsSeparable.isSeparable (FractionRing A) (algebraMap B (FractionRing B) θ)).aeval_derivative_ne_zero
      (minpoly.aeval (FractionRing A) (algebraMap B (FractionRing B) θ)) ?_
    rw [minpoly.isIntegrallyClosed_eq_field_fractions _ _ (Algebra.IsIntegral.isIntegral (R := A) θ), derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply, h, map_zero]
  · obtain ⟨c, h⟩ := multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors A) (FractionRing A) _ (algebraMap B _ b) (top.ge trivial)
    obtain ⟨Q, h⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
    exact ⟨c, nonZeroDivisors.coe_ne_zero c, Q, inj (by rw [← aeval_algebraMap_apply, h]; exact (map_smul (IsScalarTower.toAlgHom A B (FractionRing B)) c.1 b).symm)⟩

theorem derivative_mul_mem {θ : B} {F : A[X]} (hF : aeval θ F = 0) {s : Set B} (hs : Submodule.span A s = ⊤)
    (h : ∀ b ∈ s, ∃ c : A, c ≠ 0 ∧ ∃ Q : A[X], aeval θ Q = c • b) {z : FractionRing B} (hz : IsIntegral B z) :
    algebraMap B _ (aeval θ (derivative F)) * z ∈ (algebraMap B (FractionRing B)).range := by
  have hθ := Algebra.IsIntegral.isIntegral (R := A) θ
  have top : Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) θ} = ⊤ := by
    refine Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic _) (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    suffices ⊤ ≤ ((Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) θ}).toSubmodule.restrictScalars A).comap
        (IsScalarTower.toAlgHom A B (FractionRing B)).toLinearMap from
      div_mem (IntermediateField.algebra_adjoin_le_adjoin _ _ (@this a trivial)) (IntermediateField.algebra_adjoin_le_adjoin _ _ (@this b trivial))
    refine hs.ge.trans (Submodule.span_le.2 fun b hb => ?_)
    obtain ⟨c, c0, Q, e⟩ := h b hb
    have := aeval_mem_adjoin_singleton (FractionRing A) (p := Q.map (algebraMap A _)) (algebraMap B (FractionRing B) θ)
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, e, ← IsScalarTower.toAlgHom_apply A B _ (c • b), map_smul,
      ← algebraMap_smul (FractionRing A)] at this
    exact (Submodule.smul_mem_iff (Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) θ}).toSubmodule
      (show algebraMap A (FractionRing A) c ≠ 0 by simpa using c0)).1 this
  have := (traceForm_dualSubmodule_adjoin A (FractionRing A) top hθ.algebraMap).le (x := z) fun y hy =>
    Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace
      ((isIntegral_trans z hz).mul (adjoin_le_integralClosure hθ.algebraMap hy))))
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 this
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ hy
  obtain ⟨G, rfl⟩ := minpoly.isIntegrallyClosed_dvd hθ hF
  rw [minpoly.isIntegrallyClosed_eq_field_fractions _ _ hθ, derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply,
    aeval_algebraMap_apply]
  by_cases k : algebraMap B (FractionRing B) (aeval θ (derivative (minpoly A θ))) = 0
  · rw [k]; simp
  exact ⟨aeval θ (G * Q), by simp; field_simp⟩

end ArtinSoluble.CA
