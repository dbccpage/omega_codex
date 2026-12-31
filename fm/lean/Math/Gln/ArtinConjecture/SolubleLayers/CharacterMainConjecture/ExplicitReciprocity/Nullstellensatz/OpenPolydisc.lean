import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
namespace ArtinSoluble.C.Rec.Null
open MvPolynomial IsLocalRing
variable {O L σ : Type} [CommRing O] [CommRing L] [Algebra O L] {F : MvPolynomial σ O} {n : ℕ}

theorem hom_ind (P : ℕ → MvPolynomial σ O → Prop) (h : F.IsHomogeneous n) (h0 : ∀ n, P n 0) (hC : ∀ c, P 0 (.C c))
    (ha : ∀ n F G, P n F → P n G → P n (F + G)) (hX : ∀ n F i, P n F → P (n + 1) (F * X i)) : P n F := by
  have (d : σ →₀ ℕ) (c : O) : P d.degree (monomial d c) := by
    induction d using Finsupp.induction₂ with
    | zero => exact hC c
    | add_single i k d _ hk ih =>
      rw [monomial_add_single, map_add, Finsupp.degree_single]
      clear hk
      induction k with
      | zero => simpa using ih
      | succ k ih => rw [pow_succ, ← mul_assoc]; exact hX _ _ _ ih
  rw [F.as_sum]
  refine Finset.sum_induction _ _ (ha n) (h0 n) fun d hd => ?_
  obtain rfl : d.degree = n := by_contra fun e => mem_support_iff.1 hd (h.coeff_eq_zero e)
  exact this _ _

theorem aeval_lin (h : F.IsHomogeneous n) (a : σ → O) (l : σ → Polynomial L) (h1 : ∀ i, (l i).natDegree ≤ 1)
    (h2 : ∀ i, (l i).coeff 1 = algebraMap O L (a i)) :
    (aeval l F).natDegree ≤ n ∧ (aeval l F).coeff n = algebraMap O L (eval a F) := by
  refine hom_ind (fun n F => (aeval l F).natDegree ≤ n ∧ (aeval l F).coeff n = algebraMap O L (eval a F)) h
    (by simp) (by simp) (fun n F G h k => ?_) fun n F i h => ?_
  · simp [h.2, k.2, Polynomial.natDegree_add_le_of_degree_le h.1 k.1]
  · simp [Polynomial.natDegree_mul_le_of_le h.1 (h1 i), Polynomial.coeff_mul_add_eq_of_natDegree_le h.1 (h1 i), h.2, h2]

theorem aeval_cone (h : F.IsHomogeneous n) (x : σ → L) :
    aeval (fun i => Polynomial.monomial 1 (x i)) F = Polynomial.monomial n (aeval x F) :=
  hom_ind (fun n F => aeval (fun i => Polynomial.monomial 1 (x i)) F = Polynomial.monomial n (aeval x F)) h
    (by simp) (by simp) (fun n F G h k => by simp [h, k]) fun n F i h => by simp [h, Polynomial.monomial_mul_monomial]

variable [IsDomain O] [ValuationRing O] [IsDomain L] [FaithfulSMul O L]

theorem exists_prim {x : σ → L} (h : ¬ AlgebraicIndependent O fun i => Polynomial.monomial 1 (x i)) :
    ∃ (n : ℕ) (F : MvPolynomial σ O), F.IsHomogeneous n ∧ aeval x F = 0 ∧ map (residue O) F ≠ 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨G, hG, h0⟩ := h
  obtain ⟨d, hd, hm⟩ := G.support.exists_max_image (fun d => Ideal.span {G.coeff d}) (support_nonempty.2 h0)
  obtain ⟨F, hF⟩ := (CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff (G.coeff d) G).2 fun e => by
    by_cases he : e ∈ G.support
    · exact Ideal.span_singleton_le_span_singleton.1 (hm e he)
    · simp [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 he]
  rw [CompatibilityTheory.MvPolynomial.mem_support_iff] at hd
  have h1 : F.coeff d = 1 := mul_left_cancel₀ hd (by rw [← CompatibilityTheory.MvPolynomial.coeff_C_mul, ← hF, mul_one])
  have h2 : aeval (fun i => Polynomial.monomial 1 (x i)) F = 0 := by rw [hF] at hG; simpa [hd] using hG
  refine ⟨d.degree, homogeneousComponent _ F, homogeneousComponent_isHomogeneous _ _, ?_, fun e => ?_⟩
  · rw [← F.sum_homogeneousComponent, map_sum] at h2
    have h3 : d.degree ≤ F.totalDegree := le_totalDegree (by simp [h1])
    simpa [aeval_cone (homogeneousComponent_isHomogeneous _ _), Polynomial.coeff_monomial, h3] using
      congrArg (·.coeff d.degree) h2
  · simpa [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, h1] using congrArg (coeff d) e

theorem normalise [Infinite (ResidueField O)] (n : ℕ) (x : Fin n → L) :
    ∃ (d : ℕ) (y : MvPolynomial (Fin d) O →ₐ[O] Polynomial L), Function.Injective y ∧
      ∀ i, y.toRingHom.IsIntegralElem (Polynomial.monomial 1 (x i)) := by
  induction n with
  | zero => exact ⟨0, aeval 0, algebraicIndependent_empty_type_iff.2 (FaithfulSMul.algebraMap_injective _ _), nofun⟩
  | succ n ih =>
    by_cases h : AlgebraicIndependent O fun i => Polynomial.monomial 1 (x i)
    · exact ⟨_, _, h, fun i => by
        simpa using (aeval (R := O) fun i => Polynomial.monomial 1 (x i)).toRingHom.isIntegralElem_map (x := X i)⟩
    obtain ⟨m, F, hF, hx, h0⟩ := exists_prim h
    obtain ⟨a, ha⟩ : ∃ a, eval a (map (residue O) (F * X 0)) ≠ 0 := by
      by_contra! e
      exact mul_ne_zero h0 (X_ne_zero 0) (MvPolynomial.funext fun a => by simpa using e a)
    obtain ⟨a, rfl⟩ := residue_surjective.comp_left a
    rw [eval_map, ← eval₂_comp, residue_ne_zero_iff_isUnit, map_mul, eval_X, IsUnit.mul_iff] at ha
    obtain ⟨u, hu⟩ := ha.1.exists_left_inv
    obtain ⟨v, hv⟩ := ha.2.exists_right_inv
    obtain ⟨d, y, hy, hi⟩ := ih fun i => x i.succ - a i.succ • v • x 0
    refine ⟨d, y, hy, fun i => ?_⟩
    let _ := y.toRingHom.toAlgebra
    have : IsScalarTower O (MvPolynomial (Fin d) O) (Polynomial L) := .of_algHom y
    let A := integralClosure (MvPolynomial (Fin d) O) (Polynomial L)
    have hb : ∀ i, Polynomial.monomial 1 (x i - a i • v • x 0) ∈ A := Fin.cases (by simp [smul_smul, hv]) hi
    let l i : Polynomial A := .C (algebraMap O A (a i)) * .X + .C ⟨_, hb i⟩
    let z := Polynomial.monomial 1 (v • x 0)
    have hl i : a i • z + Polynomial.monomial 1 (x i - a i • v • x 0) = Polynomial.monomial 1 (x i) := by
      rw [Polynomial.smul_monomial, ← map_add, add_sub_cancel]
    have hl' i : (Polynomial.aeval z).restrictScalars O (l i) = Polynomial.monomial 1 (x i) := by
      rw [← hl, Algebra.smul_def (a i) z, AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    obtain ⟨h1, h2⟩ := aeval_lin (hF.C_mul u) a l (fun _ => Polynomial.natDegree_linear_le) (by simp [l])
    have hz : IsIntegral A z := ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ h1 (by rw [h2]; simp only [eval_mul, eval_C, hu, map_one]), by
      change (Polynomial.aeval z).restrictScalars O _ = 0
      rw [comp_aeval_apply]
      simp only [hl', map_mul, aeval_cone hF, hx, map_zero, mul_zero]⟩
    rw [← hl]
    exact ((isIntegral_trans (R := MvPolynomial (Fin d) O) z hz).smul (a i)).add (hb i)

variable (hs : ∀ P : Polynomial O, P.Monic → P.Splits)
include hs

theorem infinite_residue : Infinite (ResidueField O) := by
  have : IsAlgClosed (ResidueField O) := .of_exists_root _ fun P m i => by
    obtain ⟨Q, rfl, -, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := residue O)
      (Polynomial.map_surjective _ residue_surjective P) m
    exact ((hs Q hQ).map _).exists_eval_eq_zero (Polynomial.degree_pos_of_irreducible i).ne'
  infer_instance

omit [FaithfulSMul O L] in
theorem lift_integral (d : ℕ) [Algebra (MvPolynomial (Fin d) O) L] [IsScalarTower O (MvPolynomial (Fin d) O) L]
    [FaithfulSMul (MvPolynomial (Fin d) O) L] [Algebra.IsIntegral (MvPolynomial (Fin d) O) L]
    (ψ : L →ₐ[O] ResidueField O) : ∃ φ : L →ₐ[O] O, ∀ z, residue O (φ z) = ψ z := by
  have ic (d : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin d) O) := by
    induction d with
    | zero => exact .of_equiv (isEmptyRingEquiv O (Fin 0)).symm
    | succ d _ => exact .of_equiv (MvPolynomial.finSuccEquiv O d).toRingEquiv.symm
  set R := MvPolynomial (Fin d) O
  choose b hb using fun i => residue_surjective (ψ (algebraMap R L (X i)))
  have e : ψ.comp (IsScalarTower.toAlgHom O R L) = (Algebra.ofId O _).comp (aeval b) := algHom_ext fun i => by simp [R, ← hb]
  have := RingHom.ker_isPrime ψ
  have := RingHom.ker_isPrime (eval b)
  obtain ⟨Q, h1, h2, h3⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker (eval b)) (q := (RingHom.ker ψ).under R)
    (RingHom.ker ψ) fun r (hr : eval b r = 0) => by simpa [R, hr] using congrArg (· r) e
  have hQ (r : R) : algebraMap R (L ⧸ Q) r = 0 ↔ eval b r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.trans (Q.mem_of_liesOver (RingHom.ker (eval b)) r).symm
  have e' : algebraMap R (L ⧸ Q) = (algebraMap O _).comp (eval b) := RingHom.ext fun r => by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply O R (L ⧸ Q), ← sub_eq_zero, ← map_sub, hQ]; simp [R]
  have bij : Function.Bijective (Algebra.ofId O (L ⧸ Q)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun z => ?_⟩
    · rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply O R (L ⧸ Q), hQ] at hc; simpa [R] using hc
    obtain ⟨P, m, hP⟩ := Algebra.IsIntegral.isIntegral (R := R) z
    rw [e', ← Polynomial.eval₂_map, (hs _ (m.map _)).eq_prod_roots_of_monic (m.map _), Polynomial.eval₂_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at hP
    obtain ⟨a, -, ha⟩ := hP
    exact ⟨a, (sub_eq_zero.1 (by simpa using ha)).symm⟩
  refine ⟨(AlgEquiv.ofBijective _ bij).symm.toAlgHom.comp (Ideal.Quotient.mkₐ O Q), fun z => ?_⟩
  exact (ψ.commutes _).symm.trans ((RingHom.sub_mem_ker_iff ψ).1
    (h1 (Ideal.Quotient.eq.1 ((AlgEquiv.ofBijective _ bij).apply_symm_apply (Ideal.Quotient.mk Q z)))))

theorem lift_point [Finite σ] (ψ : L →ₐ[O] ResidueField O) (x : σ → L) :
    ∃ a : σ → O, (∀ i, residue O (a i) = ψ (x i)) ∧ ∀ F, aeval x F = 0 → eval a F = 0 := by
  have := infinite_residue hs
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option σ)
  obtain ⟨d, y, hy, hi⟩ := normalise (O := O) n fun i => (e.symm i).elim 1 x
  let _ := y.toRingHom.toAlgebra
  have : IsScalarTower O (MvPolynomial (Fin d) O) (Polynomial L) := .of_algHom y
  let A := integralClosure (MvPolynomial (Fin d) O) (Polynomial L)
  have : FaithfulSMul (MvPolynomial (Fin d) O) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ h => hy (congrArg Subtype.val h)
  have (i : Option σ) : ∃ t : A, t.1 = .C (i.elim 1 x) * .X := ⟨⟨_, hi (e i)⟩, by simp [Polynomial.C_mul_X_eq_monomial]⟩
  choose t ht using this
  obtain ⟨φ, hφ⟩ := lift_integral hs (L := A) d ((Polynomial.aevalTower ψ 1).comp (A.val.restrictScalars O))
  have r i : residue O (φ (t i)) = ψ (i.elim 1 x) := by simp [hφ, ht]
  obtain ⟨u, hu⟩ := ((residue_ne_zero_iff_isUnit (φ (t none))).1 (by simp [r])).exists_right_inv
  have ru : residue O u = 1 := by simpa [r] using congrArg (residue O) hu
  let a i := u * φ (t (some i))
  have ha i : φ (t (some i)) = φ (t none) * a i := by rw [← mul_assoc, hu, one_mul]
  refine ⟨a, by simp [a, r, ru], fun F => ?_⟩
  obtain ⟨k, w, h1, h2⟩ : ∃ (k : ℕ) (w : A), w.1 = .X ^ k * .C (aeval x F) ∧ φ w = φ (t none) ^ k * eval a F := by
    induction F using MvPolynomial.induction_on with
    | C c => exact ⟨0, algebraMap O A c, by simp [Subalgebra.coe_algebraMap], by simp⟩
    | add F G h h' =>
      obtain ⟨k, w, h1, h2⟩ := h
      obtain ⟨k', w', h3, h4⟩ := h'
      exact ⟨k + k', t none ^ k' * w + t none ^ k * w', by simp [ht, h1, h3]; ring, by simp [h2, h4]; ring⟩
    | mul_X F i h =>
      obtain ⟨k, w, h1, h2⟩ := h
      exact ⟨k + 1, w * t (some i), by simp [ht, h1]; ring, by simp [h2, ha]; ring⟩
  intro h
  obtain rfl : w = 0 := by simpa [h] using h1
  simpa [left_ne_zero_of_mul_eq_one hu] using h2

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Algebra R O] [IsLocalHom (algebraMap R O)] [Finite σ]

open TensorProduct in
theorem exists_mem (J : Ideal (MvPolynomial σ R))
    (h : ∀ a : σ → O, (∀ i, a i ∈ maximalIdeal O) → ∃ F ∈ J, aeval a F ≠ 0) :
    ∃ c ≠ 0, ∃ F, constantCoeff F = 1 ∧ .C c * F ∈ J := by
  by_contra! H
  let S : Submonoid (MvPolynomial σ R) :=
    { carrier := {G | ∃ c ≠ 0, ∃ F, constantCoeff F = 1 ∧ .C c * F = G}
      one_mem' := ⟨1, one_ne_zero, 1, by simp, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c, hc, F, hF, rfl⟩ ⟨d, hd, G, hG, rfl⟩
        exact ⟨c * d, mul_ne_zero hc hd, F * G, by simp [hF, hG], by rw [map_mul]; ring⟩ }
  obtain ⟨P, _, hJ, hP⟩ := J.exists_le_prime_disjoint S
    (Set.disjoint_right.2 fun _ ⟨c, hc, F, hF, e⟩ => e ▸ H c hc F hF)
  let B := MvPolynomial σ R ⧸ P
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).2 <| (injective_iff_map_eq_zero _).2 fun c hc =>
    by_contra fun e => Set.disjoint_left.1 hP (Ideal.Quotient.eq_zero_iff_mem.1 hc) ⟨c, e, 1, by simp, by simp⟩
  have : Module.Flat R B := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 (Module.isTorsionFree_iff_faithfulSMul.2 this))
  let ψ : O ⊗[R] B →ₐ[O] ResidueField O := Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (Ideal.Quotient.liftₐ P (aeval 0) fun F hF => by
      rw [aeval_zero, IsScalarTower.algebraMap_apply R O]
      refine (residue_eq_zero_iff _).2 fun u => ?_
      obtain ⟨v, hv⟩ := (isUnit_of_map_unit _ _ u).exists_left_inv
      exact Set.disjoint_left.1 hP (P.mul_mem_left (.C v) hF) ⟨1, one_ne_zero, .C v * F, by simp [hv], by simp⟩)
    fun _ _ => .all _ _
  have := RingHom.ker_isPrime ψ
  obtain ⟨Q, h1, h2, h3⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := (RingHom.ker ψ).under O) (RingHom.ker ψ) bot_le
  have : FaithfulSMul O (O ⊗[R] B ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    (injective_iff_map_eq_zero _).2 fun c hc => (Q.mem_of_liesOver ⊥ c).2 (Ideal.Quotient.eq_zero_iff_mem.1 hc)
  let j := ((Ideal.Quotient.mkₐ R Q).comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R P)
  obtain ⟨a, h4, h5⟩ := lift_point hs (Ideal.Quotient.liftₐ Q ψ fun _ h => h1 h) (j ∘ X)
  obtain ⟨F, hF, ne⟩ := h a fun i => by
    rw [← residue_eq_zero_iff, h4]
    change ψ (1 ⊗ₜ _) = 0
    rw [Algebra.TensorProduct.lift_tmul]
    exact mul_eq_zero_of_right _ (aeval_X 0 i)
  refine ne ((eval_map _ _ _).symm.trans (h5 _ ?_))
  rw [aeval_map_algebraMap, ← aeval_unique, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.2 (hJ hF), map_zero]

theorem exists_rel {τ : Type} [Finite τ] (u v : τ → MvPolynomial σ R)
    (h : ∀ (a : σ → O) (z : τ → O), (∀ i, a i ∈ maximalIdeal O) → (∀ k, z k ∈ maximalIdeal O) →
      ∃ k, aeval a (u k) ≠ aeval a (v k) * z k) :
    ∃ F : MvPolynomial (σ ⊕ τ) R, constantCoeff F = 1 ∧ ∀ (V : Type) [CommRing V] [IsDomain V] (φ : MvPolynomial σ R →+* V)
      (z : τ → V), (∀ k, φ (v k) ≠ 0) → (∀ k, φ (u k) = φ (v k) * z k) → eval₂ (φ.comp MvPolynomial.C) (Sum.elim (φ ∘ X) z) F = 0 := by
  obtain ⟨c, hc, F, h1, hF⟩ := exists_mem hs (σ := σ ⊕ τ)
    (.span (.range fun k => rename .inl (u k) - rename .inl (v k) * X (.inr k))) fun a ha => by
      obtain ⟨k, hk⟩ := h (a ∘ .inl) (a ∘ .inr) (fun _ => ha _) fun _ => ha _
      exact ⟨_, Ideal.subset_span ⟨k, rfl⟩, by simpa [aeval_rename, sub_eq_zero] using hk⟩
  refine ⟨F, h1, fun V _ _ φ z hv hz => ?_⟩
  have := RingHom.ker_isPrime φ
  let A := Localization.AtPrime (RingHom.ker φ)
  let α := algebraMap (MvPolynomial σ R) A
  have (k : τ) : α (v k) ∣ α (u k) := (IsLocalization.map_units A (⟨v k, hv k⟩ : (RingHom.ker φ).primeCompl)).dvd
  choose w hw using this
  let E := eval₂Hom (α.comp MvPolynomial.C) (Sum.elim (α ∘ X) w)
  have e (G) : E (rename .inl G) = α G := by
    rw [coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inl, ← eval₂_comp_left, eval₂_eta]
  have h0 : E (.C c * F) = 0 := (Ideal.span_le (I := RingHom.ker E)).2 (by rintro _ ⟨k, rfl⟩; simp [e, hw, show E (X (.inr k)) = w k from eval₂_X ..]) hF
  have h2 : E F = 0 := by simpa [E, α, hc] using h0
  let β : A →+* FractionRing V := IsLocalization.lift (M := (RingHom.ker φ).primeCompl) (g := (algebraMap V _).comp φ)
    fun y => .mk0 _ (by simpa using show φ y ≠ 0 from y.2)
  have hβ (G) : β (α G) = algebraMap V _ (φ G) := IsLocalization.lift_eq _ _
  have : β.comp E = (algebraMap V _).comp (eval₂Hom (φ.comp MvPolynomial.C) (Sum.elim (φ ∘ X) z)) := by
    refine ringHom_ext (by simp [E, hβ]) (Sum.rec (by simp [E, hβ]) fun k => ?_)
    simpa [E, hβ, hz, hv] using (congrArg β (hw k)).symm
  exact IsFractionRing.to_map_eq_zero_iff.1 ((congrArg (· F) this).symm.trans (by simp [h2]))

omit hs in
theorem splits (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [IsAlgClosed K] (P : Polynomial O) (m : P.Monic) : P.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective O K) (IsAlgClosed.splits _) fun a ha =>
    IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, by rw [← Polynomial.eval_map]; exact Polynomial.isRoot_of_mem_roots ha⟩

end ArtinSoluble.C.Rec.Null
