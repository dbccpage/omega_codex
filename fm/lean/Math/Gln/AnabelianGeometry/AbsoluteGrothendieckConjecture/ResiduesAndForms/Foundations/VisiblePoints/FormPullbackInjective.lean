import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.FormPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.DifferentialForm

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem forms_der_aeval {K F M : Type*} [CommRing K] [Field F] [Algebra K F] [AddCommGroup M]
    [Module F M] [Module K M] [IsScalarTower K F M] (ε : Derivation K F M) (A : Subalgebra K F)
    (hA : ∀ a ∈ A, ε a = 0) (z : F) (q : Polynomial A) :
    ε (Polynomial.aeval z q) = Polynomial.aeval z (Polynomial.derivative q) • ε z := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_smul]
    exact hA _ a.2
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_smul]
  | monomial n a _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Derivation.leibniz,
      Derivation.leibniz_pow, Polynomial.derivative_C_mul_X_pow, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    have ha : ε (algebraMap A F a) = 0 := hA _ a.2
    rw [ha, smul_zero, add_zero, map_mul, map_natCast, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]

theorem forms_der_alg {K F M : Type*} [CommRing K] [Field F] [CharZero F] [Algebra K F]
    [AddCommGroup M] [Module F M] [Module K M] [IsScalarTower K F M] (ε : Derivation K F M)
    (A : Subalgebra K F) (hA : ∀ a ∈ A, ε a = 0) (z : F) (hz : IsAlgebraic A z) : ε z = 0 := by
  classical
  have hinj : Function.Injective (algebraMap A F) := Subtype.val_injective
  have : CharZero A := (RingHom.charZero_iff hinj).mpr inferInstance
  have hex : ∃ n, ∃ q : Polynomial A, q ≠ 0 ∧ Polynomial.aeval z q = 0 ∧ q.natDegree = n := by
    obtain ⟨q, hq0, hq⟩ := hz
    exact ⟨_, q, hq0, hq, rfl⟩
  obtain ⟨q, hq0, hq, hqn⟩ := Nat.find_spec hex
  have hn : q.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hq
    have hc : q.coeff 0 = 0 := hinj (by rw [hq, map_zero])
    exact hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  have hd : Polynomial.aeval z (Polynomial.derivative q) ≠ 0 := by
    intro h0
    exact Nat.find_min hex (hqn ▸ Polynomial.natDegree_derivative_lt hn)
      ⟨Polynomial.derivative q, Polynomial.derivative_ne_zero.mpr hn, h0, rfl⟩
  have e := forms_der_aeval ε A hA z q
  rw [hq, map_zero] at e
  rw [← inv_smul_smul₀ hd (ε z), ← e, smul_zero]

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

theorem forms_charZero (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] : CharZero HH := by
  have : CharZero (GaussCompletion K d) :=
    (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  exact charZero_of_injective_algebraMap (algebraMap (GaussCompletion K d) HH).injective

theorem forms_der_mul (hK : isDiscretelyValuedNorm K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH]
    (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (y : Y) (k : Fin (d + 1))
    (hk : D' 0 (u y k) ≠ 0) (δ : Derivation K (pointFunctionField K HH (u y)) HH) (f : pointFunctionField K HH (u y)) :
    δ f = δ (coordinateGenerator K HH (u y) k) / D' 0 (u y k) * D' 0 (f : HH) := by
  have : CharZero HH := forms_charZero K d HH
  let δ0 := restrictedDerivation (u y) (D' 0) (pullbackDerivation_algebraMap_eq_zero D' h.1 hKH 0)
  have hδ0 : ∀ g : pointFunctionField K HH (u y), δ0 g = D' 0 (g : HH) := fun _ => rfl
  set c : HH := δ (coordinateGenerator K HH (u y) k) / D' 0 (u y k)
  let ε : Derivation K (pointFunctionField K HH (u y)) HH := δ - c • δ0
  have hε : ∀ g, ε g = δ g - c * D' 0 (g : HH) := fun g => by
    simp only [ε, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply, hδ0,
      smul_eq_mul]
  set bb : pointFunctionField K HH (u y) := coordinateGenerator K HH (u y) k
  have hbb : (bb : HH) = u y k := rfl
  have hεb : ε bb = 0 := by
    rw [hε, hbb]
    simp only [c]
    field_simp
    ring
  have hA : ∀ a ∈ Algebra.adjoin K ({bb} : Set (pointFunctionField K HH (u y))), ε a = 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      rw [hz, hεb]
    | algebraMap r => exact ε.map_algebraMap r
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  have hbtr : Transcendental K bb := by
    intro halg
    apply hk
    have e := forms_der_alg δ0 ⊥ (fun a ha => by
      obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp ha
      exact δ0.map_algebraMap r) bb
      (halg.extendScalars (algebraMap K (⊥ : Subalgebra K (pointFunctionField K HH (u y)))).injective)
    rw [hδ0] at e
    exact e
  have hind : AlgebraicIndependent K (fun _ : Unit => bb) :=
    algebraicIndependent_unique_type_iff.mpr hbtr
  have htr := pointFieldTranscendenceDegreeOne_holds K hK d HH D' Y u M Γ x h hKH y
  have hb : IsTranscendenceBasis K (fun _ : Unit => bb) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [htr, Cardinal.mk_fintype, Fintype.card_unit]
      simp)
  have halg := hb.isAlgebraic
  rw [Set.range_const] at halg
  have e := forms_der_alg ε _ hA f (halg.isAlgebraic f)
  rw [hε] at e
  exact sub_eq_zero.mp e

theorem formPullbackInjective_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (y : Y)
    (ν : KaehlerDifferential K (pointFunctionField K HH (u y)))
    (hν : ∀ i ℓ, isPullbackCoeff K HH (u y) (D' i) ℓ → ℓ ν = 0) : ν = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (pointFunctionField K HH (u y)) (KaehlerDifferential K (pointFunctionField K HH (u y))), φ ν ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ((Module.forall_dual_apply_eq_zero_iff (pointFunctionField K HH (u y)) ν).mp hc)
  let ψ : KaehlerDifferential K (pointFunctionField K HH (u y)) →ₗ[pointFunctionField K HH (u y)] HH :=
    (Algebra.linearMap (pointFunctionField K HH (u y)) HH).comp φ
  let δ : Derivation K (pointFunctionField K HH (u y)) HH := ψ.compDer (KaehlerDifferential.D K (pointFunctionField K HH (u y)))
  obtain ⟨k, hk⟩ := D'0_ne h y
  let δ0 := restrictedDerivation (u y) (D' 0) (pullbackDerivation_algebraMap_eq_zero D' h.1 hKH 0)
  let ℓ0 := δ0.liftKaehlerDifferential
  have hℓ0 : isPullbackCoeff K HH (u y) (D' 0) ℓ0 := fun f => by
    rw [Derivation.liftKaehlerDifferential_comp_D]
    rfl
  have h0 := hν 0 ℓ0 hℓ0
  set c : HH := δ (coordinateGenerator K HH (u y) k) / D' 0 (u y k)
  have key : ψ = c • ℓ0 := by
    apply Derivation.liftKaehlerDifferential_unique
    ext f
    have e := forms_der_mul hK h hKH y k hk δ f
    show ψ (KaehlerDifferential.D K _ f) = c * ℓ0 (KaehlerDifferential.D K _ f)
    rw [hℓ0 f]
    exact e
  apply hφ
  have e : ψ ν = 0 := by
    rw [key, LinearMap.smul_apply, h0, smul_zero]
  simpa [ψ] using e

theorem forms_eval_map {K A B : Type*} [CommSemiring K] [CommSemiring A] [CommSemiring B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) {n : ℕ} (a : Fin n → A)
    (P : MvPolynomial (Fin n) K) :
    f (eval₂ (algebraMap K A) a P) = eval₂ (algebraMap K B) (fun j => f (a j)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [eval₂_C, eval₂_C, AlgHom.commutes]
  | add p q hp hq => rw [eval₂_add, eval₂_add, map_add, hp, hq]
  | mul_X p j hp => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, hp]

theorem forms_transport {K A B : Type*} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) (g v a b : A)
    (hyp : g • KaehlerDifferential.D K A v = a • KaehlerDifferential.D K A b) :
    e g • KaehlerDifferential.D K B (e v) = e a • KaehlerDifferential.D K B (e b) := by
  let _ : Algebra A B := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
  have := congrArg (KaehlerDifferential.map K K A B) hyp
  rw [map_smul, map_smul, KaehlerDifferential.map_D, KaehlerDifferential.map_D] at this
  rw [← algebraMap_smul B g, ← algebraMap_smul B a] at this
  exact this

def forms_ev (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (P : MvPolynomial (Fin n) K) : pointFunctionField K HH v :=
  eval₂ (algebraMap K (pointFunctionField K HH v)) (coordinateGenerator K HH v) P

theorem forms_ev_coe {K : Type} [Field K] {HH : Type} [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (P : MvPolynomial (Fin n) K) :
    ((forms_ev K HH v P : pointFunctionField K HH v) : HH) = eval₂ (algebraMap K HH) v P :=
  forms_eval_map (pointFunctionField K HH v).val (coordinateGenerator K HH v) P

theorem forms_ev_e {K : Type} [Field K] {HH : Type} [Field HH] [Algebra K HH] {n : ℕ}
    (v v' : Fin n → HH) (e : pointFunctionField K HH v ≃ₐ[K] pointFunctionField K HH v')
    (he : ∀ j, e (coordinateGenerator K HH v j) = coordinateGenerator K HH v' j) (P : MvPolynomial (Fin n) K) :
    e (forms_ev K HH v P) = forms_ev K HH v' P := by
  have hf : coordinateGenerator K HH v' = fun j => e (coordinateGenerator K HH v j) := funext fun j => (he j).symm
  rw [forms_ev, forms_ev, hf]
  exact forms_eval_map (e : pointFunctionField K HH v →ₐ[K] pointFunctionField K HH v') _ P

theorem forms_pair_coe {K : Type} [Field K] {HH : Type} [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (w : Fin n → K) :
    ((coordinatePairing K HH v w : pointFunctionField K HH v) : HH) = ∑ j, algebraMap K HH (w j) * v j := by
  simp only [coordinatePairing, IntermediateField.coe_sum, IntermediateField.coe_mul,
    IntermediateField.coe_algebraMap_apply]
  rfl

theorem forms_pair_e {K : Type} [Field K] {HH : Type} [Field HH] [Algebra K HH] {n : ℕ}
    (v v' : Fin n → HH) (e : pointFunctionField K HH v ≃ₐ[K] pointFunctionField K HH v')
    (he : ∀ j, e (coordinateGenerator K HH v j) = coordinateGenerator K HH v' j) (w : Fin n → K) :
    e (coordinatePairing K HH v w) = coordinatePairing K HH v' w := by
  simp only [coordinatePairing, map_sum, map_mul, AlgEquiv.commutes, he]

theorem forms_pair_add {K : Type} [Field K] {HH : Type} [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (w w' : Fin n → K) :
    coordinatePairing K HH v (w + w') = coordinatePairing K HH v w + coordinatePairing K HH v w' := by
  simp only [coordinatePairing, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem forms_pair_smul {K : Type} [Field K] {HH : Type} [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (c : K) (w : Fin n → K) :
    coordinatePairing K HH v (c • w) = c • coordinatePairing K HH v w := by
  simp only [coordinatePairing, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc,
    Finset.mul_sum]

theorem componentFormsPullback_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) :
    ∃ ω : ∀ y : Y, (Fin (d + 1) → K) →ₗ[K] KaehlerDifferential K (pointFunctionField K HH (u y)),
      (∀ y w w', coordinatePairing K HH (u y) w' • ω y w = coordinatePairing K HH (u y) w • ω y w') ∧
      (∀ y w, ω y w = 0 ↔ coordinatePairing K HH (u y) w = 0) ∧
      (∀ y w i ℓ, isPullbackCoeff K HH (u y) (D' i) ℓ →
        ℓ (ω y w) = M y * (∑ j, algebraMap K HH (w j) * u y j) * u y i) ∧
      (∀ y y' (e : pointFunctionField K HH (u y) ≃ₐ[K] pointFunctionField K HH (u y')),
        (∀ j, e (coordinateGenerator K HH (u y) j) = coordinateGenerator K HH (u y') j) →
        ∀ w g v, ω y w = g • KaehlerDifferential.D K (pointFunctionField K HH (u y)) v →
          ω y' w = e g • KaehlerDifferential.D K (pointFunctionField K HH (u y')) (e v)) := by
  have hκ : algebraMap K HH = extensionConstHom K d HH := RingHom.ext hKH
  choose H G V W hyp175 using fun y => weightFormPullback_holds K hK d HH D' Y u M Γ x h y
  let hh : ∀ y, pointFunctionField K HH (u y) := fun y =>
    forms_ev K HH (u y) (H y) / forms_ev K HH (u y) (G y)
  let vv : ∀ y, pointFunctionField K HH (u y) := fun y =>
    forms_ev K HH (u y) (V y) / forms_ev K HH (u y) (W y)
  let base : ∀ y, KaehlerDifferential K (pointFunctionField K HH (u y)) := fun y =>
    hh y • KaehlerDifferential.D K (pointFunctionField K HH (u y)) (vv y)
  let ω : ∀ y : Y, (Fin (d + 1) → K) →ₗ[K] KaehlerDifferential K (pointFunctionField K HH (u y)) := fun y =>
    { toFun := fun w => coordinatePairing K HH (u y) w • base y
      map_add' := fun w w' => by rw [forms_pair_add, add_smul]
      map_smul' := fun c w => by rw [forms_pair_smul, smul_assoc, RingHom.id_apply] }
  have hω : ∀ y w, ω y w = coordinatePairing K HH (u y) w • base y := fun _ _ => rfl
  have hcoe : ∀ y' (P : MvPolynomial (Fin (d + 1)) K),
      ((forms_ev K HH (u y') P : pointFunctionField K HH (u y')) : HH) = eval₂ (extensionConstHom K d HH) (u y') P :=
    fun y' P => by rw [forms_ev_coe, hκ]
  have hpull : ∀ y y', sameZariskiComponent K d HH u y y' → ∀ i ℓ, isPullbackCoeff K HH (u y') (D' i) ℓ →
      ℓ ((forms_ev K HH (u y') (H y) / forms_ev K HH (u y') (G y)) •
        KaehlerDifferential.D K (pointFunctionField K HH (u y'))
          (forms_ev K HH (u y') (V y) / forms_ev K HH (u y') (W y))) = M y' * u y' i := by
    intro y y' hs i ℓ hℓ
    obtain ⟨_, _, hM⟩ := hyp175 y y' hs
    rw [map_smul, hℓ, Algebra.smul_def, IntermediateField.algebraMap_apply, hM i]
    simp only [IntermediateField.coe_div, hcoe y']
  have hself : ∀ y, sameZariskiComponent K d HH u y y := fun _ _ => Iff.rfl
  have hpb : ∀ y w i ℓ, isPullbackCoeff K HH (u y) (D' i) ℓ →
      ℓ (ω y w) = M y * (∑ j, algebraMap K HH (w j) * u y j) * u y i := by
    intro y w i ℓ hℓ
    rw [hω, map_smul, Algebra.smul_def, IntermediateField.algebraMap_apply, forms_pair_coe]
    have := hpull y y (hself y) i ℓ hℓ
    change ℓ (base y) = _ at this
    rw [this]
    ring
  refine ⟨ω, ?_, ?_, hpb, ?_⟩
  · intro y w w'
    rw [hω, hω]
    exact smul_comm _ _ _
  · intro y w
    constructor
    · intro h0
      by_contra hne
      obtain ⟨ℓ, hℓ⟩ := exists_isPullbackCoeff K hK d HH D' Y u M Γ x h hKH y 0
      have e := hpb y w 0 ℓ hℓ
      rw [h0, map_zero, h.2.2.1 y, mul_one] at e
      have hp : (∑ j, algebraMap K HH (w j) * u y j) ≠ 0 := by
        rw [← forms_pair_coe]
        exact_mod_cast hne
      exact mul_ne_zero (h.2.2.2.2.1 y) hp e.symm
    · intro h0
      rw [hω, h0, zero_smul]
  · intro y y' e he w g v hyp
    have hs : sameZariskiComponent K d HH u y y' := by
      intro P
      rw [← hcoe y P, ← hcoe y' P, ← forms_ev_e (u y) (u y') e he P]
      simp only [ZeroMemClass.coe_eq_zero, map_eq_zero_iff e e.injective]
    have h1 : g • KaehlerDifferential.D K (pointFunctionField K HH (u y)) v =
        (coordinatePairing K HH (u y) w * hh y) • KaehlerDifferential.D K (pointFunctionField K HH (u y)) (vv y) := by
      rw [← hyp, hω, mul_smul]
    have h2 := forms_transport e g v _ _ h1
    rw [h2, map_mul, forms_pair_e (u y) (u y') e he, mul_smul, hω]
    congr 1
    have hev : e (hh y) = forms_ev K HH (u y') (H y) / forms_ev K HH (u y') (G y) := by
      simp only [hh, map_div₀, forms_ev_e (u y) (u y') e he]
    have hev2 : e (vv y) = forms_ev K HH (u y') (V y) / forms_ev K HH (u y') (W y) := by
      simp only [vv, map_div₀, forms_ev_e (u y) (u y') e he]
    rw [hev, hev2]
    refine (sub_eq_zero.mp (formPullbackInjective_thm K hK d HH D' Y u M Γ x h hKH y' _ ?_)).symm
    intro i ℓ hℓ
    rw [map_sub, hpull y y' hs i ℓ hℓ]
    have := hpull y' y' (hself y') i ℓ hℓ
    change ℓ (base y') = _ at this
    rw [this, sub_self]

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
