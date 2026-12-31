import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.TranscendentalRatio

open MvPolynomial
open scoped TensorProduct

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem uniq_eval₂_smul {R S σ : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x : σ → S) (c : S) {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) :
    eval₂ f (fun j => c * x j) P = c ^ n * eval₂ f x P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = n := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl (fun i _ => mul_pow c (x i) (m i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem uniq_gen (K L : Type*) [Field K] [Infinite K] [Field L] [Algebra K L] {n : ℕ}
    (z : Fin n → L) (l j0 : Fin n) (hzl : z l = 1) (htr : Transcendental K (z j0)) :
    Function.Injective (eval₂Hom ((C : L →+* MvPolynomial (Fin n) L).comp (algebraMap K L))
      fun j => X j - if j = l then ∑ k, C (z k) * X k else 0) := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  have step1 : ∀ a : Fin n → K, Transcendental K (∑ k, z k * algebraMap K L (a k)) →
      MvPolynomial.aeval a G = 0 := by
    intro a ha
    let r : Polynomial K :=
      MvPolynomial.aeval (fun j => Polynomial.C (a j) - if j = l then Polynomial.X else 0) G
    have e1 : Polynomial.aeval (∑ k, z k * algebraMap K L (a k)) r =
        MvPolynomial.aeval (fun j => algebraMap K L (a j) -
          if j = l then ∑ k, z k * algebraMap K L (a k) else 0) G := by
      refine (DFunLike.congr_fun (MvPolynomial.comp_aeval _ (Polynomial.aeval _)) G).trans ?_
      refine congrArg (fun f => MvPolynomial.aeval f G) (funext fun j => ?_)
      split_ifs <;> simp
    have e2 : MvPolynomial.eval (fun j => algebraMap K L (a j))
        (eval₂Hom ((C : L →+* MvPolynomial (Fin n) L).comp (algebraMap K L))
          (fun j => X j - if j = l then ∑ k, C (z k) * X k else 0) G) =
        MvPolynomial.aeval (fun j => algebraMap K L (a j) -
          if j = l then ∑ k, z k * algebraMap K L (a k) else 0) G := by
      rw [coe_eval₂Hom, eval₂_comp_left, MvPolynomial.aeval_def]
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext j
        simp only [Function.comp_apply]
        split_ifs <;> simp
    have hr : Polynomial.aeval (∑ k, z k * algebraMap K L (a k)) r = 0 := by
      rw [e1, ← e2, hG, map_zero]
    have hr0 : r = 0 := by
      by_contra hne
      exact ha ⟨r, hne, hr⟩
    have e3 : Polynomial.aeval (0 : K) r = MvPolynomial.aeval a G := by
      refine (DFunLike.congr_fun (MvPolynomial.comp_aeval _ (Polynomial.aeval _)) G).trans ?_
      refine congrArg (fun f => MvPolynomial.aeval f G) (funext fun j => ?_)
      split_ifs <;> simp
    rw [← e3, hr0, map_zero]
  have step2 : ∀ a : Fin n → K, MvPolynomial.aeval a G = 0 := by
    intro a
    let q : Polynomial K :=
      MvPolynomial.aeval (fun j => Polynomial.C (a j) + if j = j0 then Polynomial.X else 0) G
    have hq : ∀ t : K, Polynomial.aeval t q =
        MvPolynomial.aeval (fun j => a j + if j = j0 then t else 0) G := by
      intro t
      refine (DFunLike.congr_fun (MvPolynomial.comp_aeval _ (Polynomial.aeval t)) G).trans ?_
      refine congrArg (fun f => MvPolynomial.aeval f G) (funext fun j => ?_)
      split_ifs <;> simp
    have hbad : {t : K | IsAlgebraic K
        (∑ k, z k * algebraMap K L (a k) + algebraMap K L t * z j0)}.Subsingleton := by
      intro t1 h1 t2 h2
      by_contra hne
      apply htr
      rw [isAlgebraic_iff_isIntegral]
      have hsub : (∑ k, z k * algebraMap K L (a k) + algebraMap K L t1 * z j0) -
          (∑ k, z k * algebraMap K L (a k) + algebraMap K L t2 * z j0) =
          algebraMap K L (t1 - t2) * z j0 := by
        rw [map_sub]; ring
      have hz : z j0 = algebraMap K L (t1 - t2)⁻¹ *
          ((∑ k, z k * algebraMap K L (a k) + algebraMap K L t1 * z j0) -
            (∑ k, z k * algebraMap K L (a k) + algebraMap K L t2 * z j0)) := by
        rw [hsub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hne), map_one, one_mul]
      rw [hz]
      exact isIntegral_algebraMap.mul (h1.isIntegral.sub h2.isIntegral)
    have hroots : Set.Infinite {t : K | Polynomial.IsRoot q t} := by
      refine Set.Infinite.mono ?_ hbad.finite.infinite_compl
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht
      show Polynomial.IsRoot q t
      rw [Polynomial.IsRoot.def, ← Polynomial.coe_aeval_eq_eval, hq]
      have hsum : (∑ k, z k * algebraMap K L (a k + if k = j0 then t else 0)) =
          ∑ k, z k * algebraMap K L (a k) + algebraMap K L t * z j0 := by
        calc (∑ k, z k * algebraMap K L (a k + if k = j0 then t else 0))
            = ∑ k, (z k * algebraMap K L (a k) + if k = j0 then z j0 * algebraMap K L t else 0) :=
              Finset.sum_congr rfl fun k _ => by split_ifs with hk <;> simp [hk, mul_add]
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
                mul_comm (z j0)]
      refine step1 _ ?_
      unfold Transcendental
      rw [hsum]
      exact ht
    have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hroots
    have e := hq 0
    rw [hq0, map_zero] at e
    simpa using e.symm
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero, ← MvPolynomial.coe_aeval_eq_eval]
  exact step2 x

theorem uniq_common_field {F A B : Type} [Field F] [Field A] [Field B] (f : F →+* A)
    (g : F →+* B) : ∃ (Ω : Type) (_ : Field Ω) (a : A →+* Ω) (b : B →+* Ω),
      ∀ r, a (f r) = b (g r) := by
  letI : Algebra F A := f.toAlgebra
  letI : Algebra F B := g.toAlgebra
  haveI : Module.Flat F A := Module.Flat.of_free
  haveI : Nontrivial (A ⊗[F] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _ g.injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (A ⊗[F] B)
  refine ⟨A ⊗[F] B ⧸ m, Ideal.Quotient.field m,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight (R := F) (A := A)
      (B := B)).toRingHom, fun r => ?_⟩
  show Ideal.Quotient.mk m ((algebraMap F A r) ⊗ₜ[F] (1 : B)) =
    Ideal.Quotient.mk m ((1 : A) ⊗ₜ[F] (algebraMap F B r))
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem uniq_point (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    (p : Ideal (MvPolynomial (Fin (d + 1)) K)) [p.IsPrime] (hhom : isHomogeneousMvIdeal p)
    (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K) (hP : P.IsHomogeneous n) (hPp : P ∉ p)
    (l j0 : Fin (d + 1)) (hl : (X l : MvPolynomial (Fin (d + 1)) K) ∉ p)
    (htr : Transcendental K
      (algebraMap (MvPolynomial (Fin (d + 1)) K ⧸ p)
          (FractionRing (MvPolynomial (Fin (d + 1)) K ⧸ p)) (Ideal.Quotient.mk p (X j0)) /
        algebraMap (MvPolynomial (Fin (d + 1)) K ⧸ p)
          (FractionRing (MvPolynomial (Fin (d + 1)) K ⧸ p)) (Ideal.Quotient.mk p (X l)))) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra HH Ω) (Q : Fin (d + 1) → Ω), Q ≠ 0 ∧
      ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0 ∧
      (∀ P' ∈ p, eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P' = 0) ∧
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P ≠ 0 := by
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let A := MvPolynomial (Fin (d + 1)) K ⧸ p
  let L := FractionRing A
  let ev : MvPolynomial (Fin (d + 1)) K →+* L := (algebraMap A L).comp (Ideal.Quotient.mk p)
  have hev : ∀ Q, ev Q = 0 ↔ Q ∈ p := by
    intro Q
    simp only [ev, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L), Ideal.Quotient.eq_zero_iff_mem]
  have hxl : ev (X l) ≠ 0 := fun h => hl ((hev _).1 h)
  let z : Fin (d + 1) → L := fun j => ev (X j) / ev (X l)
  have hzl : z l = 1 := div_self hxl
  have htr' : Transcendental K (z j0) := htr
  have hevK : ∀ c : K, ev (C c) = algebraMap K L c := by
    intro c
    simp only [ev, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply K A L]
    rfl
  have hevQ : ∀ Q, eval₂ (algebraMap K L) (fun j => ev (X j)) Q = ev Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => rw [eval₂_C, hevK]
    | add p q hp hq => rw [eval₂_add, hp, hq, map_add]
    | mul_X p j hp => rw [eval₂_mul, eval₂_X, hp, map_mul]
  have hzQ : ∀ (m : ℕ) (Q : MvPolynomial (Fin (d + 1)) K), Q.IsHomogeneous m →
      eval₂ (algebraMap K L) z Q = (ev (X l))⁻¹ ^ m * ev Q := by
    intro m Q hQ
    rw [← hevQ Q, ← uniq_eval₂_smul _ _ _ hQ]
    congr 1
    funext j
    simp only [z, div_eq_inv_mul]
  have hzp : ∀ P' ∈ p, eval₂ (algebraMap K L) z P' = 0 := by
    intro P' hP'
    conv_lhs => rw [← sum_homogeneousComponent P']
    rw [eval₂_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hzQ m _ (homogeneousComponent_isHomogeneous m P'), (hev _).2 (hhom P' hP' m), mul_zero]
  have hzP : eval₂ (algebraMap K L) z P ≠ 0 := by
    rw [hzQ n P hP]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hxl)) (fun h => hPp ((hev P).1 h))
  let R := MvPolynomial (Fin (d + 1)) L
  let M := FractionRing R
  let w' : Fin (d + 1) → R := fun j => X j - if j = l then ∑ k, C (z k) * X k else 0
  let Ψ : MvPolynomial (Fin (d + 1)) K →+* R := eval₂Hom ((C : L →+* R).comp (algebraMap K L)) w'
  have hΨ : Function.Injective Ψ := uniq_gen K L z l j0 hzl htr'
  let Φ : MvPolynomial (Fin (d + 1)) K →+* M := (algebraMap R M).comp Ψ
  have hΦ : Function.Injective Φ := (IsFractionRing.injective R M).comp hΨ
  let ιM : MvRationalFunctionField K d →+* M := IsFractionRing.lift hΦ
  have hιM : ∀ Q, ιM (algebraMap _ (MvRationalFunctionField K d) Q) = Φ Q :=
    fun Q => IsFractionRing.lift_algebraMap hΦ Q
  obtain ⟨Ω, iΩ, a, b, hab0⟩ :=
    uniq_common_field ((algebraMap (GaussCompletion K d) HH).comp (toGaussCompletion K d)) ιM
  have hab : ∀ r : MvRationalFunctionField K d, a (algebraMap (GaussCompletion K d) HH (toGaussCompletion K d r)) = b (ιM r) :=
    hab0
  letI : Algebra HH Ω := a.toAlgebra
  have hκ : (algebraMap HH Ω).comp (extensionConstHom K d HH) =
      b.comp ((algebraMap R M).comp ((C : L →+* R).comp (algebraMap K L))) := by
    refine RingHom.ext fun c => ?_
    have e : gaussCompletionConst K d c = toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d)
        (C c : MvPolynomial (Fin (d + 1)) K)) := by
      show toGaussCompletion K d (algebraMap K (MvRationalFunctionField K d) c) = _
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d),
        MvPolynomial.algebraMap_eq]
    show a (algebraMap _ HH (gaussCompletionConst K d c)) = _
    rw [e, hab, hιM]
    show b (algebraMap R M (Ψ (C c))) = _
    rw [show Ψ (C c) = C (algebraMap K L c) from eval₂Hom_C _ _ _]
    rfl
  have hθ : ∀ j, algebraMap HH Ω (extensionVar K d HH j) =
      b (algebraMap R M (w' j)) := by
    intro j
    show a (algebraMap (GaussCompletion K d) HH (toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d)
      (X j : MvPolynomial (Fin (d + 1)) K)))) = _
    rw [hab, hιM]
    show b (algebraMap R M (Ψ (X j))) = _
    rw [show Ψ (X j) = w' j from eval₂Hom_X' _ _ _]
  have hev2 : ∀ P', eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
      (fun j => b (algebraMap R M (C (z j)))) P' =
      b (algebraMap R M (C (eval₂ (algebraMap K L) z P'))) := by
    intro P'
    rw [hκ, show b (algebraMap R M (C (eval₂ (algebraMap K L) z P'))) =
      ((b.comp (algebraMap R M)).comp C) (eval₂ (algebraMap K L) z P') from rfl,
      eval₂_comp_left]
    rfl
  refine ⟨Ω, iΩ, inferInstance,
    fun j => b (algebraMap R M (C (z j))), ?_, ?_, ?_, ?_⟩
  · intro h
    have e := congrFun h l
    simp only [Pi.zero_apply, hzl, map_one] at e
    exact one_ne_zero e
  · have hs : ∑ j, w' j * C (z j) = 0 := by
      simp only [w', sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hzl, map_one, mul_one]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    let β : R →+* Ω := b.comp (algebraMap R M)
    have e : β (∑ j, w' j * C (z j)) =
        ∑ j, algebraMap HH Ω (extensionVar K d HH j) * b (algebraMap R M (C (z j))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hθ]
      rfl
    rw [← e, hs, map_zero]
  · intro P' hP'
    rw [hev2, hzp P' hP', map_zero, map_zero, map_zero]
  · rw [hev2, map_ne_zero_iff b b.injective, map_ne_zero_iff _ (IsFractionRing.injective R M),
      Ne, C_eq_zero]
    exact hzP

theorem visiblePointCurveUniqueness_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    (Z : Finset (Ideal (MvPolynomial (Fin (d + 1)) K)))
    (hZ : ∀ p ∈ Z, p.IsPrime ∧ isHomogeneousMvIdeal p ∧ ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ p) = 2)
    (hpts : ∀ (Ω : Type) [Field Ω] [Algebra HH Ω] (Q : Fin (d + 1) → Ω), Q ≠ 0 →
      ∑ j, algebraMap HH Ω (extensionVar K d HH j) * Q j = 0 →
      ((∃ p ∈ Z, ∀ P ∈ p, eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH)) Q P = 0) ↔
        ∃ (y : Y) (c : Ω), ∀ j, Q j = c * algebraMap HH Ω (u y j)))
    (n : ℕ) (P : MvPolynomial (Fin (d + 1)) K) (hP : P.IsHomogeneous n) :
    (∀ p ∈ Z, P ∈ p) ↔ ∀ y, eval₂ (extensionConstHom K d HH) (u y) P = 0 := by
  obtain ⟨-, -, h0, -, -, -, -, -, -, -, hθ⟩ := h
  constructor
  · intro hPZ y
    have hu0 : u y ≠ 0 := fun h' => by
      have := h0 y
      rw [h'] at this
      exact zero_ne_one this
    have hθy : ∑ j, algebraMap HH HH (extensionVar K d HH j) * u y j = 0 := by
      simpa using hθ y
    obtain ⟨p, hpZ, hp⟩ := (hpts HH (u y) hu0 hθy).2 ⟨y, 1, fun j => by simp⟩
    have e := hp P (hPZ p hpZ)
    simpa using e
  · intro hPu p hpZ
    by_contra hPp
    obtain ⟨hprime, -, hdim⟩ := hZ p hpZ
    have hhom := (hZ p hpZ).2.1
    haveI := hprime
    obtain ⟨l, j0, hl, htr⟩ := uniq_dim_trans K p hdim
    obtain ⟨Ω, iF, iA, Q, hQ0, hθQ, hQp, hPQ⟩ :=
      uniq_point K d HH p hhom n P hP hPp l j0 hl htr
    obtain ⟨y, c, hc⟩ := (@hpts Ω iF iA Q hQ0 hθQ).1 ⟨p, hpZ, hQp⟩
    apply hPQ
    have e : eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
        (fun j => algebraMap HH Ω (u y j)) P = algebraMap HH Ω (eval₂ (extensionConstHom K d HH) (u y) P) :=
      (eval₂_comp_left _ _ _ _).symm
    rw [show Q = fun j => c * algebraMap HH Ω (u y j) from funext hc, uniq_eval₂_smul _ _ _ hP, e,
      hPu y, map_zero, mul_zero]

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
