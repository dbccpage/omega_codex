import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinearHom
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.SymplecticExtension

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : Fld} [NumberField M]
  {E : ℚ → Qb} {θ : RationalVectorPair n → Qb} {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ ThetaAlgebraization.IntegralVectors₂ n)} {θ' : RationalVectorPair n' → Qb}
  {Φ' : Gal M →* AddMonoid.End (RationalVectorPair n' ⧸ ThetaAlgebraization.IntegralVectors₂ n')} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def ratFormCoords (l : ℝ →ₗ[ℚ] ℚ) : V n →ₗ[ℚ] RationalVectorPair n := (l.compLeft n).prodMap (l.compLeft n)

noncomputable def ratVectorInclusion : RationalVectorPair n →ₗ[ℚ] V n := (AddMonoidHom.mk' re re_add_ratVector).toRatLinearMap

omit [Fintype n] in
theorem ratFormCoords_smul_re (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : RationalVectorPair n) : ratFormCoords l (t • re a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [ratFormCoords, re, this]

omit [Fintype n] in
theorem eq_of_ratFormCoords_eq {x y : V n} (h : ∀ l, ratFormCoords l x = ratFormCoords l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem exists_compatible_real_rat_bases : ∃ (b : Module.Basis (n ⊕ n) ℝ (V n)) (b' : Module.Basis (n ⊕ n) ℚ (RationalVectorPair n)),
    (∀ i, re (b' i) = b i) ∧ ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [re, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := WAll.mem_integralVectors2_iff_exists_intCast.1 ha
    rcases i with i | i <;> simp

theorem induction_on_smul_re {p : V n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • re a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_compatible_real_rat_bases (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem exists_real_extension_ratFormCoords (φ : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n') : ∃ φ' : V n →ₗ[ℝ] V n', (∀ a, φ' (re a) = re (φ a)) ∧
    ∀ l x, ratFormCoords l (φ' x) = φ (ratFormCoords l x) := by
  obtain ⟨b, b', e, -⟩ := exists_compatible_real_rat_bases (n := n)
  have k : ∀ a, b.constr ℝ (fun i => re (φ (b' i))) (re a) = re (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => re (φ (b' i))).restrictScalars ℚ).comp ratVectorInclusion)
    (f₂ := ratVectorInclusion.comp φ) fun i => by
      change b.constr ℝ _ (re (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => induction_on_smul_re (by simp) (fun x y p q => by simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, ratFormCoords_smul_re, ratFormCoords_smul_re, map_smul]

end

structure RationalLinearCommutant (Ω : Matrix n n ℂ) (P : V n ≃ₗ[ℝ] (n → ℂ)) (J : V n →ₗ[ℝ] V n)
    (j : (ℝ →ₗ[ℚ] ℚ) → RationalVectorPair n →ₗ[ℚ] RationalVectorPair n) : Prop where
  p : ∀ a, P a = per Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = ratFormCoords l (J (re a))
  adj : ∀ a b, sym (J a) b = sym (J b) a
  pos : ∀ a ≠ 0, 0 < sym (J a) a

theorem exists_rationalLinearCommutant (h : InSiegelHalfSpace₂ Ω) : ∃ P J j, RationalLinearCommutant Ω P J j := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  obtain ⟨J, j1, j2, j3⟩ := exists_compatible_complexStructure h
  rw [← hP] at j1
  let J' : V n →ₗ[ℝ] V n := ⟨⟨J, fun a b => P.injective (by simp only [j1, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [j1, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l => ratFormCoords l ∘ₗ J'.restrictScalars ℚ ∘ₗ ratVectorInclusion, congrFun hP, j1,
    fun _ _ => rfl, fun a b => (j2 a b).2, j3⟩

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → RationalVectorPair n →ₗ[ℚ] RationalVectorPair n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → RationalVectorPair n' →ₗ[ℚ] RationalVectorPair n'}

theorem RationalLinearCommutant.lin (h : RationalLinearCommutant Ω P J j) (h' : RationalLinearCommutant Ω' P' J' j') {φ : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n'} :
    Lin₂ Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := exists_real_extension_ratFormCoords φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := induction_on_smul_re (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := induction_on_smul_re (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (eq_of_ratFormCoords_eq fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end ConjugateThetaModels
