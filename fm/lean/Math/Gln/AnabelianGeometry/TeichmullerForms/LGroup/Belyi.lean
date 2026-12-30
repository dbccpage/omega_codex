import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Belyi.Polynomials
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function Polynomial Markings

namespace Belyi
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
  {P Q : k[X]} {x y : Ω} {τ : k →+* k} {e : Ω →+* Ω}

theorem isIntegral_of_aeval_eq (hP : P.natDegree ≠ 0) (hx : aeval x P = algebraMap _ _ Q) :
    IsIntegral k[X] x := by
  have h₀ : P ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hP)
  refine .of_aeval_monic ((monic_mul_leadingCoeff_inv h₀).map (algebraMap k k[X])) ?_ ?_
  · rwa [natDegree_map, natDegree_mul_leadingCoeff_inv _ h₀]
  · rw [aeval_map_algebraMap, map_mul, hx, aeval_C]
    exact isIntegral_algebraMap.mul isIntegral_algebraMap.tower_top

theorem aeval_comp_eq (hx : aeval x P = algebraMap k[X] _ X) (Q : k[X]) :
    aeval x (Q.comp P) = algebraMap _ _ Q := by
  rw [aeval_comp, hx, aeval_algebraMap_apply, aeval_X_left_apply]

theorem apply_aeval (he : Semilinear τ e) (x : Ω) (P : k[X]) : e (aeval x P) = aeval (e x) (P.map τ) :=
  map_aeval_eq_aeval_map (RingHom.ext fun c => by
    simpa [IsScalarTower.algebraMap_apply k k[X] Ω] using (he (C c)).symm) P x

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω]

theorem aeval_injective (hx : aeval x P = algebraMap k[X] _ X) : Injective (aeval (R := k) x) :=
  transcendental_iff_injective.1 <| And.left <| (transcendental_aeval_iff (f := P)).1 <|
    hx ▸ (transcendental_algebraMap_iff Markings.algebraMap_injective).2 (transcendental_X k)

theorem exists_aeval_eq (hx : aeval x P = algebraMap k[X] _ X) (hy : aeval y Q = algebraMap k[X] _ X)
    (hQ : Q.natDegree ≠ 0) (h : y ∈ (RatFunc k)⟮x⟯) : ∃ u : k[X], aeval x u = y := by
  obtain ⟨J, hJ⟩ : ∃ J : RatFunc k →ₐ[k] Ω, ∀ p : k[X], J (algebraMap _ _ p) = aeval x p :=
    ⟨IsFractionRing.liftAlgHom (aeval_injective hx), by simp⟩
  obtain ⟨r, rfl⟩ : ∃ r, J r = y := by
    refine IntermediateField.adjoin_le_subfield (K := J.fieldRange.toSubfield) _ _ ?_
      (Set.singleton_subset_iff.2 ⟨_, (hJ X).trans (aeval_X x)⟩) h
    rintro _ ⟨r, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective k[X] r
    exact ⟨algebraMap _ _ (p.comp P) / algebraMap _ _ (q.comp P),
      by simp [hJ, aeval_comp_eq hx, ← IsScalarTower.algebraMap_apply]⟩
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 <|
    isIntegral_of_aeval_eq (x := r) (Q := P) hQ (J.injective (by simp [hJ, hx, ← hy, aeval_algHom_apply]))
  exact ⟨u, (hJ u).symm⟩

variable [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k]

theorem IsBelyi.unramified (hP : IsBelyi ∅ P) (hx : aeval x P = algebraMap k[X] _ X) :
    inertiaOff Ω (Set.range (withInfinity ![(0 : k), 1])) ≤ MulAction.stabilizer _ x := by
  refine inertiaOff_le (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)) ?_
  rintro (_ | z) hz V hV γ hγ
  · exact absurd ⟨0, rfl⟩ hz
  obtain ⟨q, hq, hI⟩ := hV.exists_point
  replace hγ : ∀ f, q (γ • f) = q f := hI.le hγ
  lift x to integralClosure k[X] Ω using isIntegral_of_aeval_eq hP.1 hx
  replace hx : aeval x P = algebraMap k[X] _ X := Subtype.ext ((aeval_algebraMap_apply Ω x P).symm.trans hx)
  have hγx : aeval (γ • x) P = aeval x P := by
    rw [← aeval_map_algebraMap k[X], aeval_smul, aeval_map_algebraMap, hx, smul_algebraMap]
  have value (Q : k[X]) : Q.eval (q x) = q (aeval x Q) :=
    aeval_algHom_apply (AlgHom.mk (R := k) q fun c => by
      simpa [IsScalarTower.algebraMap_apply k k[X] (integralClosure k[X] Ω)] using hq (C c)) x Q
  obtain ⟨r, hr⟩ := (P.map (algebraMap k _)).binomExpansion x (γ • x - x)
  simp only [add_sub_cancel, derivative_map, eval_map_algebraMap] at hr
  obtain h | h : γ • x - x = 0 ∨ aeval x P.derivative + r * (γ • x - x) = 0 :=
    mul_eq_zero.1 (by linear_combination hγx - hr)
  · exact congrArg Subtype.val (sub_eq_zero.1 h)
  obtain rfl | rfl : z = 0 ∨ z = 1 := by
    simpa [value, hx, hq] using hP.values (q x) (.inr (by simpa [value, hγ] using congrArg q h))
  exacts [absurd ⟨1, rfl⟩ hz, absurd ⟨2, rfl⟩ hz]

variable (k) in
def KeepsCovers (e : Ω →+* Ω) : Prop :=
  ∀ x, inertiaOff Ω (Set.range (withInfinity ![(0 : k), 1])) ≤ MulAction.stabilizer _ x →
    ∀ γ : Ω ≃ₐ[RatFunc k] Ω, γ x = x → γ (e x) = e x

variable [CharZero k]

theorem KeepsCovers.affine (h : KeepsCovers k e) (he : Semilinear τ e) (hP : IsBelyi ∅ P)
    (hx : aeval x P = algebraMap k[X] _ X) : ∃ u : k[X], u.natDegree = 1 ∧ aeval x u = e x := by
  have hy : aeval (e x) (P.map τ) = algebraMap k[X] _ X := by rw [← apply_aeval he, hx, he, map_X]
  obtain ⟨u, hu⟩ := exists_aeval_eq hx hy (by simpa using hP.1) <|
    (InfiniteGalois.fixedField_fixingSubgroup _).le fun γ =>
      h x (hP.unramified hx) γ (γ.2 ⟨x, IntermediateField.mem_adjoin_simple_self (RatFunc k) x⟩)
  have : (P.map τ).comp u = P := aeval_injective hx (by rw [aeval_comp, hu, hx, hy])
  exact ⟨u, by simpa [natDegree_comp, hP.1] using congrArg natDegree this, hu⟩

theorem KeepsCovers.apply_eq (h : KeepsCovers k e) (he : Semilinear τ e) (a : algebraicClosure ℚ k) :
    τ a = a := by
  have := IsAlgClosure.isAlgClosed (RatFunc k) (K := Ω)
  let f : k[X] := X ^ 5 + X ^ 3 + X ^ 2 + C a.1 * X
  obtain ⟨g, hg, hf⟩ : ∃ g : k[X], IsBelyi ∅ g ∧ IsBelyi ∅ (g.comp f) := by
    have hf : (X ^ 5 + X ^ 3 + X ^ 2 + C a * X).natDegree = 5 := by compute_degree!
    simpa [f] using exists_isBelyi_comp (hf.trans_ne (Nat.succ_ne_zero 4))
  obtain ⟨x, hx⟩ : ∃ x : Ω, aeval x (g.comp f) = algebraMap k[X] _ X := by
    simpa only [eval_map_algebraMap] using IsAlgClosed.eval_surjective
      (p := (g.comp f).map (algebraMap k Ω)) (by simpa using hf.1) (algebraMap k[X] _ X)
  obtain ⟨u, hu, hux⟩ := h.affine he hf hx
  obtain ⟨v, hv, hvx⟩ := h.affine he hg ((aeval_comp x).symm.trans hx)
  have huv : (f.map τ).comp u = v.comp f :=
    aeval_injective hx (by rw [aeval_comp, aeval_comp, hux, hvx, apply_aeval he])
  obtain ⟨α, hα, β, rfl⟩ := natDegree_eq_one.1 hu
  obtain ⟨α', -, β', rfl⟩ := natDegree_eq_one.1 hv
  have coeffs := Polynomial.ext_iff.1 huv
  obtain rfl : β = 0 := by
    have h₄ := coeffs 4
    simp [f, pow_succ, mul_add, ← mul_assoc, coeff_X] at h₄
    exact mul_left_cancel₀ (pow_ne_zero 4 hα) (by linear_combination h₄ / 5)
  simp only [map_zero, add_zero, comp_C_mul_X_coeff] at coeffs
  have h₁ : τ a * α = α' * a := by simpa [f] using coeffs 1
  have h₂ : α ^ 2 = α' := by simpa [f] using coeffs 2
  have h₃ : α ^ 3 = α' := by simpa [f] using coeffs 3
  obtain rfl : α = 1 := mul_left_cancel₀ (pow_ne_zero 2 hα) (by linear_combination h₃ - h₂)
  simpa [← h₂] using h₁

end Belyi

variable [RiemannLine]

theorem ActsOnTripod.apply_eq_of_inner {τ : ℂ ≃+* ℂ} {d : Tripod} (h : ActsOnTripod τ (inn d))
    (a : algebraicClosure ℚ ℂ) : τ a = a := by
  obtain ⟨μ, e, hμ, he : Semilinear (τ : ℂ →+* ℂ) (e : Functions →+* Functions), h⟩ := h
  obtain ⟨ν, hν, hm, -⟩ := Line.exists_isStandardMarking
  obtain ⟨c, hc⟩ := Line.isStandardMarking_conj hμ hν
  obtain ⟨δ, rfl⟩ : ∃ δ, μ δ = d :=
    (hm.surjective (hatAut Line.rotate (c * d * c⁻¹))).imp fun δ hδ => by simpa [hc] using hδ
  refine Belyi.KeepsCovers.apply_eq (τ := (τ : ℂ →+* ℂ))
    (e := .comp (δ⁻¹ : AnabelianReciprocityLaw.GaloisGroup _) (e : Functions →+* Functions))
    (fun x hx γ hγ => ?_) (fun p => (congrArg ⇑δ⁻¹ (he p)).trans (apply_algebraMap ..)) a
  obtain ⟨γ', hγ'⟩ : ∃ γ' : AnabelianReciprocityLaw.GaloisGroup (RatFunc ℂ), ∀ f, e (γ' f) = (δ * γ * δ⁻¹) (e f) :=
    ⟨_, he.apply_restrict _⟩
  have h₁ : μ γ' = μ γ := by simpa using h _ _ hγ'
  have h₂ : (γ' * γ⁻¹) x = x := hx (hm.ker.le (by simp [hc, h₁]))
  rw [AlgEquiv.mul_apply, show γ⁻¹ x = x from γ.symm_apply_eq.2 hγ.symm] at h₂
  exact δ.eq_symm_apply.2 ((hγ' x).symm.trans (congrArg e h₂))

theorem iharaValue_one_iff {K : Type} [Field K] [CharZero K] (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K)
    (σ : AnabelianReciprocityLaw.GaloisGroup K) : IharaValue θ σ 1 ↔ ∀ z, σ (θ z) = θ z := by
  refine ⟨fun ⟨τ, φ, h, hφ, hσ⟩ z => ?_, fun h => ?_⟩
  · obtain ⟨d, rfl⟩ := (QuotientGroup.eq_one_iff φ).1 hφ
    exact hσ z z (h.apply_eq_of_inner z)
  · obtain ⟨μ, hμ, -⟩ := Line.exists_isStandardMarking
    exact ⟨.refl _, 1, ⟨μ, .refl _, hμ, by simp, fun γ γ' e => congrArg μ (AlgEquiv.ext e)⟩, map_one _,
      fun z w e => (h z).trans (congrArg θ (Subtype.ext e))⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
