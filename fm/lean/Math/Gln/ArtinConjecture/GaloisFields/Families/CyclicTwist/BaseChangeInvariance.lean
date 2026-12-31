import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.FormStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.NonabelianDescent
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.HeckeAlgebraMap
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.HeckeIwasawaMaps
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.TwistedLimitPoints
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

section hecke
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem T_succ (w : PlaceOutsideLevel D n) (i : Fin D.N) :
    T D c n w (i.val + 1) = Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, i))) := by
  rw [T, dif_pos (show 0 < i.val + 1 ∧ i.val + 1 ≤ D.N from ⟨by omega, i.2⟩)]
  rfl

theorem heckeAlgebra_ringHom_ext {R : Type} [CommRing R] (g1 g2 : AbstractLevelHeckeAlgebra D c n →+* R)
    (hS : ∀ s, g1 (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = g2 (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s))
    (hT : ∀ (w : PlaceOutsideLevel D n) (i : ℕ), 0 < i → i ≤ D.N → g1 (T D c n w i) = g2 (T D c n w i)) : g1 = g2 := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro s; exact hS s
  · have hX : ∀ (w : PlaceOutsideLevel D n) (i : Fin D.N), g1 (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, i)))) =
        g2 (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, i)))) := by
      intro w i
      rw [← T_succ]
      exact hT w _ (by omega) i.2
    rintro (⟨w, i⟩ | w)
    · exact hX w i
    · have hrel : Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) *
          Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inr w)) = 1 := by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (heckeRelationIdeal D c n)), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨w, rfl⟩
      have h1 := congrArg g1 hrel
      have h2 := congrArg g2 hrel
      erw [map_mul, map_one] at h1 h2
      rw [hX w (lastIndex₂ D)] at h1
      show g1 (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inr w))) =
        g2 (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inr w)))
      set a := g2 (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))))
      set b1 := g1 (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inr w)))
      set b2 := g2 (Ideal.Quotient.mk (heckeRelationIdeal D c n) (MvPolynomial.X (Sum.inr w)))
      calc b1 = b1 * (a * b2) := by rw [h2, mul_one]
        _ = (a * b1) * b2 := by ring
        _ = b2 := by rw [h1, one_mul]

theorem coeff_Hn_eq (w : PlaceOutsideLevel D n) {i : ℕ} (hi : i ≤ D.N) :
    (LevelHeckePolynomial D c n w).coeff i = (-1) ^ i * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n)
      (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) * T D c n w i := by
  rw [LevelHeckePolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [Polynomial.coeff_monomial, if_pos rfl]
  · intro j _ hj; rw [Polynomial.coeff_monomial, if_neg hj]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h
end hecke

section poly
variable {L : Type} [Field L]

theorem deg_prod (s : Multiset L) : ((s.map fun b => 1 - C b * X).prod).natDegree ≤ Multiset.card s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine (natDegree_mul_le).trans ?_
    have : (1 - C a * X).natDegree ≤ 1 := by compute_degree!
    omega

theorem refl_one (a : L) : reflect 1 (1 - C a * X) = X - C a := by
  rw [show (1 : L[X]) - C a * X = C 1 * X ^ 0 - C a * X ^ 1 by simp, reflect_sub, reflect_C_mul_X_pow,
    reflect_C_mul_X_pow, revAt_le (by norm_num), revAt_le (by norm_num)]
  simp

theorem refl_prod (s : Multiset L) :
    reflect (Multiset.card s) ((s.map fun b => 1 - C b * X).prod) = (s.map fun b => X - C b).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm,
      reflect_mul _ _ (by compute_degree!) (deg_prod s), ih, refl_one, Multiset.map_cons, Multiset.prod_cons]

theorem prod_fin {N : ℕ} (β : Fin N → L) (g : L → L[X]) :
    ∏ i, g (β i) = ((Finset.univ.val.map β).map g).prod := by
  rw [Multiset.map_map]; rfl

theorem multiset_map_eq_of_prod_one_sub_eq {N : ℕ} (β γ : Fin N → L) (h : ∏ i, (1 - C (β i) * X) = ∏ i, (1 - C (γ i) * X)) :
    Finset.univ.val.map β = Finset.univ.val.map γ := by
  rw [prod_fin β (fun b => 1 - C b * X), prod_fin γ (fun b => 1 - C b * X)] at h
  have e1 := refl_prod (Finset.univ.val.map β)
  have e2 := refl_prod (Finset.univ.val.map γ)
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at e1 e2
  have := congrArg (reflect N) h
  rw [e1, e2] at this
  have := congrArg Polynomial.roots this
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem prod_pow_eq {N : ℕ} (β γ : Fin N → L) (h : Finset.univ.val.map β = Finset.univ.val.map γ) (e : ℕ) :
    ∏ i, (1 - C (β i ^ e) * X) = ∏ i, (1 - C (γ i ^ e) * X) := by
  rw [prod_fin β (fun b => 1 - C (b ^ e) * X), prod_fin γ (fun b => 1 - C (b ^ e) * X), h]

theorem scale_comp {N : ℕ} (P : L[X]) (α : Fin N → L) (ζ : L) (h : P = ∏ i, (1 - C (α i) * X)) :
    P.comp (C ζ * X) = ∏ i, (1 - C (ζ * α i) * X) := by
  rw [h, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, C_mul]
  ring
end poly

section twist
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem map_Hn_twist_eq_comp {L : Type} [CommRing L] (σ : AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c n) (f : AbstractLevelHeckeAlgebra D c n →+* L) (w : PlaceOutsideLevel D n) (ζ : L)
    (hq : IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n))
    (hσ : ∀ i, f (σ (T D c n w i)) = ζ ^ i * f (T D c n w i)) :
    (LevelHeckePolynomial D c n w).map (f.comp σ) = ((LevelHeckePolynomial D c n w).map f).comp (C ζ * X) := by
  unfold LevelHeckePolynomial
  simp only [Polynomial.map_sum, Polynomial.map_monomial, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow,
    ← mul_assoc, ← C_mul]
  congr 2
  rw [RingHom.comp_apply, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, map_neg,
    map_one, ArtinGaloisProofs.CharFieldExtFamilyAxis.map_qz_of_isUnit₂ σ hq, map_natCast, hσ]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring
end twist

section hk
variable {B : Base} {c : Coef B} {n : ℕ}

theorem isUnit_qz₂ {R : Type} [CommRing R] {x : R} (hx : IsUnit x) (e : ℤ) : IsUnit (ringZPow x e) := by
  obtain ⟨u, rfl⟩ := hx
  rw [ArtinGaloisProofs.CharFieldExtFamilyAxis.qz_coe_unit_eq_zpow]; exact Units.isUnit _

theorem hk_eq {D1 D2 : Datum B} (hO : CoefficientRingProperties) (τ : AbstractLevelHeckeAlgebra D2 c n →+* AbstractLevelHeckeAlgebra D1 c n) (σ : AbstractLevelHeckeAlgebra D1 c n →+* AbstractLevelHeckeAlgebra D1 c n)
    (f : AbstractLevelHeckeAlgebra D1 c n →+* Ql B.p)
    (hS : ∀ s, f (σ (τ (algebraMap (LevelWeightDiamondAlgebra D2 c n) (AbstractLevelHeckeAlgebra D2 c n) s))) = f (τ (algebraMap (LevelWeightDiamondAlgebra D2 c n) (AbstractLevelHeckeAlgebra D2 c n) s)))
    (hT : ∀ w' : PlaceOutsideLevel D2 n, ∃ (w : PlaceOutsideLevel D1 n) (e : ℕ) (ζ : Ql B.p),
      PowRoots D1.N e (LevelHeckePolynomial D1 c n w) ((LevelHeckePolynomial D2 c n w').map τ) ∧ ζ ^ e = 1 ∧
      ∀ i, f (σ (T D1 c n w i)) = ζ ^ i * f (T D1 c n w i)) :
    (f.comp σ).comp τ = f.comp τ := by
  apply heckeAlgebra_ringHom_ext
  · intro s; exact hS s
  · intro w' i _ hiN
    obtain ⟨w, e, ζ, hpr, hζ, hσ⟩ := hT w'
    obtain ⟨α, hα1, hα2⟩ := hpr (Ql B.p) f
    obtain ⟨β, hβ1, hβ2⟩ := hpr (Ql B.p) (f.comp σ)
    have hq1 := ArtinGaloisProofs.F9_germ.q_unit (c := c) hO w
    have e1 : (LevelHeckePolynomial D1 c n w).map (f.comp σ) = ∏ j, (1 - C (ζ * α j) * X) := by
      rw [map_Hn_twist_eq_comp σ f w ζ hq1 hσ]; exact scale_comp _ α ζ hα1
    have hms := multiset_map_eq_of_prod_one_sub_eq β (fun j => ζ * α j) (hβ1.symm.trans e1)
    have e2 : ((LevelHeckePolynomial D2 c n w').map τ).map (f.comp σ) = ((LevelHeckePolynomial D2 c n w').map τ).map f := by
      rw [hβ2, hα2, prod_pow_eq β _ hms e]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_pow, hζ, one_mul]
    have e3 := congrArg (fun P => P.coeff i) e2
    simp only [Polynomial.coeff_map] at e3
    rw [coeff_Hn_eq w' hiN] at e3
    have hq2 := ArtinGaloisProofs.F9_germ.q_unit (c := c) hO w'
    set u := (-1 : AbstractLevelHeckeAlgebra D2 c n) ^ i * ringZPow ((Ideal.absNorm w'.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D2 c n)
      (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) with hu
    have hqu : IsUnit (((Ideal.absNorm w'.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D1 c n)) := by
      simpa using hq2.map τ
    have hσu : σ (τ u) = τ u := by
      rw [hu, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
        ArtinGaloisProofs.CharFieldExtFamilyAxis.map_qz_of_isUnit₂ τ hq2, map_natCast, ArtinGaloisProofs.CharFieldExtFamilyAxis.map_qz_of_isUnit₂ σ hqu, map_natCast]
    have huu : IsUnit (f (τ u)) := ((isUnit_neg_one.pow i).mul (isUnit_qz₂ hq2 _)).map τ |>.map f
    have e4 : f (σ (τ (u * T D2 c n w' i))) = f (τ (u * T D2 c n w' i)) := e3
    rw [map_mul τ, map_mul σ, hσu, map_mul f, map_mul f] at e4
    exact huu.mul_left_cancel e4
end hk

end ArtinGaloisProofs.TwistedLimitPoints
