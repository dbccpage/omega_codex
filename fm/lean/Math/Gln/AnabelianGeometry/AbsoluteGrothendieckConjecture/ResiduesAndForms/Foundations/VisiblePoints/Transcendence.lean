import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Basic

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem t1c_θ_indep {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (P : MvPolynomial (Fin (d + 1)) K)
    (hP : eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
      (fun j => algebraMap HH Ω (extensionVar K d HH j)) P = 0) : P = 0 := by
  have key : ∀ Q : MvPolynomial (Fin (d + 1)) K,
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
        (fun j => algebraMap HH Ω (extensionVar K d HH j)) Q =
      algebraMap HH Ω (algebraMap (GaussCompletion K d) HH
        (toGaussCompletion K d (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) Q))) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [eval₂_C]
      simp only [extensionConstHom, gaussCompletionConst, RingHom.comp_apply,
        IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d),
        MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      rw [eval₂_add, hp, hq, (algebraMap _ (MvRationalFunctionField K d)).map_add, (toGaussCompletion K d).map_add,
        (algebraMap (GaussCompletion K d) HH).map_add, (algebraMap HH Ω).map_add]
    | mul_X p n hp =>
      rw [eval₂_mul, eval₂_X, hp, map_mul, map_mul, map_mul, map_mul]
      rfl
  rw [key] at hP
  simpa only [map_eq_zero, IsFractionRing.to_map_eq_zero_iff] using hP

theorem t1c_transc {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] {d : ℕ} {HH : Type} [Field HH]
    [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k0 : Type) [Field k0] [Algebra k0 Ω] (a : Fin (d + 1)) (c : K →+* k0)
    (hc : ∀ c0, algebraMap k0 Ω (c c0) = algebraMap HH Ω (extensionConstHom K d HH c0))
    (th : Fin (d + 1) → k0)
    (hth : ∀ l, l ≠ a → algebraMap k0 Ω (th l) = algebraMap HH Ω (extensionVar K d HH l))
    (halg : ∀ z : k0, ∃ R : Polynomial (MvPolynomial {l : Fin (d + 1) // l ≠ a} K), R ≠ 0 ∧
      (R.map (MvPolynomial.eval₂Hom c (fun l => th l.1))).eval z = 0) :
    Transcendental k0 (algebraMap HH Ω (extensionVar K d HH a)) := by
  classical
  intro halgt
  let ev : MvPolynomial {l : Fin (d + 1) // l ≠ a} K →+* k0 :=
    MvPolynomial.eval₂Hom c (fun l => th l.1)
  letI : Algebra (MvPolynomial {l : Fin (d + 1) // l ≠ a} K) k0 := ev.toAlgebra
  letI : Algebra (MvPolynomial {l : Fin (d + 1) // l ≠ a} K) Ω :=
    ((algebraMap k0 Ω).comp ev).toAlgebra
  haveI : IsScalarTower (MvPolynomial {l : Fin (d + 1) // l ≠ a} K) k0 Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic (MvPolynomial {l : Fin (d + 1) // l ≠ a} K) k0 :=
    ⟨fun z => by
      obtain ⟨P, hP0, hP⟩ := halg z
      exact ⟨P, hP0, by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hP⟩⟩
  obtain ⟨Q, hQ0, hQ⟩ :=
    IsAlgebraic.restrictScalars (MvPolynomial {l : Fin (d + 1) // l ≠ a} K) halgt
  let g : MvPolynomial {l : Fin (d + 1) // l ≠ a} K →+* MvPolynomial (Fin (d + 1)) K :=
    (MvPolynomial.rename (R := K) Subtype.val).toRingHom
  have hcomp : (MvPolynomial.eval₂Hom ((algebraMap HH Ω).comp (extensionConstHom K d HH))
      (fun j => algebraMap HH Ω (extensionVar K d HH j))).comp g =
      algebraMap (MvPolynomial {l : Fin (d + 1) // l ≠ a} K) Ω := by
    apply MvPolynomial.ringHom_ext
    · intro r
      show eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
          (fun j => algebraMap HH Ω (extensionVar K d HH j)) (rename Subtype.val (C r)) =
        algebraMap k0 Ω (eval₂ c (fun l : {l : Fin (d + 1) // l ≠ a} => th l.1) (C r))
      rw [rename_C, eval₂_C, eval₂_C, hc]
      rfl
    · intro l
      show eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
          (fun j => algebraMap HH Ω (extensionVar K d HH j)) (rename Subtype.val (X l)) =
        algebraMap k0 Ω (eval₂ c (fun l : {l : Fin (d + 1) // l ≠ a} => th l.1) (X l))
      rw [rename_X, eval₂_X, eval₂_X, hth l.1 l.2]
  have hPθ : eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
      (fun j => algebraMap HH Ω (extensionVar K d HH j)) (Q.eval₂ g (X a)) = 0 := by
    rw [← MvPolynomial.coe_eval₂Hom, Polynomial.hom_eval₂, hcomp, coe_eval₂Hom, eval₂_X]
    rw [Polynomial.aeval_def] at hQ
    exact hQ
  have hP0 := t1c_θ_indep Ω (Q.eval₂ g (X a)) hPθ
  let back : MvPolynomial (Fin (d + 1)) K →+* Polynomial (MvPolynomial {l : Fin (d + 1) // l ≠ a} K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun j => if hj : j = a then Polynomial.X else Polynomial.C (X ⟨j, hj⟩))
  have hbg : back.comp g = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      show back (rename Subtype.val (C r)) = Polynomial.C (C r)
      rw [rename_C]
      show eval₂ _ _ (C r) = _
      rw [eval₂_C]
      rfl
    · intro l
      show back (rename Subtype.val (X l)) = Polynomial.C (X l)
      rw [rename_X]
      show eval₂ _ _ (X l.1) = _
      rw [eval₂_X, dif_neg l.2]
  have hback : back.comp (Polynomial.eval₂RingHom g (X a)) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      show back (Polynomial.eval₂ g (X a) (Polynomial.C r)) = Polynomial.C r
      rw [Polynomial.eval₂_C]
      exact RingHom.congr_fun hbg r
    · show back (Polynomial.eval₂ g (X a) Polynomial.X) = Polynomial.X
      rw [Polynomial.eval₂_X]
      show eval₂ _ _ (X a) = _
      rw [eval₂_X, dif_pos rfl]
  apply hQ0
  have := RingHom.congr_fun hback Q
  rw [RingHom.id_apply] at this
  rw [← this]
  show back (Polynomial.eval₂ g (X a) Q) = 0
  rw [hP0, map_zero]

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
