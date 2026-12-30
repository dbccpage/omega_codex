import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.HomogeneousElement
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.Nakayama

noncomputable section
open Classical MvPolynomial

namespace PadicSections.G.FunctionFieldLanglands.GenericDirectionExistence

variable {k : Type} [Field k] {d : ℕ}

theorem eval_map_finSuccEquiv_eq (T : Type) [CommRing T] (π : MvPolynomial (Fin (d + 1)) k →+* T)
    [Algebra (MvPolynomial (Fin d) k) T]
    (halg : ∀ b, algebraMap (MvPolynomial (Fin d) k) T b = π (rename Fin.succ b))
    (a : MvPolynomial (Fin (d + 1)) k) :
    ((finSuccEquiv k d a).map (algebraMap (MvPolynomial (Fin d) k) T)).eval (π (X 0)) = π a := by
  rw [Polynomial.eval_map, PadicSections.G.FunctionFieldLanglands.HomogeneousComponentCoeff.eval₂_finSuccEquiv, ← PadicSections.G.FunctionFieldLanglands.QuotientNakayama.eval₂_mk π a]
  congr 1
  · ext c; simp [halg]
  · funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => simp [halg]

theorem exists_h (T : Type) [CommRing T] [IsDomain T] (π : MvPolynomial (Fin (d + 1)) k →+* T)
    [Algebra (MvPolynomial (Fin d) k) T]
    (halg : ∀ b, algebraMap (MvPolynomial (Fin d) k) T b = π (rename Fin.succ b))
    (F : MvPolynomial (Fin (d + 1)) k) (hmon : (finSuccEquiv k d F).Monic) (hF : π F = 0)
    (hsurj : ∀ t, ∃ a s, π s ≠ 0 ∧ π a = t * π s)
    (P : Ideal T) (hP0 : P ≠ ⊥) :
    ∃ h : MvPolynomial (Fin d) k, h ≠ 0 ∧ rename Fin.succ h ∈ P.comap π := by
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨a, s', hs', ha⟩ := hsurj t
  have hπa : π a ∈ P := by rw [ha]; exact Ideal.mul_mem_right _ _ ht
  have hπa0 : π a ≠ 0 := by rw [ha]; exact mul_ne_zero ht0 hs'
  let x := π (X 0)
  let S := Algebra.adjoin (MvPolynomial (Fin d) k) {x}
  have hxint : IsIntegral (MvPolynomial (Fin d) k) x :=
    ⟨finSuccEquiv k d F, hmon, by rw [← Polynomial.eval_map, eval_map_finSuccEquiv_eq T π halg, hF]⟩
  have hmemS : π a ∈ S := by
    rw [← eval_map_finSuccEquiv_eq T π halg a, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact Polynomial.aeval_mem_adjoin_singleton _ x
  have hintT : IsIntegral (MvPolynomial (Fin d) k) (π a) :=
    IsIntegral.of_mem_of_fg S hxint.fg_adjoin_singleton _ hmemS
  have hint : IsIntegral (MvPolynomial (Fin d) k) (⟨π a, hmemS⟩ : S) :=
    (isIntegral_algHom_iff S.val Subtype.val_injective).1 hintT
  have hne := Ideal.comap_ne_bot_of_integral_mem (I := P.comap S.val)
    (x := (⟨π a, hmemS⟩ : S)) (fun h => hπa0 (congrArg Subtype.val h)) hπa hint
  obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨h, hh0, ?_⟩
  rw [Ideal.mem_comap, Ideal.mem_comap] at hh
  rw [Ideal.mem_comap, ← halg]
  exact hh

theorem exists_u [Infinite k] (G F1 F2 : MvPolynomial (Fin (d + 1)) k) (hG : G ≠ 0) (h1 : F1 ≠ 0)
    (h2 : F2 ≠ 0) : ∃ u : Fin (d + 1) → k, u 0 ≠ 0 ∧ eval u G ≠ 0 ∧ eval u F1 ≠ 0 ∧ eval u F2 ≠ 0 := by
  have hprod : X 0 * G * F1 * F2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) hG) h1) h2
  by_contra hall
  push Not at hall
  apply hprod
  apply MvPolynomial.funext
  intro u
  simp only [map_mul, eval_X, map_zero]
  by_cases hu : u 0 = 0
  · simp [hu]
  by_cases hg : eval u G = 0
  · simp [hg]
  by_cases hf1 : eval u F1 = 0
  · simp [hf1]
  simp [hall u hu hg hf1]

end PadicSections.G.FunctionFieldLanglands.GenericDirectionExistence
