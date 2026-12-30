import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.LinearChange
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.Nakayama

noncomputable section
open Classical MvPolynomial

namespace PadicSections.G.FunctionFieldLanglands.FinSuccEquivFlatness

variable {k : Type} [Field k] {d : ℕ}

theorem finSuccEquiv_rename_succ₂ (b : MvPolynomial (Fin d) k) :
    finSuccEquiv k d (rename Fin.succ b) = Polynomial.C b := by
  have : (finSuccEquiv k d).toAlgHom.comp (rename Fin.succ) =
      (Polynomial.CAlgHom : MvPolynomial (Fin d) k →ₐ[k] Polynomial (MvPolynomial (Fin d) k)) := by
    refine algHom_ext (fun i => ?_)
    simp only [AlgHom.comp_apply, rename_X, Polynomial.CAlgHom_apply]
    exact finSuccEquiv_X_succ
  exact congrArg (fun f : MvPolynomial (Fin d) k →ₐ[k] Polynomial (MvPolynomial (Fin d) k) => f b) this

theorem flat (T : Type) [CommRing T] (π : MvPolynomial (Fin (d + 1)) k →+* T)
    [Algebra (MvPolynomial (Fin d) k) T]
    (halg : ∀ b, algebraMap (MvPolynomial (Fin d) k) T b = π (rename Fin.succ b))
    (F : MvPolynomial (Fin (d + 1)) k) (hmon : (finSuccEquiv k d F).Monic)
    (hF : π F = 0)
    (hunit : ∀ a, eval 0 a ≠ 0 → IsUnit (π a))
    (hsurj : ∀ t, ∃ a s, eval 0 s ≠ 0 ∧ π a = t * π s)
    (hker : ∀ a, π a = 0 → ∃ s, eval 0 s ≠ 0 ∧ s * a ∈ Ideal.span {F}) :
    Module.Flat (MvPolynomial (Fin d) k) T := by
  let I : Ideal (MvPolynomial (Fin (d + 1)) k) := Ideal.span {F}
  let Q := PadicSections.G.FunctionFieldLanglands.QuotientNakayama.PolynomialQuotientRing I
  let mk : MvPolynomial (Fin (d + 1)) k →+* Q := PadicSections.G.FunctionFieldLanglands.QuotientNakayama.mkQ I
  letI : Algebra (MvPolynomial (Fin d) k) Q := (mk.comp (rename Fin.succ).toRingHom).toAlgebra
  let fB := finSuccEquiv k d F
  have hIJ : Ideal.map (finSuccEquiv k d) I = Ideal.span {fB} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e : Q ≃+* AdjoinRoot fB :=
    Ideal.quotientEquiv I (Ideal.span {fB}) (finSuccEquiv k d).toRingEquiv hIJ.symm
  have he : ∀ b, e (algebraMap (MvPolynomial (Fin d) k) Q b) = algebraMap _ (AdjoinRoot fB) b := by
    intro b
    show Ideal.Quotient.mk _ (finSuccEquiv k d (rename Fin.succ b)) = AdjoinRoot.of fB b
    rw [finSuccEquiv_rename_succ₂]; rfl
  let eL : Q ≃ₗ[MvPolynomial (Fin d) k] AdjoinRoot fB :=
    { e.toAddEquiv with
      map_smul' := fun b q => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        show e (algebraMap _ _ b * q) = _
        rw [map_mul, he]
        rfl }
  haveI : Module.Free (MvPolynomial (Fin d) k) (AdjoinRoot fB) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' hmon).basis
  haveI : Module.Free (MvPolynomial (Fin d) k) Q := Module.Free.of_equiv eL.symm
  letI : Algebra Q T := ((Ideal.Quotient.lift I π (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hF, mul_zero]) : MvPolynomial (Fin (d + 1)) k ⧸ I →+* T) : Q →+* T).toAlgebra
  have hQT : ∀ a, algebraMap Q T (mk a) = π a := fun a => rfl
  let M : Submonoid Q :=
    { carrier := {q | ∃ s, eval 0 s ≠ 0 ∧ mk s = q}
      one_mem' := ⟨1, by simp, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
        exact ⟨s * s', by rw [map_mul]; exact mul_ne_zero hs hs', map_mul _ _ _⟩ }
  haveI : IsLocalization M T :=
    { map_units := by
        rintro ⟨_, s, hs, rfl⟩
        rw [hQT]; exact hunit s hs
      surj := by
        intro t
        obtain ⟨a, s, hs, ha⟩ := hsurj t
        exact ⟨⟨mk a, ⟨mk s, s, hs, rfl⟩⟩, by simp only [hQT]; exact ha.symm⟩
      exists_of_eq := by
        intro x y hxy
        obtain ⟨a, rfl⟩ := PadicSections.G.FunctionFieldLanglands.QuotientNakayama.mkQ_surj I x
        obtain ⟨a', rfl⟩ := PadicSections.G.FunctionFieldLanglands.QuotientNakayama.mkQ_surj I y
        have h0 : π (a - a') = 0 := by
          have := hxy; rw [hQT, hQT] at this; rw [map_sub, this, sub_self]
        obtain ⟨s, hs, hsI⟩ := hker _ h0
        refine ⟨⟨mk s, s, hs, rfl⟩, ?_⟩
        show mk s * mk a = mk s * mk a'
        rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul]
        exact (PadicSections.G.FunctionFieldLanglands.QuotientNakayama.mkQ_eq_zero I _).2 hsI }
  haveI : Module.Flat Q T := IsLocalization.flat T M
  haveI : IsScalarTower (MvPolynomial (Fin d) k) Q T := IsScalarTower.of_algebraMap_eq (fun b => by
    rw [halg]; rfl)
  exact Module.Flat.trans (MvPolynomial (Fin d) k) Q T

end PadicSections.G.FunctionFieldLanglands.FinSuccEquivFlatness
