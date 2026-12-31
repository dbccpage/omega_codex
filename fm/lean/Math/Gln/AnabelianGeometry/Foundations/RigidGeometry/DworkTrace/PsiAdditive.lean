import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ExistenceStatement
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.WordPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace BlkA1

open TruncatedWittModel

theorem psi_zero {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) :
    PsiSemilinearData.psi D 0 = 0 := by
  have h := (PadicSections.G.SemilinearSection.semi_holds _ q D 0 0 0).1
  rw [add_zero] at h
  simpa using h

def psiAddMonoidHom {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) : A →+ A where
  toFun := PsiSemilinearData.psi D
  map_zero' := psi_zero D
  map_add' a b := (PadicSections.G.SemilinearSection.semi_holds _ q D a b 0).1

theorem psi_sum {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) {J : Type}
    (s : Finset J) (f : J → A) : PsiSemilinearData.psi D (∑ j ∈ s, f j) = ∑ j ∈ s, PsiSemilinearData.psi D (f j) :=
  map_sum (psiAddMonoidHom D) f s

theorem iter_sum {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) {J : Type}
    (s : Finset J) (n : ℕ) (f : J → A) :
    (PsiSemilinearData.psi D)^[n] (∑ j ∈ s, f j) = ∑ j ∈ s, (PsiSemilinearData.psi D)^[n] (f j) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [psi_sum, ih]

theorem iter_semi {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) (n : ℕ)
    (b a : A) : (PsiSemilinearData.psi D)^[n] (D.si^[n] b * a) = b * (PsiSemilinearData.psi D)^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (⇑D.si)]
    simp only [Function.iterate_succ_apply]
    rw [(PadicSections.G.SemilinearSection.semi_holds _ q D _ 0 _).2, ih]

theorem wordOfDigits_nil {I : Type} {q : ℕ} (i : I) : ModelConstruction.xw ([] : List (I → Fin q)) i = 0 := by
  simp [ModelConstruction.xw]

theorem wordOfDigits_cons {I : Type} {q : ℕ} (d : I → Fin q) (u : List (I → Fin q)) (i : I) :
    ModelConstruction.xw (d :: u) i = (d i : ℕ) + q * ModelConstruction.xw u i := by
  unfold ModelConstruction.xw
  erw [Fin.sum_univ_succ]
  rw [Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ, mul_comm (q ^ (j : ℕ)) q, ← mul_assoc, mul_comm _ q, mul_assoc]
  rfl

theorem tr_congr {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (T : Module.End R M)
    (P Q : Submodule R M) (h : P = Q) (hP : ∀ x ∈ P, T x ∈ P) (hQ : ∀ x ∈ Q, T x ∈ Q) :
    LinearMap.trace R P (T.restrict hP) = LinearMap.trace R Q (T.restrict hQ) := by
  subst h; rfl

variable {W : Type} [CommRing W] {p : W} {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

theorem tw_psi (G : HzMdG.Geo W p ι q) (κ : ℕ)
    (hsi : ∀ i, (G.D κ).si (G.H κ i) = G.H κ i ^ q)
    (hT : ∀ d a, G.T d κ a = PsiSemilinearData.psi (G.D κ) ((∏ i, G.H κ i ^ ((d i : ℕ))) * a))
    (w : List (ι → Fin q)) (x : G.A κ) :
    G.toModel.ModelWordOperator κ w x = (PsiSemilinearData.psi (G.D κ))^[w.length] ((∏ i, G.H κ i ^ ModelConstruction.xw w i) * x) := by
  induction w generalizing x with
  | nil =>
    simp only [Model.ModelWordOperator, wordOfDigits_nil, pow_zero, Finset.prod_const_one, one_mul, List.foldl_nil, List.length_nil, Function.iterate_zero, id]
    rfl
  | cons d u ih =>
    have e : G.toModel.ModelWordOperator κ (d :: u) = G.toModel.ModelWordOperator κ u * G.toModel.T d κ := by
      have := PadicSections.G.GeoOfTrWp.tw_append G.toModel κ [d] u
      simpa [Model.ModelWordOperator] using this
    rw [e]
    show G.toModel.ModelWordOperator κ u (G.T d κ x) = _
    refine (ih _).trans ?_
    show ((PsiSemilinearData.psi (G.D κ))^[u.length] ((∏ i, G.H κ i ^ ModelConstruction.xw u i) * G.T d κ x) : G.A κ) =
      (PsiSemilinearData.psi (G.D κ))^[u.length + 1] ((∏ i, G.H κ i ^ ModelConstruction.xw (d :: u) i) * x)
    rw [hT]
    have hs : (G.D κ).si (∏ i, G.H κ i ^ ModelConstruction.xw u i) = (∏ i, G.H κ i ^ ModelConstruction.xw u i) ^ q := by
      rw [map_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, hsi, ← pow_mul, ← pow_mul, mul_comm]
    rw [← (PadicSections.G.SemilinearSection.semi_holds _ q (G.D κ) _ 0 _).2, hs,
      Function.iterate_succ_apply]
    congr 2
    have hB : (∏ i, G.H κ i ^ ModelConstruction.xw u i) ^ q = ∏ i, G.H κ i ^ (q * ModelConstruction.xw u i) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_comm]
    simp only [wordOfDigits_cons, pow_add, Finset.prod_mul_distrib]
    rw [hB]
    ring

end BlkA1
end G
end PadicSections
