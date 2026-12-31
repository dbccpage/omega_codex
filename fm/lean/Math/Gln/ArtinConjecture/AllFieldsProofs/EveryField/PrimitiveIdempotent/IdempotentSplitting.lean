import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimitiveIdempotent.FittingDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimitiveIdempotent.FiniteEndomorphisms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.ComplexEndomorphismFinite
open CategoryTheory ArtinAllFields.OperatorCalculus ArtinAllFields.OperatorCalculus.Mod Polynomial

theorem idem_aux {R : Type*} [Ring R] {U G : R} (c : Commute U G) (hu : U * U * G = U) (hg : G * G = G)
    (hj : IsUnit (1 - G * (1 - U * G))) : U * G = G := by
  have hUG : U * G = U := by
    conv_lhs => rw [← hu]
    rw [mul_assoc (U * U) G G, hg, hu]
  have hGU : G * U = U := by rw [← c.eq, hUG]
  have hUU : U * U = U := by
    calc U * U = U * (U * G) := by rw [hUG]
      _ = U := by rw [← mul_assoc, hu]
  have hn : 1 - G * (1 - U * G) = 1 - G + U := by rw [hUG, mul_sub, mul_one, hGU]; abel
  rw [hn] at hj
  have hw : (1 - G + U) * (1 - G + U) = 1 - G + U := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hg, hGU, hUG, hUU]; abel
  obtain ⟨w, hw'⟩ := hj
  have := congrArg (· * (↑w⁻¹ : R)) hw
  simp only [← hw', mul_assoc, Units.mul_inv, mul_one] at this
  rw [hUG]
  have e : (1 - G + U) - 1 = 0 := by rw [← hw', this, sub_self]
  have : U - G = 0 := by rw [← e]; abel
  exact (sub_eq_zero.1 this)

variable {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B]

theorem exists_part {X P : Cx B} [∀ i, Module.Free B (P.X i)] [∀ i, Module.Finite B (P.X i)] (S : Finset ℤ)
    (z : ∀ i ∉ S, Subsingleton (P.X i)) (he : HomotopyEquiv P X) (c : X ⟶ X) (hc : Htpy (c ≫ c) c) :
    ∃ (Q : Cx B) (ι : Q ⟶ X) (π : X ⟶ Q), (∀ i, Module.Finite B (Q.X i) ∧ Module.Free B (Q.X i)) ∧ Minimal Q ∧
      Htpy (ι ≫ π) (𝟙 Q) ∧ Htpy (π ≫ ι) c := by
  have : Module.Finite B (P ⟶ P) := finite_end P S z
  have : Module.Finite B (End P) := this
  let g : End P := he.hom ≫ c ≫ he.inv
  obtain ⟨q, hu, hj⟩ := exists_fitting_quasi_inverse (B := B) g
  set u := aeval g q
  have cug : Commute u g := by simpa [u] using ((Polynomial.commute_X q).map (aeval g)).symm
  have a := HomotopyCategory.eq_of_homotopy _ _ he.homotopyInvHomId
  have b := HomotopyCategory.eq_of_homotopy _ _ he.homotopyHomInvId
  rw [CategoryTheory.Functor.map_id] at a b
  have a' : ∀ {Y} (h : (ho B).obj X ⟶ Y), (ho B).map he.inv ≫ (ho B).map he.hom ≫ h = h := fun h => by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, a, Category.id_comp]
  have b' : ∀ {Y} (h : (ho B).obj P ⟶ Y), (ho B).map he.hom ≫ (ho B).map he.inv ≫ h = h := fun h => by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, b, Category.id_comp]
  have hc' : (ho B).map c ≫ (ho B).map c = (ho B).map c := by rw [← CategoryTheory.Functor.map_comp]; exact htpy_iff.1 hc
  have hg : cl g * cl g = cl g := by
    change (ho B).map g ≫ (ho B).map g = (ho B).map g
    simp only [g, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [a', reassoc_of% hc']
  have key : cl u * cl g = cl g := by
    refine idem_aux (cug.map (clHom (Z := P))) ?_ hg ?_
    · change clHom u * clHom u * clHom g = clHom u
      rw [← map_mul, ← map_mul, hu]
    · have := (hj 1).map (clHom (Z := P))
      rw [map_one, one_mul, map_sub, map_one, map_mul, map_sub, map_one, map_mul] at this
      exact this
  let f : End P := u * g
  have ff : f ≫ f = f := by
    change f * f = f
    simp only [f]
    rw [mul_assoc, ← mul_assoc g u g, ← cug.eq, mul_assoc u g g, ← mul_assoc u u (g * g), ← mul_assoc (u * u) g g, hu]
  obtain ⟨Q0, i, e, ie, ei⟩ := IsIdempotentComplete.idempotents_split P f ff
  have fr (n : ℤ) := free_of_retract (i.f n) (e.f n) (by rw [← HomologicalComplex.comp_f, ie, HomologicalComplex.id_f])
  have : ∀ n, Module.Free B (Q0.X n) := fun n => (fr n).1
  have : ∀ n, Module.Finite B (Q0.X n) := fun n => (fr n).2
  obtain ⟨Q, α, β, mQ, ffQ, ab, ba⟩ := ArtinAllFields.OperatorCalculus.exists_minimal Q0
  refine ⟨Q, α ≫ i ≫ he.hom, he.inv ≫ e ≫ β, fun n => ⟨(ffQ n).2, (ffQ n).1⟩, mQ, ?_, ?_⟩
  · rw [htpy_iff]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [b', ← Category.assoc ((ho B).map i), ← CategoryTheory.Functor.map_comp, ie, CategoryTheory.Functor.map_id, Category.id_comp,
      ← CategoryTheory.Functor.map_comp, ab, CategoryTheory.Functor.map_id]
  · rw [htpy_iff]
    have ba' := htpy_iff.1 ba
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at ba'
    have hf : (ho B).map f = (ho B).map g := key
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% ba', ← Category.assoc ((ho B).map e), ← CategoryTheory.Functor.map_comp, ei]
    change (ho B).map he.inv ≫ (ho B).map f ≫ (ho B).map he.hom = (ho B).map c
    rw [hf]
    simp only [g, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [a', ← CategoryTheory.Functor.map_comp, a, Category.comp_id]

end ArtinAllFieldsProofs.ComplexEndomorphismFinite
