import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA

theorem dmul_zero_exponent_eq_omul {J : Type} [Fintype J] {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (l : J → R) (y z : Gal.Mat n R) :
    scaledMul (0 : Exp J n) t l y z = Gal.triangularAlgebraMul t y z := by
  ext i k
  simp [scaledMul, Gal.orderMul_apply]

theorem x_map_one_and_map_mul_of_isPl {p : ℕ} [Fact p.Prime] {D : Setting p} {J : Type} [Fintype J] {n : ℕ} {R : Type} [CommRing R]
    {Λ : Type} [CommRing Λ] [Algebra Λ R] {S : D.K.Lev} {P : Pl D J n R} {H : Subgroup (𝔾 p)} (hP : IsPlainSolution (0 : Exp J n) H Λ S P)
    (hH : D.K.G ≤ H) :
    (P.x 1).y = 1 ∧ ∀ g h : D.K.G, (P.x (g * h)).y = Gal.triangularAlgebraMul P.t (P.x g).y (P.x h).y := by
  refine ⟨?_, fun g h => ?_⟩
  · rw [hP.x]
    exact hP.junk _ (Or.inr (Or.inl rfl))
  · rw [hP.x, hP.x, hP.x]
    have e := hP.mul g.1 (hH g.2) h.1 (hH h.2)
    rw [LocalAtP.star, if_pos (D.K.le g.2), Pl.mul, dmul_zero_exponent_eq_omul] at e
    exact e

theorem exists_hom {G : Type} [Group G] {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (y : G → Gal.Mat n R)
    (one : y 1 = 1) (mul : ∀ g h, y (g * h) = Gal.triangularAlgebraMul t (y g) (y h)) (dual : Bool) :
    ∃ φ : G →* Gal.Mat n R, ⇑φ = fun g => Gal.toMat t (cond dual (y g⁻¹)ᵀ (y g)) := by
  refine ⟨{ toFun := fun g => Gal.toMat t (cond dual (y g⁻¹)ᵀ (y g)), map_one' := ?_, map_mul' := fun g h => ?_ }, rfl⟩
  · cases dual <;> simp [one]
  · cases dual
    · simp [mul, Gal.toMat_orderMul]
    · simp [mul, Gal.orderMul_transpose, Gal.toMat_orderMul]

end ArtinAllFieldsProofs.ArcExistence
