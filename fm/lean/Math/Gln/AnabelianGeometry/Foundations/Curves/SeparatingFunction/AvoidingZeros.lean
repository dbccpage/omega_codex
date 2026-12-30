import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.AlgebraicNumbers.PadicEmbeddingValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.AlgebraicDependence
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.PrimitivePolynomial

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

def GrdNineDChooseB_psi {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (V : ValuationSubring L) (h : ∀ c ∈ O, algebraMap k₁ L c ∈ V) : O →+* V where
  toFun c := ⟨algebraMap k₁ L c, h c c.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem GrdNineDChooseB_psi_coe {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (V : ValuationSubring L) (h : ∀ c ∈ O, algebraMap k₁ L c ∈ V) :
    V.subtype.comp (GrdNineDChooseB_psi O V h) = (algebraMap k₁ L).comp (algebraMap O k₁) :=
  RingHom.ext fun _ => rfl

theorem GrdNineDChooseB_pair {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (hF : PadicSections.B.IsFunField k₁ L) (O : ValuationSubring k₁) (y y' : L) :
    ∃ Ψ : MvPolynomial (Fin 2) O, Ψ.map (IsLocalRing.residue O) ≠ 0 ∧
      eval₂ ((algebraMap k₁ L).comp (algebraMap O k₁)) ![y, y'] Ψ = 0 := by
  obtain ⟨P, hP0, hP⟩ := exists_aeval_eq_zero_of_isFunField hF ![y, y']
  obtain ⟨Ψ, c, -, hΨ, hr⟩ := GrdNineDChooseA_lift O P hP0
  refine ⟨Ψ, hr, ?_⟩
  rw [← eval₂_map, hΨ, eval₂_mul, eval₂_C]
  rw [aeval_def] at hP
  rw [hP, mul_zero]

theorem GrdNineDChooseB_point {k₁ : Type} [Field k₁] [IsAlgClosed k₁] (O : ValuationSubring k₁)
    {ι : Type} (S : Finset ι) (F : ι → MvPolynomial (Fin 2) O)
    (hF : ∀ i ∈ S, (F i).map (IsLocalRing.residue O) ≠ 0) :
    ∃ b : Fin 2 → O, ∀ i ∈ S, IsUnit (eval b (F i)) := by
  haveI := PadicSections.K.isAlgClosed_residueField_valuationSubring₈ O
  have hQ : (∏ i ∈ S, (F i).map (IsLocalRing.residue O)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 hF
  obtain ⟨x, hx⟩ := GrdNineDChooseA_avoid _ hQ
  choose b hb using fun j : Fin 2 => IsLocalRing.residue_surjective (x j)
  refine ⟨b, fun i hi => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  have h1 := hx i hi
  have hbx : (IsLocalRing.residue O) ∘ b = x := funext hb
  have h2 : IsLocalRing.residue O (eval b (F i)) ≠ 0 := by
    have : IsLocalRing.residue O (eval b (F i)) =
        eval ((IsLocalRing.residue O) ∘ b) ((F i).map (IsLocalRing.residue O)) := by
      rw [eval_map]
      exact eval₂_comp_left (IsLocalRing.residue O) (RingHom.id O) b (F i)
    rw [this, hbx]; exact h1
  by_contra hu
  exact h2 ((IsLocalRing.residue_eq_zero_iff _).2 hu)

end G
end PadicSections
