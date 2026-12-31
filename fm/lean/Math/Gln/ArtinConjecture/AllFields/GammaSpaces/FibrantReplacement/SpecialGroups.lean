import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.FreeGroup
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.Devissage
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.SmashMapAdjunction
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.ReducedProduct
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

theorem isEqv_of_exact (R : Type) [CommRing R] {A B C : SimplicialGammaGroup} (f : A ⟶ B) (g : B ⟶ C) (hB : Reduced (ofGrp.obj B))
    (hf : ∀ n K, Function.Injective ((f.app n).app K)) (hg : ∀ n K, Function.Surjective ((g.app n).app K))
    (h : ∀ n K, ((g.app n).app K).hom.ker = ((f.app n).app K).hom.range)
    (u : collapse.obj (Arrow.mk (ofGrp.map f)) ⟶ ofGrp.obj C) (hu : pushout.inl _ _ ≫ u = ofGrp.map g) : IsEqv R u :=
  FibrantReplacement.isEqv_of_exact' R f g hB hf hg h u hu

theorem exists_fibrant : ∃ (Q : GSp ⥤ SimplicialGammaGroup) (η : 𝟭 GSp ⟶ Q ⋙ ofGrp), ∀ X, Special (ofGrp.obj (Q.obj X)) ∧ IsEqv ℤ (η.app X) :=
  FibrantReplacement.exists_fibrant'

theorem hurewicz {G : SimplicialGammaGroup} (hG : Special (ofGrp.obj G)) (N : ℕ) (h : ∀ i < N, IsZero ((H ℤ i).obj (ofGrp.obj G))) (K : FinPt)
    (n : ℕ) (hn : n ≤ N) (x : (∂Δ[n] : SSet.{0}) ⟶ (level K).obj (ofGrp.obj G)) : ∃ y, (SSet.boundary n).ι ≫ y = x :=
  (Moore.steps hG N h n hn).2.2 K x

theorem bijective_H_pi (p a : ℕ) [Fact p.Prime] {J : Type} (G : J → SimplicialGammaGroup) (hG : ∀ j, Special (ofGrp.obj (G j))) (i : ℕ) :
    Function.Bijective fun x j => (H (ZMod (p ^ a)) i).map (piProj (fun j => ofGrp.obj (G j)) j) x := Moore.bijective_pi p a G hG i

theorem homology_reducedProduct (p a : ℕ) [Fact p.Prime] {J : Type} (l : Filter J) (G : J → SimplicialGammaGroup) (hG : ∀ j, Special (ofGrp.obj (G j))) (i : ℕ) :
    Function.Surjective ((H (ZMod (p ^ a)) i).map ((toReducedProduct l).app fun j => ofGrp.obj (G j))) ∧
    ∀ x, (H (ZMod (p ^ a)) i).map ((toReducedProduct l).app fun j => ofGrp.obj (G j)) x = 0 ↔
      ∀ᶠ j in l, (H (ZMod (p ^ a)) i).map (piProj (fun j => ofGrp.obj (G j)) j) x = 0 :=
  Moore.map_rprod l (fun j => ofGrp.obj (G j)) (fun j n K => (1 : ((G j).obj n).obj K)) (H (ZMod (p ^ a)) i)
    fun _ u => bijective_H_pi p a (fun j => G (u j)) (fun _ => hG _) i

theorem exists_loop : ∃ (Q Ω : GSp ⥤ GSp) (q : 𝟭 GSp ⟶ Q) (ε : Ω ⋙ susp 1 ⟶ Q) (η : 𝟭 GSp ⟶ susp 1 ⋙ Ω),
    ∀ X, IsEqv ℤ (q.app X) ∧ IsEqv ℤ (η.app X) ∧ (susp 1).map (η.app X) ≫ ε.app ((susp 1).obj X) = q.app ((susp 1).obj X) ∧
      ∀ p : ℕ, Function.Bijective (fun x : (H ℤ 0).obj X => p • x) → IsEqv (ZMod p) (ε.app X) := by
  obtain ⟨Q, q, h⟩ := exists_fibrant
  let ε : (Q ⋙ loop 1 ⋙ ofGrp) ⋙ susp 1 ⟶ Q ⋙ ofGrp := Functor.whiskerLeft Q (loopCounit 1)
  obtain ⟨η, e⟩ := Moore.exists_unit ε q fun X Y => Moore.bijective_counit (SSet.boundary 1) X (h Y).1.1
  have hε X p : Moore.Div p ((H ℤ 0).obj X) → IsEqv (ZMod p) (ε.app X) := Moore.eqv_counit_one (h X).1 p (q.app X) (h X).2
  refine ⟨_, _, q, ε, η, fun X => ⟨(h X).2, ?_, e X, hε X⟩⟩
  have : IsEqv ℤ (ε.app ((susp 1).obj X)) := hε _ 0 (Moore.div_zero (isZero_H_susp ℤ Nat.one_pos X))
  exact (isEqv_susp_iff ℤ 1 _).1 ((Moore.eqv_comp_right ((susp 1).map (η.app X)) this).1 ((congrArg (IsEqv ℤ) (e X)).mpr (h _).2))

end ArtinAllFields.GammaSpaceModel
