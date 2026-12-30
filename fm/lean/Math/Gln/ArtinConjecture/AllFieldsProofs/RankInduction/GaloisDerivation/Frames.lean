import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.FrameConjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ TrivSqZeroExt

theorem exists_frames {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ}
    {K : Type} [CommRing K] [IsDomain K] [IsCNL K]
    (P₀ : Sol F n K) (h₀ : IsSol S P₀) (hm : ∀ a, P₀.co a ∈ maximalIdeal K) (ht : ∀ j, P₀.t j ≠ 0)
    (X : F.G → El n (DualNumber K)) (hX : IsHom (fun j => inl (P₀.t j)) X)
    (hfst : ∀ g, (X g).map fst = P₀.x g)
    (ha : ∀ g j, (X g).a (fun j => inl (P₀.t j)) j = inl ((P₀.x g).a P₀.t j))
    (hdet : ∀ (v : WildPrime F) (g : Dec v.1), (g : F.G) ∈ Tors v.1 → (toMat (fun j => inl (P₀.t j)) (X g).y).det = 1) :
    ∃ C : ∀ v : WildPrime F, Dec v.1 → El n (DualNumber K),
      (∀ v g, (C v g).map fst = P₀.c v g) ∧ (∀ v, IsHom (fun j => inl (P₀.t j)) (C v)) ∧
      (∀ (v : WildPrime F) (g : Dec v.1), (g : F.G) ∈ Tors v.1 →
        (toMat (fun j => inl (P₀.t j)) (C v g).y).det = 1 ∧ ∀ j, (C v g).a (fun j => inl (P₀.t j)) j = 1) ∧
      ∀ (v : WildPrime F) (g : Dec v.1), groupLaw₂ (fun j => inl (P₀.t j)) (X g) ((P₀.j v).map inl) =
        groupLaw₂ (fun j => inl (P₀.t j)) ((P₀.j v).map inl) (C v g) := by
  choose k hkj hjk using fun v : WildPrime F => ArtinAllFieldsProofs.ConjugateFrameContinuity.exists_groupMul_inverse P₀.t (g := P₀.j v) fun c => hm (.j v c)
  let i : K →+* DualNumber K := inlHom K K
  let T : Fin n → DualNumber K := fun j => inl (P₀.t j)
  have hT : i ∘ P₀.t = T := rfl
  let q : DualNumber K →+* K := (fstHom K K K).toRingHom
  have hq : q ∘ T = P₀.t := funext fun j => fst_inl K _
  have hqi : ∀ g : El n K, (g.map i).map q = g := fun g => by ext <;> simp [q, i]
  have kj : ∀ v, groupLaw₂ T ((k v).map i) ((P₀.j v).map i) = 1 := fun v => by
    rw [← hT, ← map_groupMul, hkj, El.map_one]
  have jk : ∀ v, groupLaw₂ T ((P₀.j v).map i) ((k v).map i) = 1 := fun v => by
    rw [← hT, ← map_groupMul, hjk, El.map_one]
  refine ⟨fun v g => groupLaw₂ T (groupLaw₂ T ((k v).map i) (X g)) ((P₀.j v).map i), fun v g => ?_, fun v => ?_,
    fun v g hg => ?_, fun v g => ?_⟩
  · show (groupLaw₂ T (groupLaw₂ T ((k v).map i) (X g)) ((P₀.j v).map i)).map q = _
    rw [map_groupMul, map_groupMul, hq, hqi, hqi, show (X g).map q = P₀.x g from hfst g, groupMul_assoc, h₀.frame,
      ← groupMul_assoc, hkj, one_groupMul]
  · exact ArtinAllFieldsProofs.ConjugateFrameContinuity.isHom_conj hX (Dec v.1).subtype continuous_subtype_val (kj v) (jk v)
  · constructor
    · have e := congrArg Matrix.det (congrArg (toMat T) (congrArg El.y (kj v)))
      simp only [groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul, El.one_y, toMat_one, Matrix.det_one] at e
      show (toMat T (triangularAlgebraMul T (triangularAlgebraMul T ((k v).map i).y (X g).y) ((P₀.j v).map i).y)).det = 1
      simp only [toMat_orderMul, Matrix.det_mul, show (toMat T (X g).y).det = 1 from hdet v g hg, mul_one]
      exact e
    · intro j
      have e : ((k v).map i).a T j * ((P₀.j v).map i).a T j = 1 := by
        rw [← a_groupMul, kj, a_one]
      have e₀ : (k v).a P₀.t j * (P₀.j v).a P₀.t j = 1 := by
        rw [← a_groupMul, hkj, a_one]
      have f := congrArg (fun y : El n K => y.a P₀.t j) (h₀.frame v g)
      simp only [a_groupMul, (h₀.tors v g hg).2 j, mul_one] at f
      have hx : (P₀.x g).a P₀.t j = 1 := by
        linear_combination (k v).a P₀.t j * f + (1 - (P₀.x g).a P₀.t j) * e₀
      rw [a_groupMul, a_groupMul, ha, hx, inl_one, mul_one, e]
  · show groupLaw₂ T (X g) ((P₀.j v).map i) = groupLaw₂ T ((P₀.j v).map i) (groupLaw₂ T (groupLaw₂ T ((k v).map i) (X g)) ((P₀.j v).map i))
    rw [← groupMul_assoc, ← groupMul_assoc, jk, one_groupMul]

end ArtinAllFieldsProofs.GaloisDeformationChart
