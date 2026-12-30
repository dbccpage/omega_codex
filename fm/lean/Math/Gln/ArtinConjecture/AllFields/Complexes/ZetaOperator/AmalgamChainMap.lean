import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamBasic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.PartitionsOfUnity
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Levi
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.TraceRigidity
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
open AmalgamFibre
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} (h : H.Ok χ)
include h

theorem isHom_mirrorChainMap (a T B) : (H.mir χ a T).IsCo (highCo X S χ a (H.high χ B).of) ∧ IsHom 0 (H.mirrorChainMap χ a T (H.high χ B)) :=
  ⟨(ParabolicAmalgam.tgt_high h).isCo, (ParabolicAmalgam.tgt_high h).isHom⟩

theorem mirrorChainMap_end (a b) : IsHom 0 (H.mirrorChainMap χ a {endPos n b} (H.edge χ b)) ∧
    (∀ x, H.mirrorChainMap χ a .univ (H.high χ .univ) (inc _ _ x) = X.endIn S b H.π χ H.𝓘 _ (H.mirrorChainMap χ a {endPos n b} (H.edge χ b) x)) ∧ ∀ c x,
    H.mirrorChainMap χ a .univ (H.high χ {c}) (inc _ _ x) = if b = c then inc _ _ (H.mirrorChainMap χ a {endPos n b} (H.edge χ b) x) else 0 := by
  have e : ParabolicAmalgam.Tgt χ a {b} {endPos n b} H (H.edge χ b) := ParabolicAmalgam.tgt_rel h (Set.notMem_empty b)
  have k : ParabolicAmalgam.Tgt χ a .univ {endPos n b} H (X.endPart S b H.π χ H.𝓘) := ParabolicAmalgam.tgt_rel h (by simp)
  refine ⟨e.isHom, fun x => ?_, fun c x => ?_⟩ <;> rw [(ParabolicAmalgam.tgt_high h).mirrorChainMap_inc (ParabolicAmalgam.tgt_high h) (Set.subset_univ _)]
  · rw [← k.inc_mirrorChainMap e End.isMap_ends, h.endIn_map, k.inc_mirrorChainMap (ParabolicAmalgam.tgt_high h) End.isMap_high]
  split_ifs with i
  · subst i
    exact (e.inc_mirrorChainMap (ParabolicAmalgam.tgt_high h) ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1,
      fun _ _ _ _ z => by rw [List.map_id]; exact z⟩ x).symm
  · exact (ParabolicAmalgam.tgt_high (B := {c}) h).mirrorChainMap_zero i x

theorem toLevi_mirrorChainMap (κ : X.KroneckerData R) (b) : ∃ c : Rˣ, ∀ a, Htpy R (-(deg K * n : ℕ)) (X.toLevi S b H.π χ H.𝓘 {b} ∘ H.mirrorChainMap χ a {endPos n b} (H.edge χ b))
    ⇑(c.val • (H.mir χ a {endPos n b}).cap (X.leviSys S H.π χ H.𝓘) AmalgamVertex.levi (deg K * n) (H.valCap χ a κ)) := by
  have tr : X.IsCellTrace S b (X.cellTr n R S b) := X.isCellTrace h.lev
  obtain ⟨c, k⟩ := ParabolicAmalgam.htpy_cap (ParabolicAmalgam.isDistributionCocycle_kc κ) (ParabolicAmalgam.monic_kronecker_of_isNilpotent κ h.nil h.pos) (ParabolicAmalgam.Cell.isDistributionCocycle_cell_trace h.lev tr) (ParabolicAmalgam.Cell.monic h.lev h.nil tr) h h.kunneth.1
  exact ⟨c, fun a => by rw [ParabolicAmalgam.valCap_eq]; exact (ParabolicAmalgam.toLevi_cap h a b).trans (k a)⟩

end ArtinAllFields.Zeta
