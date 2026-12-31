import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart07.Part01
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.StatementPart02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart03.StatementPart02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.Part04


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.T
open ProPGrothendieck.MotivicMarkedExtensions AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)

theorem t3b_of_atEveryPrime (kw : B.NormOfCharacterAtEveryPrime) (hs : B.HSAtEveryPrime) (sp : WeightsGiveSimplePartsAtEveryPrime) (e8 : E8AtEveryPrime) : E.B.T3AtEveryPrime := by
  rintro p _ K Ω P E _ _ _ _ _ _ _ _ _ _ _ j π p2 xt s tq ι N κ' eN k'
  obtain ⟨pro, g, a, b, sf⟩ := id s
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p := ⟨P, g, a, b, p2, pro, sf⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := ι.charZero
  obtain ⟨cj, ij, cπ, sπ, ex⟩ := id xt
  have : j.range.Normal := ex ▸ inferInstance
  obtain ⟨κ, ck, k⟩ := SurfaceGroupOuterActions.C.exists_continuous_conj_action_on_normal cj ij
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun y => ij ((k _ y).trans (by simp))
  obtain rfl : N = pairsOverEmbedding π ι := SetLike.coe_injective eN
  obtain rfl : κ' = κ.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding π ι).subtype) := MonoidHom.ext fun z => MulEquiv.ext fun d => ij ((k' z d).trans (k _ d).symm)
  have : CompactSpace (pairsOverEmbedding π ι) := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι cπ).isCompact
  have : Pf (pairsOverEmbedding π ι) := {}
  have kr : ((MonoidHom.snd _ _).comp (pairsOverEmbedding π ι).subtype).ker.map (κ.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding π ι).subtype)) = MulAut.conj.range := le_antisymm (by
    rintro _ ⟨z, o, rfl⟩
    exact (ex.le (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun o _)))).imp fun q e => (kj q).symm.trans (congrArg κ e)) (by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨(j q, 1), fun y => congrArg (fun s : Ω ≃ₐ[K] Ω => ι (s y)) (ex.ge ⟨q, rfl⟩)⟩, rfl, kj q⟩)
  exact e8 p Y (pairsOverEmbedding π ι) (κ.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding π ι).subtype)) (ck.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)) (kr.ge.trans (Subgroup.map_le_range ..)) ((MonoidHom.snd _ _).comp (pairsOverEmbedding π ι).subtype)
    (continuous_snd.comp continuous_subtype_val) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι sπ) kr fun O n => (sp p Y E κ ck (by rintro _ ⟨q, rfl⟩; exact ⟨_, kj q⟩)
      (kw p K Ω P E _ _ p2 xt s tq κ k) O n).imp fun U => .imp_right fun h y y' => let ⟨ab, S, c, a, b, d, e, f⟩ := h y y'
        ⟨ab, S, c, a, b, d, e, fun ψ u v w x => hs p K Ω P E _ _ p2 xt s tq κ k ι _ U rfl ψ u (f ψ u v w x)⟩

end ProPGrothendieck.MonodromyTensorLemmas.T
