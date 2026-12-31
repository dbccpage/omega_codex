import Gln.GaussianModel.FiniteCovers.Entropy.GaussianModel
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Transport

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Split

variable {L L' : Lin} [World L] [World L'] {C : Constants L} {C' : Constants L'}

def Gauss.map (G : Gauss C) (φ : Ext L L') (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), C X → C' (φ X)) : Gauss C' :=
  haveI e := Flag.Map.isEmb_ofEmb (ι := Unit) φ.toEmb
  { site := G.site
    flag E := (G.flag E).map (.ofEmb φ.toEmb)
    neg E := (G.neg E).map (.ofEmb φ.toEmb)
    gate := toAut ((φ.onEnd Unit).toMonoidHom.comp (ofAut.comp G.gate)) fun γ => by
      have := φ.neutral_iff.2 (G.gate γ).2.1; rwa [Hom.map_graph] at this
    const_flag S k t := h _ _ (G.const_flag S k t)
    const_neg S k t := h _ _ (G.const_neg S k t)
    const_gate γ := by have := h _ _ (G.const_gate γ); rwa [Hom.map_graph] at this
    on_flag S k t := φ.on_iff.2 (G.on_flag S k t)
    on_neg S k t := φ.on_iff.2 (G.on_neg S k t)
    on_gate a := by have := φ.on_iff.2 (G.on_gate a); rwa [Hom.map_graph] at this
    gate_flag γ S k := DFunLike.ext _ _ fun t => φ.map_image.symm.trans congr(φ ($(G.gate_flag γ S k) t))
    gate_smul_neg γ S k := DFunLike.ext _ _ fun t => φ.map_image.symm.trans congr(φ ($(G.gate_smul_neg γ S k) t))
    law_flag S k := (e.law _).trans (G.law_flag S k)
    law_neg S k := (e.law _).trans (G.law_neg S k)
    flag_add_neg S k := by rw [← e.map_add, G.flag_add_neg]
    joint_neg S _ _ f := by rw [e.joint, e.law, e.law, G.joint_neg S f]
    part S k k' := by
      obtain ⟨y, c, o, law, free, add, near⟩ := G.part S k k'
      exact ⟨y.map (.ofEmb φ.toEmb), fun t => h _ _ (c t), fun t => φ.on_iff.2 (o t), (e.law _).trans law, by rw [e.joint, e.law, e.law, free],
        by rw [← e.map_add, add], (e.d2 ..).trans_le near⟩ }

end FiniteCoverTheory.Entropy
