import Gln.GaussianModel.AllRanks.Weight.Points.UltraproductLimit

noncomputable section

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Filter Topology

variable {E L I ι : Type} [VField E] [VField L] [Finite ι] {G : Maass.HaarGroup} {F : FunField (lin E) G} {U : Ultrafilter I} {K : I → Type}
  [∀ i, VField (K i)]

namespace VPoint

variable (Λ : Lim U K L) (x : ∀ i, F.VPoint (K i))

@[simps hom] def lim : F.VPoint L := ⟨Λ.emb (x · |>.hom), (limPoint Λ).comp (.ulim U (x · |>.pt)), by simp⟩

theorem lim_pt (B : F.K.Sub ι) : (lim Λ x).pt B = limPoint Λ (Maass.ulim U fun i => (x i).pt B) := rfl

theorem tendsto_lim : Tendsto (fun i => (x i).space) U (𝓝 (lim Λ x).space) :=
  Space.tendsto_iff.2 fun s B a => tendsto_lenQuot_lim Λ (.image (x · |>.hom) a) (fun i => (x i).pt B) s

end VPoint

variable (F) in
instance : CompactSpace F.Space := ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ => by
  choose K _ x e using Space.exists_point (F := F)
  obtain ⟨L, _, Λ, -⟩ := exists_lim U K
  exact ⟨_, trivial, (VPoint.tendsto_lim Λ x).congr e⟩⟩

end Grand.FunField
