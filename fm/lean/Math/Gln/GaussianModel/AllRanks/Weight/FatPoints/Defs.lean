import Gln.GaussianModel.AllRanks.Weight.Defs

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms
open Maass (HaarGroup)

variable {E E' : Type} [VField E] {G : HaarGroup} (F : FunField (lin E) G)

structure FatPoint [VField E'] (φ : E →ᵥ E') (z : Laurent.Frame) where
  ker : F.K.Sub Unit → (lin E').Sub Unit
  map_smul {g : 𝔖} {B : F.K.Sub Unit} : g • z = z → B ⫫ z → ker (g • B) = g • ker B
  map_le {c : E} {B B' : F.K.Sub Unit} {a : E'} : c ⫫ z → B ⫫ z → B' ⫫ z → imageBy F.emb c B ≤ B' → ran a ≤ ker B → ran (φ c * a) ≤ ker B'
  map_top : ker ⊤ = ⊤

variable {F} in
def FatPoint.Near [VField E'] {φ : E →ᵥ E'} {z} (Ψ : F.FatPoint φ z) (c δ : ℝ) : Prop :=
  ∀ B, F.var.Subbundle₃ B → B ⫫ z → |1 - rk (Ψ.ker B) - c * (1 - rk B)| ≤ δ * c * (1 + F.var.ht B)

end Grand.FunField
