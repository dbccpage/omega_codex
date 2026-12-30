import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory
variable (𝔒 : Type) [CommRing 𝔒]

abbrev DiscRing₂ := MvPowerSeries (Fin 2) 𝔒
def DiscRing₂.s : DiscRing₂ 𝔒 := .X 0
def DiscRing₂.γ : DiscRing₂ 𝔒 := .X 1
def DiscRing₂.I : Ideal (DiscRing₂ 𝔒) := RingHom.ker MvPowerSeries.constantCoeff
open DiscRing₂

structure Tail where
  G : ModuleCat.{0} (DiscRing₂ 𝔒) ⥤ ModuleCat.{0} (DiscRing₂ 𝔒)
  [add : G.Additive] [lin : G.Linear (DiscRing₂ 𝔒)]
  formal : ∀ N N' (f : N ⟶ N'), (∀ k : ℕ, Function.Bijective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ I 𝔒 ^ k) (ModuleCat.Hom.hom f))) → IsIso (G.map f)
  quot : ∀ (N N' : ModuleCat (DiscRing₂ 𝔒)) [Module.Flat (DiscRing₂ 𝔒) N] (f : N ⟶ N'), ∀ c ≠ (0 : 𝔒), Function.Surjective f.hom →
    Function.Exact (fun v : N => (.C c : DiscRing₂ 𝔒) • v) f.hom → Function.Surjective (G.map f).hom ∧ Function.Exact (fun v : G.obj N => (.C c : DiscRing₂ 𝔒) • v) (G.map f).hom
  reg : ∀ (N : ModuleCat (DiscRing₂ 𝔒)) [Module.Flat (DiscRing₂ 𝔒) N], IsSMulRegular (G.obj N) (γ 𝔒) ∧ ∀ c ≠ (0 : 𝔒), IsSMulRegular (G.obj N) (.C c : DiscRing₂ 𝔒)
  div : ∀ N (v : G.obj N), ∃ w, s 𝔒 • w = v
  ι : 𝟭 _ ⟶ G
  s_ι : ∀ N v, s 𝔒 • (ι.app N).hom v = 0
  ι_surj : ∀ (N : ModuleCat (DiscRing₂ 𝔒)) [Module.Flat (DiscRing₂ 𝔒) N] (y : G.obj N), s 𝔒 • y = 0 → ∃ v, ∃ w : G.obj N, s 𝔒 • w = 0 ∧ y = (ι.app N).hom v + γ 𝔒 • w
  ι_inj : ∀ (N : ModuleCat (DiscRing₂ 𝔒)) [Module.Flat (DiscRing₂ 𝔒) N] (v : N) (w : G.obj N), (ι.app N).hom v = γ 𝔒 • w → v ∈ I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) N)
  shift : Fin 2 → ∀ N : ModuleCat.{0} 𝔒, AddMonoid.End (G.obj ((ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F.obj N))
  nat : ∀ a N N' (f : N ⟶ N') v, shift a N' ((G.map ((ArtinAllFields.OperatorCalculus.tens _).F.map f)).hom v) = (G.map ((ArtinAllFields.OperatorCalculus.tens _).F.map f)).hom (shift a N v)
  right : ∀ N v, s 𝔒 • shift 0 N v = v
  left : ∀ N v, shift 1 N (γ 𝔒 • v) = v
  comm : ∀ N v, shift 0 N (shift 1 N v) = shift 1 N (shift 0 N v) ∧ shift 0 N (γ 𝔒 • v) = γ 𝔒 • shift 0 N v ∧ shift 1 N (s 𝔒 • v) = s 𝔒 • shift 1 N v
attribute [instance] Tail.add Tail.lin

variable {𝔒} in
abbrev Tail.cx (𝕄 : Tail 𝔒) : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒) ⥤ ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒) := 𝕄.G.mapHomologicalComplex _

end ArtinAllFields.EF.BlockStep₂
