import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Conjugation
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}

structure StepUnits (h : S.HasStep S' ψ) where
  g : F.G
  norm : S'.U₀ → S.U₀
  act : S'.U₀ → S'.U₀
  σ : S'.U₀
  u : S'.U₀
  e : S'.U₀
  conj : S'.ConjBy S' g
  norm_eq : ∀ a, (norm a).1 = S'.mapH S h.step.le a
  act_eq : ∀ a, (act a).1 = conj.onH a
  kummer_act : ∀ a x, S'.kummerClass (act a) (conj.onG x) = S'.kummerClass a x
  order : ∀ a, act^[p] a = a
  act_σ : act σ = σ
  pow_σ : σ.1 ^ F'.q = 1
  kummer_sigma : S'.kummerClass σ = F'.σ
  act_e : (act e).1 = e * u.1 ^ F'.q
  norm_σ : S.kummerClass (norm σ) = 0
  norm_u : S.kummerClass (norm u) = F.σ
  norm_e : S.kummerClass (norm e) = ψ

def Pencil.IsRes {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {𝓔 : Eis Λ S.U₀} {𝓔' : Eis Λ' S'.U₀} (h : S.HasStep S' ψ)
    (Pn : Pencil 𝓔 m) (Pn' : Pencil 𝓔' m) (ret : Λ' →+* Λ) : Prop :=
  ∃ c : Pn'.A →+* Pn.A, Function.Bijective c ∧ (∀ g, (Pn'.ρ g).map c = Pn.ρ (Fld.res h.step.le g)) ∧
    ∀ μ, ret (Pn'.f μ) = Pn.f (mapCoeff _ c (push _ (Cl.map (K := F.G) (L := F'.G) h.step.le h.set_eq.le) μ))

variable {σ : Spot Th S j}

def Spot.Seed.links (e : σ.Seed) : Set (Ideal S.Λ) :=
  {𝔭 | S.IsLink 𝔭 ∧ ∃ i k, 𝔭 = S.ratios σ.δ.centre i k ∨ 𝔭 = S.ratios (σ.δ.map e.φ).centre i k}

variable (ψ) in
structure Spot.Family.ContinuationStepSetting (fam : σ.Family b) (e : σ.Seed) (y : Point σ.Λ) (le : F' ≤ F) : Prop where
  above : e.𝔢 ≤ y.ker
  nodal : σ.eis.Nodal y.ker
  sing : σ.eis.sing ≤ y.ker
  step : S.HasStep (S.above le) ψ
  inert : ∀ w ∈ pPlaces p, ¬ BaseChange₃.Van ψ w
  links : ∀ 𝔭 ∈ e.links, S.zetaDifferential ψ ∉ 𝔭 ∧ (S.above le).IsLink (𝔭.comap (BaseChange₃.norm S le))
  order : ∃ a : S.U₀, S.kummerClass a = ψ ∧ σ.eis.der a (σ.eis.dL a) ∉ y.ker
  versal : IsVersal (Iwasawa fam.A S.LevelClassGroup) (S.above le) ((fam.M.base (y.comap fam.f).k).comp (Fld.res le).toMonoidHom)
    {g | ∃ v, Wild v ∧ g ∈ Dec v}

end ArtinAllFields.EisensteinContinuation₃
