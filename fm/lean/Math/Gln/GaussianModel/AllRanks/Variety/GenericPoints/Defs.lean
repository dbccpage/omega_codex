import Gln.GaussianModel.AllRanks.Variety.Systems

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set

variable {K F Ω ι : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F]

def values (p : ι → F →ₒ Ω) (V : Set F) : Submodule Ωᵐᵒᵖ (ι → Ω) := .span _ ((fun s k => p k s) '' V)

def rankAt (p : ι → F →ₒ Ω) (B : Finset ι) (V : Set F) : ℝ := (Rk (values (fun k : B => p k) V) ⊥).toReal

structure IsGeneric (j : K →ₒ Ω) (p : ι → F →ₒ Ω) : Prop where
  const (k a) : p k (emb K F a) = j a
  even {B B' : Finset ι} {V : Set F} : V.Finite → B.card = B'.card → rankAt p B V = rankAt p B' V
  le {B : Finset ι} {V : Set F} {Λ : ℝ} : B.Nonempty → V.Finite → 0 < Λ → excess K Λ V ∅ ≤ ((B.card : ℝ)⁻¹ + Λ⁻¹) * rankAt p B V

end Grand.Variety
