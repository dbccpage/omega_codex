import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeFreeModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.MatrixBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Loom

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Diagonal.Seeds Model
open MulOpposite (op)

variable {P Ψ ι J : Type} [Divisors P] {d : ℕ} {X : Model P d} (S : Loom X) [OpField Ψ] [Fintype ι] [Fintype J]

local notation "𝚽" => UltraPower X.F tripleUltrafilter

def Spans (j : 𝚽 →ₒ Ψ) (v : ι → J → S.U) (c : ι → Ψ) (r : ENNReal) : Prop := ∀ ⦃n : ℕ⦄ (u : Fin n → S.U) (x : ι → Fin n → J → 𝚽),
  (∀ i l, v i l = ∑ k, op (x i k l) • u k) → r ≤ Rk (mat Ψᵐᵒᵖ Ψ (.of fun k l => ∑ i, j (x i k l) * c i)).range ⊥

def Stays : Prop := ∀ (Y : X.Over) (j : 𝚽 →ₒ Y.flat.Fn), (∀ z, j (.mk tripleUltrafilter z) = mk₃ (Y.embed <| Y.change.hom <| z ·)) →
  ∀ ⦃ι J : Type⦄ [Fintype ι] [Fintype J] ⦃D⦄ ⦃s : ι → X.self.Fn⦄ ⦃c : ι → Y.flat.C⦄ ⦃v : J → S.U⦄, IsConvex D → (∀ i, s i ∈ X.self.secs D) →
    IsUnit (∑ i, j (raise (s i)) * emb _ _ (c i)) → (∀ l, v l ∈ image2 (fun a u => S.x (od a) • u) (X.self.secs D) S.gens) →
      S.Spans j (fun i l => S.x (ev (s i)) • v l) (fun i => emb _ _ (ev (ev (ev (c i))))) (Rk (.span 𝚽ᵐᵒᵖ (range v)) ⊥)

end FormsAsCovers.Summit.Far.Halves.Loom
