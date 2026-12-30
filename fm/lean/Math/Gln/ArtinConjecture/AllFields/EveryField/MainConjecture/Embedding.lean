import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Embedding.Lift
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
noncomputable section 
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} (hF : IsFixedField F.G) (hS : ∀ w ∈ S, w.IsFixed)
include hF hS

theorem exists_lift {G H : Type} [Group G] [Finite G] [Group H] (hG : IsPGroup p G) {π : G →* H} (surj : Function.Surjective π)
    (cent : π.ker ≤ .center G) {r : F.G →* H} (cont : IsLocallyConstant r) (unr : ∀ g ∈ inertiaOff F.G S.set, r g = 1)
    (l : ∀ v : S.primes, Dec v.1 →* G) (lc : ∀ v, IsLocallyConstant (l v)) (hl : ∀ v g, π (l v g) = r g) :
    ∃ (T : F.Lev) (x : F.G →* G), Mod S T ∧ IsLocallyConstant x ∧ π.comp x = r ∧ (∀ g ∈ inertiaOff F.G T.set, x g = 1) ∧
      (∀ v g, x g.1 = l v g) ∧ π.ker ≤ .closure (x '' inertiaOff F.G S.set) := 
  let ⟨T, x, a, b, c, d, e, f⟩ := CentralEmbeddingProblem.exists_lift hF hS hG surj cent cont unr l lc hl
  ⟨T, x, a, b, c, d, e, f.trans Subgroup.subset_closure⟩

theorem exists_class {N : Set (Place p)} (st : IsStable F.G N) (le : N ⊆ tames S) : ∃ T, Mod S T ∧ ∃ ψ ∈ T.homs (ZMod p),
    (∀ w ∈ N, ∃ g : F.G, ↑g ∈ w.I ∧ ψ g ≠ 0) ∧ (∀ w ∈ S.set \ N, ∀ g : F.G, ↑g ∈ w.D → ψ g = 0) ∧ ∃ g ∈ inertiaOff F.G S.set, ψ g ≠ 0 := 
  CentralEmbeddingProblem.exists_class hF hS st fun _ h => (le h).1

theorem exists_field {e : ℕ} {ψ} (h : ψ ∈ S.homs (ZMod (p ^ e))) : ∃ F', IsInGaloisPExtension F F' ∧ ∀ g : F.G, ↑g ∈ F'.G ↔ ψ g = 0 := 
  let ⟨L, le, fx, k⟩ := CentralEmbeddingProblem.exists_ker hF hS (CentralEmbeddingProblem.toHom h) (CentralEmbeddingProblem.homs_const h) fun _ => CentralEmbeddingProblem.homs_unr h
  ⟨L, ⟨le, fx, e, fun g hg => (k (⟨g, hg⟩ ^ p ^ e)).2 (show ψ _ = 0 by rw [CentralEmbeddingProblem.homs_pow h, ZMod.natCast_self, zero_mul])⟩, k⟩

theorem exists_omega {ψ β} (hψ : ψ ∈ S.homs (ZMod p)) (hβ : β ∈ S.homs (ZMod p)) {F' : Fld E} (le : F' ≤ F) (ker : ∀ g : F.G, ↑g ∈ F'.G ↔ ψ g = 0) :
    ∃ (T : F'.Lev) (e : ℕ), Mod T T ∧ ∃ ω ∈ T.homs (ZMod (p ^ (e + 1))), ∀ (s : F.G) (g g' : F'.G), g'.1 = s.1⁻¹ * g * s →
      ω g' = ω g + p ^ e * (ψ s * β (Fld.res le g)).val := CentralEmbeddingProblem.exists_omega hF hS hψ hβ le ker

end ArtinAllFields.EF.MC
