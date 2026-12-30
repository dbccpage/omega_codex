import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusRanks.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.ReductionModP
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.Basis
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.NormKernel
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n N : ℕ}
  {w₀ : Place p}

theorem comp_mul {A : Type} [CommRing A] {η : F.G → A} (h : η ∈ S.homs A) (v) (a b : S.H) : comp S η v (a * b) = comp S η v a + comp S η v b := ArtinAllFieldsProofs.TorusComponentRanks.comp_mul' h v a b
open Classical in
theorem comp_loc {A : Type} [CommRing A] {η : F.G → A} (h : η ∈ S.homs A) (v : S.primes) {w : Place p} {g : F.G} (hg : ↑g ∈ w.D) :
    comp S η v (S.loc w g) = if v.1 = F.prime w then η g else 0 := ArtinAllFieldsProofs.TorusComponentRanks.comp_loc' h v hg

theorem exists_seen (h : ψ ∈ S.homs ℤ_[p]) (w₀ N) : ∃ A : Subgroup (S.Tor (N + 1)), ↑A = seen S ψ w₀ N ∧ IsClosed (A : Set (S.Tor (N + 1))) := ArtinAllFieldsProofs.TorusComponentRanks.exists_seen' h w₀ N

namespace IsTwin
variable (h : IsTwin S ψ ξ)
include h

theorem ranks (l : IsLayer ψ n ψ') : splitRank (S.above l.le) ψ' = p ^ n * splitRank S ψ ∧ inertRank (S.above l.le) ψ' = inertRank S ψ := ArtinAllFieldsProofs.TorusComponentRanks.ranks' h l

theorem nrm_le_range (l : IsLayer ψ n ψ') : nrm S ψ ⊆ Set.range ((S.above l.le).mapH S l.le) := ArtinAllFieldsProofs.TorusComponentRanks.nrm_le_range' h l
theorem torsion_le_range (l : IsLayer ψ n ψ') {t : S.Tor N} (ht : IsOfFinOrder t) : t ∈ Set.range ((S.above l.le).toTor S N l.le) := ArtinAllFieldsProofs.TorusComponentRanks.torsion_le_range' h l ht
theorem seen_le (l : IsLayer ψ n ψ') (hw : w₀ ∈ S) (hd : w₀.IsDeep F.G) (hv : ¬ Van ψ w₀) {t} (ht : t ∈ seen S ψ w₀ N) :
    ∃ a, ∃ b ∈ lam S ψ w₀ N, t = (S.above l.le).toTor S _ l.le a * b := ArtinAllFieldsProofs.TorusComponentRanks.seen_le' h l hw hd hv ht

theorem seen_mul (w₀) (t : S.Tor (N + 1)) : ∃ a ∈ seen S ψ w₀ N, ∃ b ∈ seen S (ψ + ξ) w₀ N, t = a * b := ArtinAllFieldsProofs.TorusComponentRanks.seen_mul' h w₀ t

theorem seen_bar {t} (ht : t ∈ seen S (bar ψ) w₀ N) : ∃ a ∈ seen S ψ w₀ N, ∃ b, t = a * b ^ p := ArtinAllFieldsProofs.TorusHomComponents.seen_bar h ht
theorem seen_bar₂ {t} (ht : t ∈ seen S (bar ψ) w₀ N ∩ seen S (bar ξ) w₀ N) :
    ∃ a ∈ seen S ψ w₀ N ∩ seen S (ψ + ξ) w₀ N, ∃ b, t = a * b ^ p := ArtinAllFieldsProofs.TorusHomComponents.seen_bar₂ h ht

theorem lam_map (l : IsLayer ψ n ψ') (w₀) : (S.above l.le).toTor S _ l.le '' lam _ ψ' w₀ N ⊆ lam S ψ w₀ N := ArtinAllFieldsProofs.TorusHomComponents.lam_map h l w₀

theorem lam_basis (w₀ N) : ∃ t : Fin ((N + 1) * inertRank S ψ + 1) → S.Tor (N + 1),
    (Subgroup.closure (Set.range t)).topologicalClosure = (Subgroup.closure (lam S ψ w₀ N)).topologicalClosure := ArtinAllFieldsProofs.TorusHomComponents.lam_basis h w₀ N

variable {g₀ : F.G}

theorem conj_iterate (l : IsLayer ψ n ψ') (hg : ∀ a ∈ F'.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ F'.G) (t : (S.above l.le).Tor N) :
    (⇑(torMap N ((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg)))^[p ^ n] t = t := ArtinAllFieldsProofs.TorusHomComponents.conj_iterate h.hom l hg t

theorem mem_closure_lam_up_to_torsion (l : IsLayer ψ n ψ') (h₀ : ψ g₀ = 1) (hg : ∀ a ∈ F'.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ F'.G) {a : (S.above l.le).H}
    (ha : (S.above l.le).mapH S l.le a ∈ torsionUniformiserSubgroup S ψ) (w₀) (i : Fin (N + 1)) :
    ∃ (e : ℕ) (y : _), (S.above l.le).emb i (a ^ p ^ e / ((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg y / y)) ∈ Subgroup.closure (lam _ ψ' w₀ N) := ArtinAllFieldsProofs.TorusHomComponents.exists_emb_pow_div_mem_closure h l h₀ hg ha w₀ i

theorem exists_norm_pow (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) {a} (ha : a ∈ S.U) :
    ∃ b ∈ (S.above l.le).U, (S.above l.le).mapH S l.le b = a ^ p ^ n := ArtinAllFieldsProofs.TorusHomComponents.exists_norm_pow h.hom l hS' ha

end IsTwin
end ArtinAllFields.BaseChange₃
