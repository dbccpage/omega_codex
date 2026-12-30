import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.AbsoluteGaloisGroup
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ZpExtensions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
namespace ArtinSoluble

def GQ.IsComplexConjugation (c : GQ) : Prop := ∃ ι : Qb →+* ℂ, ∀ x, ι (c x) = starRingEnd ℂ (ι x)

namespace ClassicalResults
theorem anticyclotomic_rank {p : ℕ} [Fact p.Prime] {F M : Subgroup GQ} (hM : IsOpen (M : Set GQ)) (hle : M ≤ F)
    (h2 : M.relIndex F = 2) (hc : ∀ c : GQ, GQ.IsComplexConjugation c → c ∈ F ∧ c ∉ M) {v : QPlace} (hv : v.char = p)
    (hs : v.D ⊓ F ≤ M) {n : ℕ} (hn : n ≤ M.relIndex v.D) :
    ∃ (g : Fin n → M) (a : Fin n → M →ₜ* Multiplicative ℤ_[p]), (∀ i, (g i : GQ) ∈ v.I) ∧
      (∀ i j, a i (g j) = 1 ↔ i ≠ j) ∧
      (∀ i, ∀ c ∈ F, c ∉ M → ∀ x y : M, (y : GQ) = c * x * c⁻¹ → a i y = (a i x)⁻¹) ∧
      ∀ i (w : QPlace), (∀ s ∈ F, s • v ≠ w) → ∀ x : M, (x : GQ) ∈ w.I → a i x = 1 := open ComplementsTheory in by
  obtain ⟨F, _, rfl⟩ := GQ.exists_field (Subgroup.isOpen_mono hle hM)
  obtain ⟨M, _, rfl⟩ := GQ.exists_field hM
  have := FrobeniusInertiaGalois₂.nf F
  have := FrobeniusInertiaGalois₂.nf M
  rw [v.D_eq] at hs hn
  obtain ⟨g, a, h1, h2, h3, h4⟩ := CFT0.exists_anticyclotomic_characters (p := p) (k := M) (F := F) hle h2 hc v.isMaximal (hv ▸ v.char_mem) hs hn
  exact ⟨g, a, h1, h2, h3, fun i w hw => h4 i w.ideal w.isMaximal fun s hs e => hw s hs (QPlace.ext e)⟩

theorem padicInt_character_trivial_of_unramified {p : ℕ} [Fact p.Prime] {M : Subgroup GQ} (hM : IsOpen (M : Set GQ))
    (a : M →ₜ* Multiplicative ℤ_[p]) (h : ∀ (w : QPlace) (x : M), (x : GQ) ∈ w.I → a x = 1) (x : M) : a x = 1 := open ComplementsTheory in by
  obtain ⟨M, _, rfl⟩ := GQ.exists_field hM
  have := FrobeniusInertiaGalois₂.nf M
  exact (pow_eq_one_iff_left (mul_ne_zero CFT0.classNo_ne two_ne_zero)).1
    (CFT0.pow_eq_one_of_unramified (k := M) (θ := a.toMonoidHom) a.continuous (fun P hP => h ⟨P, hP⟩) x)
end ClassicalResults
end ArtinSoluble
