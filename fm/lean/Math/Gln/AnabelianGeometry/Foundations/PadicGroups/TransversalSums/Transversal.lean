import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.ShearMap

noncomputable section

open Classical

namespace PadicSections.G.TransversalBoxEmbedding

open PadicSections.G.PeriodicSumBox PadicSections.G.PadicShearMap

variable {l : ℕ} [Fact l.Prime] {r : ℕ}

def emb (m : ℕ) (u : Fin r → ℤ_[l]) (i : Fin r) (c : Fin r → ℕ) : Multiplicative (Fin r → ℤ_[l]) :=
  Multiplicative.ofAdd ((l : ℤ_[l]) ^ m • am u i (cf c))

def tr (m M : ℕ) (u : Fin r → ℤ_[l]) (i : Fin r) : Finset (Multiplicative (Fin r → ℤ_[l])) :=
  Finset.univ.image fun c : Fin r → Fin (l ^ (M - m)) => emb m u i fun j => (c j : ℕ)

theorem emb_inj (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l]) (hu : u i * ui = 1) {m M : ℕ}
    (hmM : m ≤ M) : Function.Injective fun c : Fin r → Fin (l ^ (M - m)) =>
      emb m u i fun j => (c j : ℕ) := by
  intro c c' h
  have h1 : (l : ℤ_[l]) ^ m • am u i (cf fun j => (c j : ℕ)) -
      (l : ℤ_[l]) ^ m • am u i (cf fun j => (c' j : ℕ)) = (l : ℤ_[l]) ^ M • 0 := by
    rw [smul_zero, sub_eq_zero]; exact Multiplicative.ofAdd.injective h
  have h2 := key_uniq u i ui hu hmM _ _ (fun j => (c j).isLt) (fun j => (c' j).isLt) 0 h1
  funext j; exact Fin.ext (congrFun h2 j)

theorem tr_card (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l]) (hu : u i * ui = 1) {m M : ℕ}
    (hmM : m ≤ M) : (tr m M u i).card = (l ^ (M - m)) ^ r := by
  rw [tr, Finset.card_image_of_injective _ (emb_inj u i ui hu hmM), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem tr_pow (u : Fin r → ℤ_[l]) (i : Fin r) {m M : ℕ} :
    ∀ h ∈ tr m M u i, ∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), h = γ₀ ^ l ^ m := by
  intro h hh
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hh
  exact ⟨Multiplicative.ofAdd (am u i (cf fun j => (c j : ℕ))), (pow_iff _ _ _).mpr rfl⟩

theorem tr_prop (u : Fin r → ℤ_[l]) (i : Fin r) (ui : ℤ_[l]) (hu : u i * ui = 1) {m M : ℕ}
    (hmM : m ≤ M) (γ : Multiplicative (Fin r → ℤ_[l]))
    (hγ : ∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), γ = γ₀ ^ l ^ m) :
    ∃! h, h ∈ tr m M u i ∧ ∃ γ₁ : Multiplicative (Fin r → ℤ_[l]), h⁻¹ * γ = γ₁ ^ l ^ M := by
  obtain ⟨γ₀, hγ₀⟩ := hγ
  have hg : Multiplicative.toAdd γ = (l : ℤ_[l]) ^ m • Multiplicative.toAdd γ₀ :=
    (pow_iff γ (Multiplicative.toAdd γ₀) m).mp (by rw [ofAdd_toAdd]; exact hγ₀)
  have key : ∀ h ∈ tr m M u i, ∀ γ₁ : Multiplicative (Fin r → ℤ_[l]), h⁻¹ * γ = γ₁ ^ l ^ M →
      ∃ c : Fin r → Fin (l ^ (M - m)), h = (emb m u i fun j => (c j : ℕ)) ∧
        (l : ℤ_[l]) ^ m • Multiplicative.toAdd γ₀ - (l : ℤ_[l]) ^ m • am u i (cf fun j => (c j : ℕ))
          = (l : ℤ_[l]) ^ M • Multiplicative.toAdd γ₁ := by
    intro h hh γ₁ h1
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hh
    refine ⟨c, rfl, ?_⟩
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow, toAdd_mul, toAdd_inv, hg] at h2
    rw [← h2, emb, toAdd_ofAdd]; abel
  obtain ⟨c, hc, s, hs⟩ := key_ex u i ui hu hmM (Multiplicative.toAdd γ₀)
  refine ⟨emb m u i (fun j => ((⟨c j, hc j⟩ : Fin (l ^ (M - m))) : ℕ)), ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨fun j => ⟨c j, hc j⟩, Finset.mem_univ _, rfl⟩
  · refine ⟨Multiplicative.ofAdd s, (pow_iff _ _ _).mpr ?_⟩
    rw [toAdd_mul, toAdd_inv, hg, ← hs, emb, toAdd_ofAdd]
    abel
  · rintro h' ⟨hh', γ₁, h1⟩
    obtain ⟨c', rfl, hc'⟩ := key h' hh' γ₁ h1
    have h3 : (l : ℤ_[l]) ^ m • am u i (cf fun j => (c' j : ℕ)) -
        (l : ℤ_[l]) ^ m • am u i (cf c) = (l : ℤ_[l]) ^ M • (s - Multiplicative.toAdd γ₁) := by
      rw [smul_sub, ← hs, ← hc']; abel
    have h4 := key_uniq u i ui hu hmM _ _ (fun j => (c' j).isLt) hc _ h3
    congr 1

end PadicSections.G.TransversalBoxEmbedding
