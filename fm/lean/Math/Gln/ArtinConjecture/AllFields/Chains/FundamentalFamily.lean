import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.TopHomology
import Gln.ArtinConjecture.AllFields.Chains.Index
import Gln.ArtinConjecture.AllFields.Chains.Cuts.TorusBundle
import Gln.ArtinConjecture.AllFields.Chains.PullbackLatticeHomotopy
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Fib
variable {R G G' Γ I I' J 𝒜 𝒜' B M W Y : Type} [CommRing R] [Group G] [Group G'] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
  [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {𝔊 : Fib G' I'} {Δ Δ' : Subgroup G} {D D' : ℕ} {c c' : List I → ℤ}
  {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}

theorem IsDual.prod {Δ' c'} (v : 𝔉.Valid) (w : 𝔊.Valid) (h : 𝔉.IsDual Δ D c) (h' : 𝔊.IsDual Δ' D' c') :
    (𝔉.prod 𝔊).IsDual (Δ.prod Δ') (D + D') fun r => ∑ᶠ t : List I × List I', c t.1 * c' t.2 * ez (fun u => if u = r then 1 else 0) t.1 t.2 :=
  Cut.isDual_prod v w h h'

theorem IsDual.ext {Δ' c'} (v : 𝔉.Valid) (w : 𝔊.Valid) (h : 𝔊.IsDual Δ' D c') (q : Δ →* Δ') (hq : Surjective q) (V : Set I) (π : I → I')
    (hπ : π '' V = .univ) (act : ∀ γ : Δ, ∀ i ∈ V, 𝔉.act γ i ∈ V ∧ π (𝔉.act γ i) = 𝔊.act (q γ) (π i))
    (ok : ∀ s, s ≠ [] → (𝔉.ok s ↔ (∀ i ∈ s, i ∈ V) ∧ 𝔊.ok (s.map π))) (bd : ∀ s, s ≠ [] → 𝔉.ok s → (𝔉.bd s ↔ 𝔊.bd (s.map π)))
    {r : ℕ} (ι : Multiplicative (Fin r → ℤ) →* Δ) (inj : Injective ι) (ex : ι.range = q.ker)
    (ori : ∀ γ, ∃ A : Matrix (Fin r) (Fin r) ℤ, 0 < A.det ∧ ∀ x, γ * ι (.ofAdd x) * γ⁻¹ = ι (.ofAdd (A.mulVec x))) :
    ∃ c, 𝔉.IsDual Δ (D + r) c := by
  obtain ⟨z, k, -⟩ := Cut.exists_dual w h
  obtain ⟨x, k⟩ := k.ext (Fn.valid_res v Δ) q hq V π hπ act ok bd ι inj ex ori
  exact ⟨_, Cut.Dual.isDual (D := D + r) v k⟩

end ArtinAllFields.Ch.Fib
