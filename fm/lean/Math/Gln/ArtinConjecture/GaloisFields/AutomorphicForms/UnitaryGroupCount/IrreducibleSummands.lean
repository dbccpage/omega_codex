import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Matrix.Mul
set_option autoImplicit false
open scoped Matrix Classical
namespace ArtinGaloisProofs.EquivariantMapDecomposition

variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
  (T : G → V →ₗ[K] V) (Q₁ Q₂ : G → Prop) (c : G → K) (L : G → Matrix (Fin d) (Fin d) K)

def EquivariantMapsInto (W : Submodule K V) : Set ((Fin d → K) →ₗ[K] V) :=
  {φ | (∀ v, φ v ∈ W) ∧ ∀ g, Q₁ g → Q₂ g → ∀ v, T g (φ v) = c g • φ (L g *ᵥ v)}

omit [Field K] in
theorem eq_of_add_eq_add_of_inf_eq_bot {K : Type} [Field K] [Module K V] {a X : Submodule K V} (h : a ⊓ X = ⊥) {p q r s : V}
    (hp : p ∈ a) (hq : q ∈ a) (hr : r ∈ X) (hs : s ∈ X) (e : p + r = q + s) : p = q ∧ r = s := by
  have e1 : p - q = s - r := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
  have h1 : p - q ∈ a ⊓ X := ⟨sub_mem hp hq, by rw [e1]; exact sub_mem hs hr⟩
  rw [h, Submodule.mem_bot, sub_eq_zero] at h1
  subst h1
  exact ⟨rfl, add_left_cancel e⟩

theorem split2 {a X : Submodule K V} (h : a ⊓ X = ⊥) (ha : ∀ g, ∀ f ∈ a, T g f ∈ a)
    (hX : ∀ g, ∀ f ∈ X, T g f ∈ X) {φ : (Fin d → K) →ₗ[K] V} (hφ : φ ∈ EquivariantMapsInto T Q₁ Q₂ c L (a ⊔ X)) :
    ∃ φa ∈ EquivariantMapsInto T Q₁ Q₂ c L a, ∃ φx ∈ EquivariantMapsInto T Q₁ Q₂ c L X, φ = φa + φx := by
  choose y hy z hz e using fun j : Fin d => Submodule.mem_sup.1 (hφ.1 (fun i => if j = i then 1 else 0))
  let φa : (Fin d → K) →ₗ[K] V := ∑ j, (LinearMap.proj j : (Fin d → K) →ₗ[K] K).smulRight (y j)
  let φx : (Fin d → K) →ₗ[K] V := ∑ j, (LinearMap.proj j : (Fin d → K) →ₗ[K] K).smulRight (z j)
  have ea : ∀ v, φa v = ∑ j, v j • y j := fun v => by simp [φa]
  have ex : ∀ v, φx v = ∑ j, v j • z j := fun v => by simp [φx]
  have ma : ∀ v, φa v ∈ a := fun v => by rw [ea]; exact sum_mem fun j _ => a.smul_mem _ (hy j)
  have mx : ∀ v, φx v ∈ X := fun v => by rw [ex]; exact sum_mem fun j _ => X.smul_mem _ (hz j)
  have es : ∀ v, φ v = φa v + φx v := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ φ v, ea, ex, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e j, smul_add]
  have eφ : φ = φa + φx := LinearMap.ext fun v => by rw [es, LinearMap.add_apply]
  have key : ∀ g, Q₁ g → Q₂ g → ∀ v,
      T g (φa v) = c g • φa (L g *ᵥ v) ∧ T g (φx v) = c g • φx (L g *ᵥ v) := by
    intro g h1 h2 v
    have := hφ.2 g h1 h2 v
    rw [es v, es (L g *ᵥ v), map_add, smul_add] at this
    exact eq_of_add_eq_add_of_inf_eq_bot h (ha g _ (ma v)) (a.smul_mem _ (ma _)) (hX g _ (mx v)) (X.smul_mem _ (mx _)) this
  exact ⟨φa, ⟨ma, fun g h1 h2 v => (key g h1 h2 v).1⟩, φx, ⟨mx, fun g h1 h2 v => (key g h1 h2 v).2⟩, eφ⟩

theorem span_fin (P : Set (Submodule K V)) (hinv : ∀ π ∈ P, ∀ g, ∀ f ∈ π, T g f ∈ π)
    (hirr : ∀ π ∈ P, ∀ π' ≤ π, (∀ g, ∀ f ∈ π', T g f ∈ π') → π' = ⊥ ∨ π' = π)
    (s : Finset (Submodule K V)) (hs : ↑s ⊆ P) :
    EquivariantMapsInto T Q₁ Q₂ c L (s.sup id) ⊆ Submodule.span K (⋃ π ∈ P, EquivariantMapsInto T Q₁ Q₂ c L π) := by
  induction s using Finset.induction_on with
  | empty =>
    intro φ hφ
    have : φ = 0 := LinearMap.ext fun v => by simpa using hφ.1 v
    rw [this]; exact zero_mem _
  | insert a s ha ih =>
    have hs' : ↑s ⊆ P := fun x hx => hs (Finset.mem_insert_of_mem hx)
    have haP : a ∈ P := hs (Finset.mem_insert_self a s)
    have hXinv : ∀ g, ∀ f ∈ s.sup id, T g f ∈ s.sup id := fun g => by
      have : s.sup id ≤ (s.sup id).comap (T g) := Finset.sup_le fun π hπ f hf =>
        Finset.le_sup (f := id) hπ (hinv π (hs' hπ) g f hf)
      exact fun f hf => this hf
    intro φ hφ
    rw [Finset.sup_insert] at hφ
    rcases hirr a haP (a ⊓ s.sup id) inf_le_left
      (fun g f hf => ⟨hinv a haP g f hf.1, hXinv g f hf.2⟩) with h | h
    · obtain ⟨φa, hφa, φx, hφx, rfl⟩ := split2 T Q₁ Q₂ c L h (hinv a haP) hXinv hφ
      exact add_mem (Submodule.subset_span (Set.mem_biUnion haP hφa)) (ih hs' hφx)
    · have hle : a ≤ s.sup id := by rw [← h]; exact inf_le_right
      refine ih hs' ⟨fun v => ?_, hφ.2⟩
      have := hφ.1 v
      rwa [id, sup_eq_right.2 hle] at this

theorem span_all (P : Set (Submodule K V)) (hinv : ∀ π ∈ P, ∀ g, ∀ f ∈ π, T g f ∈ π)
    (hirr : ∀ π ∈ P, ∀ π' ≤ π, (∀ g, ∀ f ∈ π', T g f ∈ π') → π' = ⊥ ∨ π' = π)
    (W : Submodule K V) (hW : W ≤ sSup P) :
    EquivariantMapsInto T Q₁ Q₂ c L W ⊆ Submodule.span K (⋃ π ∈ P, EquivariantMapsInto T Q₁ Q₂ c L π) := by
  intro φ hφ
  choose t ht hmt using fun j : Fin d =>
    Submodule.mem_sSup_iff_exists_finset.1 (hW (hφ.1 (fun i => if j = i then 1 else 0)))
  let s := Finset.univ.biUnion t
  have hs : ↑s ⊆ P := fun x hx => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hx
    exact ht j hj
  refine span_fin T Q₁ Q₂ c L P hinv hirr s hs ⟨fun v => ?_, hφ.2⟩
  rw [LinearMap.pi_apply_eq_sum_univ φ v]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
  have : (⨆ i ∈ t j, i) ≤ s.sup id := by
    rw [Finset.sup_eq_iSup]
    exact iSup₂_le fun i hi => le_iSup₂_of_le (f := fun i _ => id i) i
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hi⟩) le_rfl
  exact this (hmt j)

end ArtinGaloisProofs.EquivariantMapDecomposition
