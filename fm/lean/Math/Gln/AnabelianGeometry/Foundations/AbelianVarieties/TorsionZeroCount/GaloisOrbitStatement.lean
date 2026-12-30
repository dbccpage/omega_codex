import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.GenericPointExistence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.ProductFibreCount

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ZeroLocusGaloisAction

def TorsionSingleGaloisOrbit : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, T.IsThetaVariety p k C.g → ∀ Φ d η i P τ z E₁, GenericPointData.GenericPointJacobianSetup K k Ω C T Φ d η i P τ z E₁ →
    ∀ j : ℕ, ¬ p ∣ j → ∀ x : T.M, j ^ 2 • x - z ∈ T.Λ → ∀ h ∈ T.TorsionPreimageSubgroup (j ^ 2),
      ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) ∧ σ • x - x - h ∈ T.Λ

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem zero_smul_of (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) {n : ℕ} (hn : 2 ≤ n) {A : T.M} (hA : T.IsFixedOverSubfield (k0 K k Ω) A) {g : T.M → Ω}
    (hg : g ∈ T.Sec (k0 K k Ω) n A) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) (X : T.M)
    (h0 : g X = 0) : g (σ • X) = 0 := by
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT (k0 K k Ω) hL
  obtain ⟨B, hBf, hBs, hBnz⟩ := c4 n A {X, σ • X} hn hA
  have hR := (hg B hBf hBs).1 X (hBnz X (by simp))
  have e := hR.2.2 σ hσ
  simp only [h0, zero_div, map_zero] at e
  rcases div_eq_zero_iff.1 e with e | e
  · exact e
  · exact absurd e (hBnz _ (by simp))

end ZeroLocusGaloisAction

theorem galois_orbit_statement_of_parts (hZo : ZeroLocusGaloisAction.TorsionSingleGaloisOrbit) (hJG : ZarhinThetaJacobians.JacobianPointsPassToProducts) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hDl : CurveBaseChangeStatement)
    (hDv : Dv) : GenericPointData.NonvanishingAtRoots := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT Φ d η i P τ z E₁ hSt j hj x hx n hn hnj A hA g hg hg0
  obtain ⟨hJd, hP, hiz, -⟩ := id hSt
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hpj : ¬ p ∣ j ^ 2 := fun e => hj (hp.dvd_of_dvd_pow e)
  obtain ⟨hGc1, -⟩ := hJG.1 p K k Ω hp hU C.g T hT C Φ d η i hC hJd P hP z hiz
  obtain ⟨-, -, s, hs, hsz⟩ := hGc1 0
  simp only [Matrix.cons_val_zero] at hsz
  have hzi : ∀ (X : T.M) (y : T.M), y ∈ T.Λ → (g (X + y) = 0 ↔ g X = 0) := fun X y hy =>
    ProductZeroCount.zero_iff hS0c hp hU T hT (k0 K k Ω) hL n hn A hA g hg X y hy
  intro hgx
  obtain ⟨X, hX, -, hgX⟩ := hDl p K k Ω hp hU C.g T hT (k0 K k Ω) n A g hL hn hA hg hg0 j hj hnj
  apply hgX
  set x₀ := T.red s x with hx₀
  have hx₀m : x₀ ∈ T.TorsionPreimageSubgroup (j ^ 2) := by
    show j ^ 2 • T.red s x ∈ T.Λ
    rw [← map_nsmul]
    have e : j ^ 2 • x = (j ^ 2 • x - z) + z := by abel
    rw [e, map_add]
    exact T.Λ.add_mem ((hT.o8 s hs).1 _ hx) hsz
  set hh := X - x₀ with hhd
  have hhm : hh ∈ T.TorsionPreimageSubgroup (j ^ 2) := (T.TorsionPreimageSubgroup (j ^ 2)).sub_mem hX hx₀m
  obtain ⟨σ, hσ, hσx⟩ := hZo p K k Ω hp hU C hC T hT Φ d η i P τ z E₁ hSt j hj x hx hh hhm
  have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc =>
    hσ c (IntermediateField.subset_adjoin K _ (Or.inl hc))
  have h1 : g (σ • x) = 0 :=
    ZeroLocusGaloisAction.zero_smul_of hS0a hp hU T hT hn hA hg σ hσk x hgx
  have h2 : g (x + hh) = 0 := by
    have e : σ • x = (x + hh) + (σ • x - x - hh) := by abel
    rw [e] at h1
    exact (hzi _ _ hσx).1 h1
  have h3 : g (T.red s (x + hh)) = 0 :=
    (hS0b p K k Ω hp hU C.g T hT (k0 K k Ω) hL n A g hn hA hg).2.2.1 s _ hs h2
  have hfl : T.fl hh ≤ k0 K k Ω := (hDv p K k Ω hp hU C.g T hT (j ^ 2) hpj).2.2 hh hhm
  obtain ⟨y, hy, hFy⟩ := hT.o6b (k0 K k Ω) hL hh hfl
  have hry : T.red s (hh + y) = hh + y := ((hT.o6a (k0 K k Ω) hL _ hFy).2 s hs)
  have hry' : T.red s y ∈ T.Λ := (hT.o8 s hs).1 y hy
  have e : T.red s (x + hh) = X + (y - T.red s y) := by
    rw [map_add] at hry
    have : T.red s hh = hh + y - T.red s y := by rw [← hry]; abel
    rw [map_add, this, hhd]; abel
  rw [e] at h3
  exact (hzi _ _ (T.Λ.sub_mem hy hry')).1 h3

end PadicSections.G.Mv
