import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.Statement
set_option autoImplicit false
open NumberField Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW.Places

theorem odd_prime_big (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ (2 * n + 1).Prime := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (2 * m + 3)
  obtain ⟨n, hn⟩ := hp2.odd_of_ne_two (by omega)
  exact ⟨n, by omega, hn ▸ hp2⟩

theorem goodTower : ArtinGaloisProofs.a12_s3a.GoodTower := by
  intro ha R r hrR h3 k _ _ k' L K _ _ hS T gc hb
  obtain ⟨η, hη, C, n₀, hgeo⟩ := ha.geo k k' L K hS T gc hb R
  obtain ⟨n₁, h3a⟩ := h3 k k' L K hS T gc hb η hη C
  obtain ⟨n, hn, hprime⟩ := odd_prime_big (n₀ + n₁ + r + 1)
  obtain ⟨O, M₁, hgeo2⟩ := hgeo n (by omega)
  obtain ⟨M₁', h3b⟩ := h3a n (by omega) O
  set M₀ : ℝ := max (max M₁ M₁') 1 with hM₀
  obtain ⟨g₀, hgeo3⟩ := hgeo2 M₀ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨g₀', h3c⟩ := h3b M₀ (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨Tw, hN, hgap, hfam⟩ := ha.ne k hb (2 * n + 1) (max g₀ g₀') hprime (by exact ⟨n, rfl⟩)
  obtain ⟨G, hsplit, -, hL74⟩ := hgeo3 Tw hN (le_trans (le_max_left _ _) hgap)
  have h1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  obtain ⟨A, A', hA⟩ := h3c Tw hN (le_trans (le_max_right _ _) hgap) hfam G hsplit hL74 (1 / 2) (by linarith)
  refine ⟨Tw, n, A, A', by rw [hN]; omega, fun π hπ => ?_⟩
  obtain ⟨g, hc, hg⟩ := hA π hπ
  refine ⟨g, ⟨hc.1.mono fun u hu => ⟨hu.1, by have := hu.2; linarith⟩, hc.2⟩, hg⟩

end ArtinGaloisProofs.a12_s3a
