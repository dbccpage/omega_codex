import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.EquivariantExtension

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {G : Type*} [Group G] {N : Subgroup G} {ψ : G →* ℂ_[p]ˣ} {fe : G → ℂ_[p]}

theorem naiveExtensionDefect_right [N.Normal] (hψ : ∀ n ∈ N, ψ n = 1)
    (hadd : ∀ a ∈ N, ∀ b ∈ N, fe (a * b) = fe a + fe b)
    (hconj : ∀ g, ∀ n ∈ N, fe (g * n * g⁻¹) = (ψ g : ℂ_[p]) * fe n) (g h n : G) (hn : n ∈ N) :
    naiveExtensionDefect N ψ fe g (h * n) = naiveExtensionDefect N ψ fe g h := by
  rw [naiveExtensionDefect_eq hψ hadd hconj, naiveExtensionDefect_eq hψ hadd hconj, ← mul_assoc, chosenCosetRep_mul N _ hn,
    chosenCosetRep_mul N _ hn, char_mul_eq_of_trivial_on_subgroup hψ _ hn]

theorem naiveExtensionDefect_left [hN : N.Normal] (hψ : ∀ n ∈ N, ψ n = 1)
    (hadd : ∀ a ∈ N, ∀ b ∈ N, fe (a * b) = fe a + fe b)
    (hconj : ∀ g, ∀ n ∈ N, fe (g * n * g⁻¹) = (ψ g : ℂ_[p]) * fe n) (g h n : G) (hn : n ∈ N) :
    naiveExtensionDefect N ψ fe (g * n) h = naiveExtensionDefect N ψ fe g h := by
  have hm : h⁻¹ * n * h ∈ N := by
    have := hN.conj_mem _ hn h⁻¹
    rwa [inv_inv] at this
  have e : g * n * h = g * h * (h⁻¹ * n * h) := by group
  rw [naiveExtensionDefect_eq hψ hadd hconj, naiveExtensionDefect_eq hψ hadd hconj, e, chosenCosetRep_mul N _ hn,
    chosenCosetRep_mul N _ hm, char_mul_eq_of_trivial_on_subgroup hψ _ hm]

theorem exists_crossedHom_extension_of_equivariant [Fintype (G ⧸ N)] [N.Normal] (hψ : ∀ n ∈ N, ψ n = 1)
    (hadd : ∀ a ∈ N, ∀ b ∈ N, fe (a * b) = fe a + fe b)
    (hconj : ∀ g, ∀ n ∈ N, fe (g * n * g⁻¹) = (ψ g : ℂ_[p]) * fe n) :
    ∃ φ : G → ℂ_[p], (∀ v w, φ (v * w) = φ v + (ψ v : ℂ_[p]) * φ w) ∧
      ∀ n ∈ N, φ n = fe n := by
  set c : ℂ_[p] := (Fintype.card (G ⧸ N) : ℂ_[p]) with hc_def
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv' : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  set S : G → ℂ_[p] := fun g => ∑ q : G ⧸ N, naiveExtensionDefect N ψ fe g q.out with hS_def
  have hS : ∀ g h, c * naiveExtensionDefect N ψ fe g h = (ψ g : ℂ_[p]) * S h - S (g * h) + S g := by
    intro g h
    have hr := sum_mul_out N (naiveExtensionDefect N ψ fe g)
      (fun x n hn => naiveExtensionDefect_right hψ hadd hconj g x n hn) h
    have e := Finset.sum_congr rfl (fun (q : G ⧸ N) (_ : q ∈ Finset.univ) =>
      naiveExtensionDefect_cocycle N ψ fe g h q.out)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    rw [hr] at e
    simp only [hS_def, hc_def]
    linear_combination -e
  have hcr : ∀ v w, naiveEquivariantExtension N ψ fe (v * w) + S (v * w) * c⁻¹ =
      naiveEquivariantExtension N ψ fe v + S v * c⁻¹ + (ψ v : ℂ_[p]) * (naiveEquivariantExtension N ψ fe w + S w * c⁻¹) := by
    intro v w
    have key := hS v w
    simp only [naiveExtensionDefect] at key
    linear_combination c⁻¹ * key -
      (naiveEquivariantExtension N ψ fe (v * w) - naiveEquivariantExtension N ψ fe v - (ψ v : ℂ_[p]) * naiveEquivariantExtension N ψ fe w) * hinv'
  refine ⟨fun g => naiveEquivariantExtension N ψ fe g + S g * c⁻¹, hcr, fun n hn => ?_⟩
  have h1 : chosenCosetRep N n = chosenCosetRep N 1 := by
    have := chosenCosetRep_mul N (1 : G) hn
    rwa [one_mul] at this
  have hr1 : (chosenCosetRep N 1)⁻¹ ∈ N := by simpa using chosenCosetRep_mem N (1 : G)
  have hφ0n : naiveEquivariantExtension N ψ fe n = fe (chosenCosetRep N 1)⁻¹ + fe n := by
    simp only [naiveEquivariantExtension]
    rw [h1, hψ n hn, Units.val_one, one_mul, hadd _ hr1 _ hn]
  have hφ01 : naiveEquivariantExtension N ψ fe 1 = fe (chosenCosetRep N 1)⁻¹ := by
    simp only [naiveEquivariantExtension]
    rw [map_one, Units.val_one, one_mul, mul_one]
  have hSn : S n = S 1 := by
    simp only [hS_def]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have := naiveExtensionDefect_left hψ hadd hconj 1 q.out n hn
    rwa [one_mul] at this
  have h11 := hcr 1 1
  rw [mul_one, map_one, Units.val_one, one_mul] at h11
  show naiveEquivariantExtension N ψ fe n + S n * c⁻¹ = fe n
  rw [hφ0n, hSn]
  rw [hφ01] at h11
  linear_combination -h11

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
