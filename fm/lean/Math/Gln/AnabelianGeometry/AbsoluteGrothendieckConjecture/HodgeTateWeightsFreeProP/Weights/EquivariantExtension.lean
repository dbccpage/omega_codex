import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.FiniteIndexCoboundary

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {G : Type*} [Group G] (N : Subgroup G)

def chosenCosetRep (g : G) : G := ((g : G ⧸ N)).out

theorem chosenCosetRep_mem (g : G) : (chosenCosetRep N g)⁻¹ * g ∈ N :=
  QuotientGroup.eq.mp (QuotientGroup.out_eq' _)

theorem chosenCosetRep_mul (g : G) {n : G} (hn : n ∈ N) : chosenCosetRep N (g * n) = chosenCosetRep N g := by
  unfold chosenCosetRep
  congr 1
  exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using N.inv_mem hn)

variable (ψ : G →* ℂ_[p]ˣ) (fe : G → ℂ_[p])

def naiveEquivariantExtension (g : G) : ℂ_[p] := (ψ g : ℂ_[p]) * fe ((chosenCosetRep N g)⁻¹ * g)

def naiveExtensionDefect (g h : G) : ℂ_[p] :=
  naiveEquivariantExtension N ψ fe (g * h) - naiveEquivariantExtension N ψ fe g - (ψ g : ℂ_[p]) * naiveEquivariantExtension N ψ fe h

theorem naiveExtensionDefect_cocycle (g h k : G) :
    (ψ g : ℂ_[p]) * naiveExtensionDefect N ψ fe h k - naiveExtensionDefect N ψ fe (g * h) k + naiveExtensionDefect N ψ fe g (h * k)
      - naiveExtensionDefect N ψ fe g h = 0 := by
  simp only [naiveExtensionDefect]
  rw [mul_assoc g h k, map_mul, Units.val_mul]
  ring

variable {N ψ fe}

theorem char_mul_eq_of_trivial_on_subgroup (hψ : ∀ n ∈ N, ψ n = 1) (g : G) {n : G} (hn : n ∈ N) :
    (ψ (g * n) : ℂ_[p]) = ψ g := by
  rw [map_mul, hψ n hn, mul_one]

theorem naiveExtensionDefect_eq [hN : N.Normal] (hψ : ∀ n ∈ N, ψ n = 1)
    (hadd : ∀ a ∈ N, ∀ b ∈ N, fe (a * b) = fe a + fe b)
    (hconj : ∀ g, ∀ n ∈ N, fe (g * n * g⁻¹) = (ψ g : ℂ_[p]) * fe n) (g h : G) :
    naiveExtensionDefect N ψ fe g h = (ψ (g * h) : ℂ_[p]) *
      fe ((chosenCosetRep N (g * h))⁻¹ * (chosenCosetRep N g * chosenCosetRep N h)) := by
  simp only [naiveExtensionDefect, naiveEquivariantExtension]
  have ha := chosenCosetRep_mem N g
  have hb := chosenCosetRep_mem N h
  have hc := chosenCosetRep_mem N (g * h)
  set a := chosenCosetRep N g
  set b := chosenCosetRep N h
  set c := chosenCosetRep N (g * h)
  have hconjb : b⁻¹ * (a⁻¹ * g) * b ∈ N := by
    have := hN.conj_mem _ ha b⁻¹
    rwa [inv_inv] at this
  have hbi : (b⁻¹ * h)⁻¹ ∈ N := N.inv_mem hb
  have hai : b⁻¹ * (a⁻¹ * g)⁻¹ * b ∈ N := by
    have := hN.conj_mem _ (N.inv_mem ha) b⁻¹
    rwa [inv_inv] at this
  have hab : c⁻¹ * (a * b) ∈ N := by
    have e : c⁻¹ * (a * b) = (c⁻¹ * (g * h)) * ((b⁻¹ * h)⁻¹ * (b⁻¹ * (a⁻¹ * g)⁻¹ * b)) := by
      group
    rw [e]
    exact N.mul_mem hc (N.mul_mem hbi hai)
  have key : c⁻¹ * (g * h) = (c⁻¹ * (a * b)) * ((b⁻¹ * (a⁻¹ * g) * b) * (b⁻¹ * h)) := by group
  have e1 : fe (c⁻¹ * (g * h)) =
      fe (c⁻¹ * (a * b)) + (fe (b⁻¹ * (a⁻¹ * g) * b) + fe (b⁻¹ * h)) := by
    rw [key, hadd _ hab _ (N.mul_mem hconjb hb), hadd _ hconjb _ hb]
  have e2 : fe (b⁻¹ * (a⁻¹ * g) * b) = (ψ b⁻¹ : ℂ_[p]) * fe (a⁻¹ * g) := by
    have := hconj b⁻¹ _ ha
    rwa [inv_inv] at this
  have pb : (ψ h : ℂ_[p]) = ψ b := by
    have e : h = b * (b⁻¹ * h) := by group
    conv_lhs => rw [e]
    exact char_mul_eq_of_trivial_on_subgroup hψ b hb
  have pinv : (ψ b⁻¹ : ℂ_[p]) * ψ b = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have pgh : (ψ (g * h) : ℂ_[p]) = ψ g * ψ h := by rw [map_mul, Units.val_mul]
  rw [e1, e2, pgh, pb]
  linear_combination ((ψ g : ℂ_[p]) * fe (a⁻¹ * g)) * pinv

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
