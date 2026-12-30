import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.ExteriorPowerMatrix
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.BreakOnComponent
open DworkFamily.St ArtinGalois.Data

theorem localCyclotomicChar_mul {p : ℕ} [Fact p.Prime] (a b : Γ p) : localCyclotomicCharacter (a * b) = localCyclotomicCharacter a * localCyclotomicCharacter b := by
  unfold localCyclotomicCharacter
  rw [show (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv from rfl, map_mul, map_mul]

theorem localCyclotomicChar_one {p : ℕ} [Fact p.Prime] : localCyclotomicCharacter (1 : Γ p) = 1 := by
  unfold localCyclotomicCharacter
  rw [show (1 : Γ p).toRingEquiv = 1 from rfl, map_one, map_one]

def TwistedExteriorPowerMatrix {p n : ℕ} [Fact p.Prime] (κ i : ℕ) (U : LocalGaloisMatrixFunction p n) (g : Γ p) :=
  ((localCyclotomicCharacter g : PadicAlgClosure p) ^ (κ * i * (n - i) / 2)) • ArtinGalois.AutomorphyLiftingGlobalData.lam i (U g).val

theorem twistedExteriorPower_val_of_isUnit {p n : ℕ} [Fact p.Prime] (κ i : ℕ) (U : LocalGaloisMatrixFunction p n) (g : Γ p) (h : IsUnit (TwistedExteriorPowerMatrix κ i U g)) :
    (TwistedExteriorPower κ i U g).val = TwistedExteriorPowerMatrix κ i U g := by
  unfold TwistedExteriorPower
  simp only
  split_ifs with h2
  · rfl
  · exact absurd h h2

theorem MW_mul_of_map_mul {p n : ℕ} [Fact p.Prime] (κ i : ℕ) (U : LocalGaloisMatrixFunction p n) (a b : Γ p) (h : U (a * b) = U a * U b) :
    TwistedExteriorPowerMatrix κ i U (a * b) = TwistedExteriorPowerMatrix κ i U a * TwistedExteriorPowerMatrix κ i U b := by
  unfold TwistedExteriorPowerMatrix
  rw [h, Units.val_mul, lam_mul, localCyclotomicChar_mul, Units.val_mul, mul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem MW_one_of_map_one {p n : ℕ} [Fact p.Prime] (κ i : ℕ) (U : LocalGaloisMatrixFunction p n) (h : U 1 = 1) : TwistedExteriorPowerMatrix κ i U 1 = 1 := by
  unfold TwistedExteriorPowerMatrix
  rw [h, localCyclotomicChar_one, Units.val_one, Units.val_one, lam_one, one_pow, one_smul]

theorem one_of_hom {p n : ℕ} [Fact p.Prime] (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n)
    (hom : ∀ a ∈ H, ∀ b ∈ H, U (a * b) = U a * U b) : U 1 = 1 := by
  have := hom 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.mp this.symm)

theorem isUnit_MW {p n : ℕ} [Fact p.Prime] (κ i : ℕ) (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n)
    (hom : ∀ a ∈ H, ∀ b ∈ H, U (a * b) = U a * U b) (g : Γ p) (hg : g ∈ H) : IsUnit (TwistedExteriorPowerMatrix κ i U g) := by
  have e1 := MW_mul_of_map_mul κ i U g g⁻¹ (hom g hg g⁻¹ (H.inv_mem hg))
  have e2 := MW_mul_of_map_mul κ i U g⁻¹ g (hom g⁻¹ (H.inv_mem hg) g hg)
  rw [mul_inv_cancel, MW_one_of_map_one κ i U (one_of_hom H U hom)] at e1
  rw [inv_mul_cancel, MW_one_of_map_one κ i U (one_of_hom H U hom)] at e2
  exact ⟨⟨_, _, e1.symm, e2.symm⟩, rfl⟩

theorem twistedExteriorPower_map_mul {p n : ℕ} [Fact p.Prime] (κ i : ℕ) (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n)
    (hom : ∀ a ∈ H, ∀ b ∈ H, U (a * b) = U a * U b) :
    ∀ a ∈ H, ∀ b ∈ H, TwistedExteriorPower κ i U (a * b) = TwistedExteriorPower κ i U a * TwistedExteriorPower κ i U b := by
  intro a ha b hb
  ext1
  rw [Units.val_mul, twistedExteriorPower_val_of_isUnit κ i U _ (isUnit_MW κ i H U hom _ (H.mul_mem ha hb)), twistedExteriorPower_val_of_isUnit κ i U _ (isUnit_MW κ i H U hom _ ha),
    twistedExteriorPower_val_of_isUnit κ i U _ (isUnit_MW κ i H U hom _ hb), MW_mul_of_map_mul κ i U a b (hom a ha b hb)]

theorem contOn_of_open {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [Mul X]
    [ContinuousMul X] (f : G → X) (H H' : Subgroup G) (o : IsOpen (H' : Set G)) (le : H' ≤ H)
    (hom : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) (c : ContinuousOn f H') : ContinuousOn f H := by
  intro g0 hg0
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt f 1 := c.continuousAt (o.mem_nhds H'.one_mem)
  have h2 : ContinuousAt (fun g => f g0 * f (g0⁻¹ * g)) g0 := by
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.comp (g := f) (by rw [inv_mul_cancel]; exact h1)
    exact (continuous_const.mul continuous_id).continuousAt
  have h3 : {g : G | g0⁻¹ * g ∈ H'} ∈ nhds g0 := by
    apply IsOpen.mem_nhds
    · exact o.preimage (continuous_const.mul continuous_id)
    · simp [H'.one_mem]
  apply h2.congr
  filter_upwards [h3] with g hg
  have hg' : g0⁻¹ * g ∈ H := le hg
  rw [← hom g0 hg0 _ hg', mul_inv_cancel_left]

end ArtinGaloisProofs.BreakOnComponent
