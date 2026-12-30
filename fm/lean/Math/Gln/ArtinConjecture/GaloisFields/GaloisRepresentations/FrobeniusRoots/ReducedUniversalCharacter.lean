import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CompletedRepresentations
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.AlgebraicIsConstant
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Representation
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.CompleteLocalRepresentation

theorem order_of_mem_pow {σ K : Type} [CommRing K] (n : ℕ) (f : MvPowerSeries σ K)
    (hf : f ∈ (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := K))) ^ n) :
    (n : ℕ∞) ≤ f.order := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro x hx y hy
      have h1 := ih x hx
      have h2 : (1 : ℕ∞) ≤ y.order := MvPowerSeries.le_order fun d hd => by
        have : d = 0 := by
          rw [← Finsupp.degree_eq_zero_iff]
          exact_mod_cast Order.lt_one_iff.mp hd
        subst this
        simpa [RingHom.mem_ker] using hy
      calc ((n + 1 : ℕ) : ℕ∞) = n + 1 := by push_cast; rfl
        _ ≤ x.order + y.order := add_le_add h1 h2
        _ ≤ (x * y).order := MvPowerSeries.le_order_mul
    · intro x y hx hy
      exact le_trans (le_min hx hy) MvPowerSeries.min_order_le_add

variable {p : ℕ} [Fact p.Prime]

theorem theta_bar {O : Type} [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] (D : ArtinSoluble.R.Setting p)
    (θ : D.W →* (MvPowerSeries (Fin D.d) O)ˣ) (hθ : ArtinGalois.ReciprocityTheoremAssembly.IsUniv θ) (x : D.W) :
    haveI := ArtinGaloisProofs.PadicCharacterResidue.res_charP p O
    MvPowerSeries.map (residue O) (θ x : MvPowerSeries (Fin D.d) O) =
      MvPowerSeries.map (ZMod.castHom (dvd_refl p) (ResidueField O)) (D.θ₀ x : MvPowerSeries (Fin D.d) (ZMod p)) := by
  have := ArtinGaloisProofs.PadicCharacterResidue.res_charP p O
  let A := MvPowerSeries (Fin D.d) (ResidueField O)
  haveI : CharP A p := charP_of_injective_ringHom (MvPowerSeries.C (σ := Fin D.d) (R := ResidueField O)).injective p
  let I : Ideal A := RingHom.ker MvPowerSeries.constantCoeff
  let f₁ : MvPowerSeries (Fin D.d) O →+* A := MvPowerSeries.map (residue O)
  let f₂ : MvPowerSeries (Fin D.d) (ZMod p) →+* A := MvPowerSeries.map (ZMod.castHom (dvd_refl p) (ResidueField O))
  let φ₁ : D.W →* Aˣ := (Units.map f₁.toMonoidHom).comp θ
  let φ₂ : D.W →* Aˣ := (Units.map f₂.toMonoidHom).comp D.θ₀
  suffices h : ∀ x, (φ₁ x : A) = φ₂ x from h x
  have hb : ∀ i, φ₁ (.ofAdd (Pi.single i 1)) = φ₂ (.ofAdd (Pi.single i 1)) := by
    intro i; ext1
    simp only [φ₁, φ₂, MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [hθ.1 i, D.θ₀_single i]
    simp only [f₁, f₂, map_add, map_one]
    rw [MvPowerSeries.map_X, MvPowerSeries.map_X]
  have hnat : ∀ v : Fin D.d → ℕ, φ₁ (.ofAdd fun i => (v i : ℤ_[p])) = φ₂ (.ofAdd fun i => (v i : ℤ_[p])) := by
    intro v
    have e : (fun i => (v i : ℤ_[p])) = ∑ i, v i • Pi.single i (1 : ℤ_[p]) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, ofAdd_sum]
    simp only [ofAdd_nsmul, map_prod, map_pow, hb]
  have hJ : ∀ z ∈ Ring.jacobson (MvPowerSeries (Fin D.d) O), f₁ z ∈ I := by
    intro z hz
    have hm : z ∈ maximalIdeal (MvPowerSeries (Fin D.d) O) := by
      rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.jacobson_bot]; exact hz
    rw [RingHom.mem_ker]
    simp only [f₁]
    rw [MvPowerSeries.constantCoeff_map, IsLocalRing.residue_eq_zero_iff]
    intro hu; exact hm (MvPowerSeries.isUnit_iff_constantCoeff.mpr hu)
  have small₁ : ∀ (y : D.W) (n : ℕ), (φ₁ (y ^ p ^ n) : A) - 1 ∈ I ^ n := by
    intro y n
    obtain ⟨z, hz, hzJ⟩ := hθ.2 y n
    have : (φ₁ (y ^ p ^ n) : A) - 1 = f₁ z := by
      rw [← hz]; simp [φ₁, f₁]
    rw [this]
    have h1 : f₁ z ∈ (Ring.jacobson (MvPowerSeries (Fin D.d) O)).map f₁ ^ n := by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hzJ
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hJ) n h1
  have small₂ : ∀ (y : D.W) (n : ℕ), (φ₂ (y ^ p ^ n) : A) - 1 ∈ I ^ n := by
    intro y n
    have h0 : (φ₂ y : A) - 1 ∈ I := by
      rw [RingHom.mem_ker]
      simp only [φ₂, f₂, MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_sub, map_one]
      rw [MvPowerSeries.constantCoeff_map, D.constantCoeff_θ₀, map_one, sub_self]
    have : (φ₂ (y ^ p ^ n) : A) - 1 = ((φ₂ y : A) - 1) ^ p ^ n := by
      rw [sub_pow_char_pow, one_pow, map_pow, Units.val_pow_eq_pow_val]
    rw [this]
    exact Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (Ideal.pow_mem_pow h0 _)
  intro x
  have key : ∀ n : ℕ, (φ₁ x : A) - φ₂ x ∈ I ^ n := by
    intro n
    obtain ⟨c, hc⟩ : ∃ c : Fin D.d → ℤ_[p], ∀ i, x.toAdd i - ((x.toAdd i).appr n : ℤ_[p]) = (p : ℤ_[p]) ^ n * c i := by
      refine ⟨fun i => Classical.choose (Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n (x.toAdd i))), fun i => ?_⟩
      rw [← Classical.choose_spec (Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n (x.toAdd i))), mul_comm]
    set a : D.W := .ofAdd fun i => (((x.toAdd i).appr n : ℕ) : ℤ_[p])
    have hx : x = a * (Multiplicative.ofAdd c : D.W) ^ p ^ n := by
      rw [← ofAdd_nsmul, ← ofAdd_add]
      show x = Multiplicative.ofAdd _
      rw [← ofAdd_toAdd x]
      congr 1
      funext i
      rw [toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
      linear_combination hc i
    have ha : φ₁ a = φ₂ a := hnat _
    rw [hx, map_mul, map_mul, Units.val_mul, Units.val_mul, ha]
    have : (φ₂ a : A) * φ₁ ((Multiplicative.ofAdd c : D.W) ^ p ^ n) - φ₂ a * φ₂ ((Multiplicative.ofAdd c : D.W) ^ p ^ n)
        = φ₂ a * (((φ₁ ((Multiplicative.ofAdd c : D.W) ^ p ^ n) : A) - 1) - ((φ₂ ((Multiplicative.ofAdd c : D.W) ^ p ^ n) : A) - 1)) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (sub_mem (small₁ _ n) (small₂ _ n))
  have htop : ((φ₁ x : A) - φ₂ x).order = ⊤ := by
    exact ENat.eq_top_iff_forall_ge.mpr fun n => order_of_mem_pow n _ (key n)
  exact sub_eq_zero.mp (MvPowerSeries.order_eq_top_iff.mp htop)

end ArtinGaloisProofs.CompleteLocalRepresentation
