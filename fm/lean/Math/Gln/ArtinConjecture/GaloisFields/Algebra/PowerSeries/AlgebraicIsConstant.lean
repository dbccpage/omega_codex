import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.PadicCharacterResidue

theorem p_nonunit (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] :
    ¬ IsUnit (p : O) := by
  intro h
  have h1 : (⊤ : Submodule ℤ_[p] O) ≤ (Ideal.span {(p : ℤ_[p])}) • (⊤ : Submodule ℤ_[p] O) := by
    intro y _
    obtain ⟨u, hu⟩ := h
    have : y = (p : ℤ_[p]) • (↑u⁻¹ * y) := by
      rw [Algebra.smul_def, map_natCast, ← hu, Units.mul_inv_cancel_left]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  have h2 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top h1
    (by rw [← PadicInt.maximalIdeal_eq_span_p]; exact IsLocalRing.maximalIdeal_le_jacobson _)
  have h3 : (1 : O) ∈ (⊥ : Submodule ℤ_[p] O) := h2 ▸ Submodule.mem_top
  exact one_ne_zero ((Submodule.mem_bot _).mp h3)

theorem res_charP (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] :
    CharP (ResidueField O) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
  rw [← map_natCast (residue O), IsLocalRing.residue_eq_zero_iff]
  exact p_nonunit p O

theorem eq_one_of_pow {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [NoZeroDivisors k] [CharP k p] {a : k}
    (h : a ^ p = 1) : a = 1 := by
  have : (a - 1) ^ p = 0 := by rw [sub_pow_char, h, one_pow, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero this)

theorem eq_C_of_integral {O σ : Type} [CommRing O] [IsDomain O] {f : MvPowerSeries σ O}
    (hf : IsIntegral O f) : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  set g := f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) with hg
  have h0 : MvPowerSeries.constantCoeff g = 0 := by simp [hg]
  have hi : IsIntegral O g := hf.sub isIntegral_algebraMap
  obtain ⟨q, hq, hqg⟩ := hi
  obtain ⟨r, hr, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq.ne_zero 0
  rw [map_zero, sub_zero] at hr hnd
  rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_eq_zero] at hqg
  rcases hqg with h | h
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  · exfalso
    apply hnd
    rw [Polynomial.X_dvd_iff]
    have := congrArg (MvPowerSeries.constantCoeff (σ := σ) (R := O)) h
    rw [map_zero, Polynomial.hom_eval₂, h0, Polynomial.eval₂_at_zero] at this
    simpa [MvPowerSeries.algebraMap_apply] using this

variable {p : ℕ} [Fact p.Prime]

theorem hom_padic {k : Type} [CommRing k] [CharP k p] (h : ℤ_[p] →+ k) (z : ℤ_[p]) :
    h z = z.zmodRepr * h 1 := by
  have := PadicInt.sub_zmodRepr_mem z
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨w, hw⟩ := this
  have hz : z = z.zmodRepr • (1 : ℤ_[p]) + p • w := by
    rw [nsmul_one, nsmul_eq_mul, ← hw]; ring
  conv_lhs => rw [hz]
  rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul,
    add_zero]

variable {d : ℕ} {k : Type} [Field k] [CharP k p]

theorem not_one (T : Multiplicative (Fin d → ℤ_[p]) →* MvPowerSeries (Fin d) k)
    (hT : ∀ i, T (.ofAdd (Pi.single i 1)) = 1 + MvPowerSeries.X i)
    (hc : ∀ x, MvPowerSeries.constantCoeff (T x) = 1) (x : Fin d → ℤ_[p]) (hx : T (.ofAdd x) = 1) :
    x = 0 := by
  have key : ∀ (y : Fin d → ℤ_[p]), T (.ofAdd y) = 1 → ∀ i, (p : ℤ_[p]) ∣ y i := by
    intro y hy i
    let ψ : (Fin d → ℤ_[p]) →+ k :=
      AddMonoidHom.mk' (fun z => MvPowerSeries.constantCoeff (CompatibilityTheory.MvPowerSeries.pderiv k i (T (.ofAdd z))))
        (fun a b => by simp [ofAdd_add, hc, add_comm])
    have h1 : ∀ j, ψ (Pi.single j 1) = if j = i then 1 else 0 := by
      intro j
      simp only [ψ, AddMonoidHom.mk'_apply, hT]
      split_ifs with hji <;> simp [hji]
    have h2 : ψ y = ∑ j, ((y j).zmodRepr : k) * ψ (Pi.single j 1) := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ =>
        hom_padic (ψ.comp (AddMonoidHom.single (fun _ : Fin d => ℤ_[p]) j)) (y j)
    have h3 : ((y i).zmodRepr : k) = 0 := by
      have : ψ y = 0 := by simp [ψ, hy]
      simpa [h2, h1] using this
    rw [CharP.cast_eq_zero_iff k p] at h3
    have h4 : (y i).zmodRepr = 0 := Nat.eq_zero_of_dvd_of_lt h3 (PadicInt.zmodRepr_lt_p _)
    have := PadicInt.sub_zmodRepr_mem (y i)
    rwa [h4, Nat.cast_zero, sub_zero, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at this
  have : CharP (MvPowerSeries (Fin d) k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C (σ := Fin d) (R := k)).injective p
  have main : ∀ n : ℕ, ∀ y : Fin d → ℤ_[p], T (.ofAdd y) = 1 → ∀ i, (p : ℤ_[p]) ^ n ∣ y i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      choose w hw using key y hy
      have hyw : y = p • w := by ext j; simp [hw j]
      have h5 : T (.ofAdd w) = 1 := by
        apply eq_one_of_pow (p := p)
        rw [← map_pow, ← ofAdd_nsmul, ← hyw, hy]
      intro i
      rw [hw i, pow_succ']
      exact mul_dvd_mul_left _ (ih w h5 i)
  funext i
  by_contra hne
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (PadicInt.prime_p (p := p)).not_isUnit hne
  exact hn (main _ x hx i)

end ArtinGaloisProofs.PadicCharacterResidue

namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGaloisProofs.PadicCharacterResidue

theorem r15_3alg_holds : GroupElementNotIntegral := by
  intro p _ O _ _ d θ hθ
  have := res_charP p O
  let T : Multiplicative (Fin d → ℤ_[p]) →* MvPowerSeries (Fin d) (ResidueField O) :=
    (MvPowerSeries.map (residue O)).toMonoidHom.comp ((Units.coeHom _).comp θ)
  have hc : ∀ x, MvPowerSeries.constantCoeff (T x) = 1 := by
    intro x
    apply eq_one_of_pow (p := p)
    obtain ⟨y, hy, hy'⟩ := hθ.2 x 1
    rw [pow_one] at hy hy'
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal] at hy'
    have hu : MvPowerSeries.constantCoeff y ∈ nonunits O := fun h =>
      hy' (MvPowerSeries.isUnit_iff_constantCoeff.mpr h)
    have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hu)
    rw [← hy, map_sub, map_one, map_sub, map_one, sub_eq_zero] at h0
    rw [← map_pow, ← map_pow]
    simpa [T] using h0
  have second : ∀ x, MvPowerSeries.map (residue O) (θ x : MvPowerSeries (Fin d) O) = 1 → x = 1 := by
    intro x hx
    exact Multiplicative.toAdd.injective (not_one T (fun i => by simp [T, hθ.1 i]) hc x.toAdd hx)
  refine ⟨fun x hx => second x ?_, second⟩
  have h := hc x
  have hx' := eq_C_of_integral hx
  simp only [T, MonoidHom.comp_apply, Units.coeHom_apply] at h
  rw [hx', RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, MvPowerSeries.map_C,
    MvPowerSeries.constantCoeff_C] at h
  rw [hx', MvPowerSeries.map_C, h, map_one]

end ArtinGalois.ReciprocityTheoremAssembly
