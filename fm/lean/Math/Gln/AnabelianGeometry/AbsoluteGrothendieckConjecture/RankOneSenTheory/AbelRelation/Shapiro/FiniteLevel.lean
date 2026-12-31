import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.CyclotomicCharacterSurjective

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries
  Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime]

theorem tors_eq_pt {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) : ∃ k : Fin h → ZMod (p ^ n), z = levelTorsionPoint ζ k := by
  have : ∀ i, ∃ m : ℕ, ζ ^ m = 1 + z i := fun i => by
    obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one (hz i)
    exact ⟨m, hm⟩
  choose m hm using this
  refine ⟨fun i => (m i : ZMod (p ^ n)), funext fun i => ?_⟩
  unfold levelTorsionPoint rootOfUnityChar
  rw [ZMod.val_natCast, rootOfUnity_pow_mod_prime_pow hζ, hm]
  ring

theorem finiteIndex_of_isOpen_inertia (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p))) :
    G.FiniteIndex :=
  have : Finite (padicInertiaSubgroup p ⧸ G) := Subgroup.quotient_finite_of_isOpen G hG
  Subgroup.finiteIndex_of_finite_quotient

theorem levelTorsionValues_poly {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (β : (Fin h → ZMod (p ^ n)) → ℤ_[p]) :
    levelTorsionValues n ζ (∑ a, C (β a) * ∏ i, onePlusXPadicPow p i (((a i).val : ℕ) : ℤ_[p])) =
      fun k => ∑ a, (rankOneBaseCp p).ι (β a) * rootOfUnityChar ζ (a ⬝ᵥ k) := by
  funext k
  unfold levelTorsionValues
  rw [← torsionPointEvalRingHom_apply (isTorsionPointOfLevel_levelTorsionPoint hζ k), map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, torsionPointEvalRingHom_C, map_prod]
  congr 1
  simp only [torsionEvalRingHom_binomialPower, map_natCast, ZMod.natCast_zmod_val]
  rw [dotProduct, rootOfUnityChar_sum hζ]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold levelTorsionPoint
  rw [add_sub_cancel, rootOfUnityChar_pow_val hζ, mul_comm]

theorem shapiro_lemma_finite_level {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (H0 : Subgroup (padicInertiaSubgroup p)) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h)
    (hcoc : ∀ σ ∈ H0, ∀ τ ∈ H0, ν (σ * τ) = ν σ + latticeActionSubst p act σ (ν τ))
    (n : ℕ) (Gn : Subgroup (padicInertiaSubgroup p)) (hGo : IsOpen (Gn : Set (padicInertiaSubgroup p))) (hGn : Gn ≤ H0)
    (hvan : ∀ σ ∈ Gn, ∀ z, isTorsionPointOfLevel p n z → padicSeriesTaylorCoeff p z (ν σ) 0 = 0) :
    ∃ b : padicIntMvPowerSeries p h, ∀ σ ∈ H0, ∀ z, isTorsionPointOfLevel p n z →
      padicSeriesTaylorCoeff p z (ν σ) 0 = padicSeriesTaylorCoeff p z (latticeActionSubst p act σ b) 0 - padicSeriesTaylorCoeff p z b 0 := by
  classical
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) n
  set M := actionMatrixModPow n act with hMdef
  set D : padicInertiaSubgroup p → (Fin h → ZMod (p ^ n)) → ℂ_[p] :=
    fun σ => discreteFourierCoeff ζ (levelTorsionValues n ζ (ν σ)) with hD
  have hDsub : ∀ σ (f : padicIntMvPowerSeries p h) a, discreteFourierCoeff ζ (levelTorsionValues n ζ (latticeActionSubst p act σ f)) a =
      discreteFourierCoeff ζ (levelTorsionValues n ζ f) (a ᵥ* M σ⁻¹) := fun σ f a => by
    rw [levelTorsionValues_sub hζ act σ f]
    exact discreteFourierCoeff_comp hζ (actionMatrixModPow_mul_inv n hA σ) (actionMatrixModPow_inv_mul n hA σ) _ a
  have hcD : ∀ σ ∈ H0, ∀ τ ∈ H0, ∀ a, D (σ * τ) a = D σ a + D τ (a ᵥ* M σ⁻¹) := by
    intro σ hσ τ hτ a
    simp only [hD]
    rw [hcoc σ hσ τ hτ, levelTorsionValues_add hζ, discreteFourierCoeff_add, hDsub]
  have hDvan : ∀ σ ∈ Gn, D σ = 0 := fun σ hσ => by
    have hV : levelTorsionValues n ζ (ν σ) = 0 := funext fun k => hvan σ hσ _ (isTorsionPointOfLevel_levelTorsionPoint hζ k)
    funext a
    simp only [hD, hV, discreteFourierCoeff_zero, Pi.zero_apply]
  have hM1 : M 1 = 1 := actionMatrixModPow_one n hA
  have hvm : ∀ σ τ (a : Fin h → ZMod (p ^ n)), a ᵥ* M (σ * τ) = (a ᵥ* M τ) ᵥ* M σ :=
    fun σ τ a => by rw [hMdef, actionMatrixModPow_mul n hA, Matrix.vecMul_vecMul]
  have hvinv : ∀ σ (a a' : Fin h → ZMod (p ^ n)), a ᵥ* M σ = a' → a' ᵥ* M σ⁻¹ = a :=
    fun σ a a' e => by
      rw [← e, ← hvm, inv_mul_cancel, hM1, Matrix.vecMul_one]
  have hD1 : ∀ a, D 1 a = 0 := fun a => by
    have := hcD 1 H0.one_mem 1 H0.one_mem a
    rw [mul_one, inv_one, hM1, Matrix.vecMul_one] at this
    linear_combination -this
  have hstab : ∀ s ∈ H0, ∀ o : Fin h → ZMod (p ^ n), o ᵥ* M s = o → D s o = 0 := by
    intro s hs o ho
    have hpow : ∀ m : ℕ, o ᵥ* M (s ^ m)⁻¹ = o := fun m => hvinv _ _ _ (by
      induction m with
      | zero => rw [pow_zero, hM1, Matrix.vecMul_one]
      | succ m ih => rw [pow_succ, hvm, ho, ih])
    have hmul : ∀ m : ℕ, D (s ^ m) o = (m : ℂ_[p]) * D s o := fun m => by
      induction m with
      | zero => rw [pow_zero, hD1, Nat.cast_zero, zero_mul]
      | succ m ih =>
        rw [pow_succ, hcD _ (H0.pow_mem hs m) s hs o, hpow, ih, Nat.cast_succ]
        ring
    have := finiteIndex_of_isOpen_inertia Gn hGo
    have hin : s ^ Gn.normalCore.index ∈ Gn :=
      Gn.normalCore_le (Gn.normalCore.pow_index_mem s)
    have h0 := hmul Gn.normalCore.index
    rw [hDvan _ hin, Pi.zero_apply] at h0
    have hne : (Gn.normalCore.index : ℂ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero)
    exact (mul_eq_zero.1 h0.symm).resolve_left hne
  let S : Setoid (Fin h → ZMod (p ^ n)) :=
    { r := fun a a' => ∃ τ ∈ H0, a ᵥ* M τ = a'
      iseqv :=
        { refl := fun a => ⟨1, H0.one_mem, by rw [hM1, Matrix.vecMul_one]⟩
          symm := fun {a a'} ⟨τ, hτ, e⟩ => ⟨τ⁻¹, H0.inv_mem hτ, hvinv τ a a' e⟩
          trans := fun {a a' a''} ⟨τ, hτ, e⟩ ⟨τ', hτ', e'⟩ =>
            ⟨τ' * τ, H0.mul_mem hτ' hτ, by rw [hvm, e, e']⟩ } }
  have hrep : ∀ a, ∃ τ ∈ H0, (Quotient.out (Quotient.mk S a)) ᵥ* M τ = a := fun a =>
    Quotient.mk_out (s := S) a
  choose τ hτH hτ using hrep
  have hsame : ∀ a a', S a a' → Quotient.out (Quotient.mk S a) = Quotient.out (Quotient.mk S a') :=
    fun a a' e => by rw [Quotient.sound e]
  set β : (Fin h → ZMod (p ^ n)) → ℂ_[p] := fun a => -D (τ a) a with hβ
  have hkey : ∀ σ ∈ H0, ∀ a, D σ a = β (a ᵥ* M σ⁻¹) - β a := by
    intro σ hσ a
    set a' := a ᵥ* M σ⁻¹ with ha'
    have hrel : S a' a := ⟨σ, hσ, by rw [ha', ← hvm, mul_inv_cancel, hM1, Matrix.vecMul_one]⟩
    set o := Quotient.out (Quotient.mk S a) with ho
    have hoa' : o ᵥ* M (τ a') = a' := by rw [ho, ← hsame a' a hrel]; exact hτ a'
    have hoa : o ᵥ* M (τ a) = a := hτ a
    set u := σ * τ a' with hu
    have huH : u ∈ H0 := H0.mul_mem hσ (hτH a')
    have hou : o ᵥ* M u = a := by
      rw [hu, hvm, hoa', ha', ← hvm, mul_inv_cancel, hM1, Matrix.vecMul_one]
    have h1 : D u a = D σ a + D (τ a') a' := hcD σ hσ (τ a') (hτH a') a
    set s := u⁻¹ * τ a with hs
    have hsH : s ∈ H0 := H0.mul_mem (H0.inv_mem huH) (hτH a)
    have hos : o ᵥ* M s = o := by rw [hs, hvm, hoa, hvinv u o a hou]
    have h2 : D (τ a) a = D u a := by
      have e : τ a = u * s := by rw [hs, mul_inv_cancel_left]
      rw [e, hcD u huH s hsH a, hvinv u o a hou, hstab s hsH o hos, add_zero]
    simp only [hβ]
    rw [h2, h1]
    ring
  have hβint : ∀ a, ∃ x : ℤ_[p], (rankOneBaseCp p).ι x = β a := fun a => by
    obtain ⟨x, hx⟩ := levelTorsionValues_mem hζ (ν (τ a)) a
    exact ⟨-x, by rw [map_neg, hx]⟩
  choose bZ hbZ using hβint
  refine ⟨∑ a, C (bZ a) * ∏ i, onePlusXPadicPow p i (((a i).val : ℕ) : ℤ_[p]), fun σ hσ z hz => ?_⟩
  set b := ∑ a, C (bZ a) * ∏ i, onePlusXPadicPow p i (((a i).val : ℕ) : ℤ_[p]) with hb
  have hDb : ∀ a, discreteFourierCoeff ζ (levelTorsionValues n ζ b) a = β a := fun a => by
    rw [hb, levelTorsionValues_poly hζ bZ, discreteFourierCoeff_of hζ, hbZ]
  have hVeq : levelTorsionValues n ζ (ν σ) = levelTorsionValues n ζ (latticeActionSubst p act σ b - b) := by
    refine discreteFourierCoeff_ext hζ fun a => ?_
    rw [levelTorsionValues_sub' hζ, discreteFourierCoeff_sub, hDsub, hDb, hDb]
    exact hkey σ hσ a
  obtain ⟨k, rfl⟩ := tors_eq_pt hζ hz
  have := congrFun hVeq k
  rw [levelTorsionValues_sub' hζ, Pi.sub_apply] at this
  exact this

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
