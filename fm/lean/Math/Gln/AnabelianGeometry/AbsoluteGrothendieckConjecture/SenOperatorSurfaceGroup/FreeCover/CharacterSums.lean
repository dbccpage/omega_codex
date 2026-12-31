import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.Main

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.BB Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def mulCharacter {V : Subgroup F} {n : ℕ} (χ ψ : PPowerTorsionChars p V n) : PPowerTorsionChars p V n :=
  ⟨χ.1 * ψ.1, χ.2.1.comp₂ ψ.2.1 (· * ·), fun v => by
    rw [MonoidHom.mul_apply, mul_pow, χ.2.2 v, ψ.2.2 v, one_mul]⟩

theorem mulCharacter_bij {V : Subgroup F} {n : ℕ} (χ : PPowerTorsionChars p V n) :
    Function.Bijective (mulCharacter p χ) := by
  refine ⟨fun a b h => Subtype.ext ?_, fun b => ⟨mulCharacter p (torsionCharInv p χ) b, Subtype.ext ?_⟩⟩
  · have h' := congrArg Subtype.val h
    exact mul_left_cancel h'
  · show χ.1 * (χ.1⁻¹ * b.1) = b.1
    rw [mul_inv_cancel_left]

theorem chi_NN {n : ℕ} (hN : 0 < p ^ n) {V : Subgroup F} (hAb : HasAbelianisationCoordinates p V)
    (χ : PPowerTorsionChars p V n) (y : V) (hy : (y : F) ∈ NN p n V) : χ.1 y = 1 := by
  have : NeZero (p ^ n) := ⟨hN.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have hu := hω.isUnit_unit hN.ne'
  set u := (hω.isUnit hN.ne').unit
  have hmem : ∀ v, χ.1 v ∈ Subgroup.zpowers u := fun v => by
    rw [hu.zpowers_eq, mem_rootsOfUnity]
    exact χ.2.2 v
  let c : V →* Subgroup.zpowers u := χ.1.codRestrict _ hmem
  have hc : IsLocallyConstant c :=
    IsLocallyConstant.desc _ (Subtype.val : Subgroup.zpowers u → ℂ_[p]ˣ) χ.2.1
      Subtype.val_injective
  let e : Subgroup.zpowers u ≃* Multiplicative (ZMod (p ^ n)) :=
    AddEquiv.toMultiplicativeRight hu.zmodEquivZPowers.symm
  let t : V →* Multiplicative (ZMod (p ^ n)) := e.toMonoidHom.comp c
  have ht : IsLocallyConstant t := fun s => hc (e ⁻¹' s)
  have h1 := hAb.2 n t ht y hy
  have h2 : c y = 1 := by
    apply e.injective
    rw [map_one]
    exact h1
  exact congrArg Subtype.val h2

theorem exists_pPowerTorsionChar_ne_one [IsTopologicalGroup F] {n : ℕ} (hN : 0 < p ^ n) {V : Subgroup F} (y : V)
    (hy : (y : F) ∉ NN p n V) : ∃ χ : PPowerTorsionChars p V n, χ.1 y ≠ 1 := by
  have : NeZero (p ^ n) := ⟨hN.ne'⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨lam, hlam, hly⟩ : ∃ lam, IsHom p V lam ∧ ¬ ‖lam y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    by_contra hc
    push Not at hc
    exact hy ⟨y.2, fun lam hlam => hc lam hlam⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have hu := hω.isUnit_unit hN.ne'
  set u := (hω.isUnit hN.ne').unit
  let e : Subgroup.zpowers u ≃* Multiplicative (ZMod (p ^ n)) :=
    AddEquiv.toMultiplicativeRight hu.zmodEquivZPowers.symm
  let E : Multiplicative (ZMod (p ^ n)) →* ℂ_[p]ˣ := (Subgroup.zpowers u).subtype.comp e.symm.toMonoidHom
  have hl1 : lam 1 = 0 := by
    have h := hlam.2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let B : V →* Multiplicative (ZMod (p ^ n)) :=
    { toFun := fun v => Multiplicative.ofAdd (PadicInt.toZModPow n (lam v))
      map_one' := by
        show Multiplicative.ofAdd _ = 1
        rw [show ((1 : V) : F) = 1 from rfl, hl1, map_zero]
        rfl
      map_mul' := fun v w => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add]
        congr 1
        rw [show ((v * w : V) : F) = (v : F) * w from rfl, hlam.2 v v.2 w w.2, map_add] }
  have hlc : Continuous fun v : V => lam v :=
    continuousOn_iff_continuous_domRestrict.1 hlam.1
  have hB : IsLocallyConstant B := by
    rw [IsLocallyConstant.iff_exists_open]
    intro v
    refine ⟨(fun v : V => lam v) ⁻¹' Metric.closedBall (lam v) ((p : ℝ) ^ (-(n : ℤ))),
      (IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne').preimage hlc,
      Metric.mem_closedBall_self (zpow_pos hp0 _).le, fun w hw => ?_⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hw
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    exact toZModPow_eq_of_norm_sub_le p n _ _ hw
  refine ⟨⟨E.comp B, fun s => hB (E ⁻¹' s), fun v => ?_⟩, ?_⟩
  · show E (B v) ^ (p ^ n) = 1
    rw [← map_pow]
    have : B v ^ (p ^ n) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [this, map_one]
  · intro h
    have h1 : B y = 1 := by
      have h2 : e.symm (B y) = 1 := Subtype.ext h
      have h3 := congrArg e h2
      rw [MulEquiv.apply_symm_apply, map_one] at h3
      exact h3
    apply hly
    rw [← toZModPow_eq_zero_iff_norm_le₂]
    have h4 := congrArg Multiplicative.toAdd h1
    exact h4

open Classical in
theorem sum_pPowerTorsionChars_eq_ite [IsTopologicalGroup F] {V : Subgroup F} (hAb : HasAbelianisationCoordinates p V) (n : ℕ)
    [Fintype (PPowerTorsionChars p V n)] (y : V) :
    ∑ χ : PPowerTorsionChars p V n, ((χ.1 y : ℂ_[p]ˣ) : ℂ_[p]) =
      if (y : F) ∈ NN p n V then (Fintype.card (PPowerTorsionChars p V n) : ℂ_[p]) else 0 := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  split_ifs with hy
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ_[p])) (fun χ _ => by
      rw [chi_NN p hN hAb χ y hy, Units.val_one]), Finset.sum_const, Finset.card_univ,
      nsmul_one]
  · obtain ⟨χ0, h0⟩ := exists_pPowerTorsionChar_ne_one p hN y hy
    set s := ∑ χ : PPowerTorsionChars p V n, ((χ.1 y : ℂ_[p]ˣ) : ℂ_[p])
    have hs : s = ((χ0.1 y : ℂ_[p]ˣ) : ℂ_[p]) * s := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_bijective (mulCharacter p χ0) (mulCharacter_bij p χ0) _ _ fun χ => ?_).symm
      show ((χ0.1 y : ℂ_[p]ˣ) : ℂ_[p]) * ((χ.1 y : ℂ_[p]ˣ) : ℂ_[p]) = (((χ0.1 * χ.1) y : ℂ_[p]ˣ) : ℂ_[p])
      rw [MonoidHom.mul_apply, Units.val_mul]
    have hne : ((χ0.1 y : ℂ_[p]ˣ) : ℂ_[p]) ≠ 1 := fun h => h0 (Units.ext h)
    have h2 : (1 - ((χ0.1 y : ℂ_[p]ˣ) : ℂ_[p])) * s = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hne))

theorem indicator_coset_eq_character_average [IsTopologicalGroup F] {V : Subgroup F} (hV : IsOpen (V : Set F))
    (hAb : HasAbelianisationCoordinates p V) (n : ℕ) [Fintype (PPowerTorsionChars p V n)] (d0 : F) (hd0 : d0 ∈ V)
    (f : LocallyConstant F ℂ_[p]) (hf : IsInd p f {x | d0⁻¹ * x ∈ NN p n V}) :
    f = ((Fintype.card (PPowerTorsionChars p V n) : ℂ_[p]))⁻¹ • ∑ ψ : PPowerTorsionChars p V n,
      (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) • charExtendZero p hV ψ.1 ψ.2.1 := by
  have hne : Nonempty (PPowerTorsionChars p V n) :=
    ⟨⟨1, IsLocallyConstant.const 1, fun v => by rw [MonoidHom.one_apply, one_pow]⟩⟩
  have hc : ((Fintype.card (PPowerTorsionChars p V n) : ℂ_[p])) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext x
  rw [LocallyConstant.smul_apply, smul_eq_mul]
  have hsum : (∑ ψ : PPowerTorsionChars p V n, (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
      charExtendZero p hV ψ.1 ψ.2.1) x = ∑ ψ : PPowerTorsionChars p V n,
      (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * charExtendZero p hV ψ.1 ψ.2.1 x := by
    have h := congrFun (map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
      (fun ψ : PPowerTorsionChars p V n => (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
        charExtendZero p hV ψ.1 ψ.2.1) Finset.univ) x
    rw [Finset.sum_apply] at h
    exact h
  rw [hsum]
  by_cases hx : x ∈ V
  · set y : V := ⟨d0, hd0⟩⁻¹ * ⟨x, hx⟩ with hy
    have hyF : (y : F) = d0⁻¹ * x := rfl
    have hs : ∑ ψ : PPowerTorsionChars p V n, (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
        charExtendZero p hV ψ.1 ψ.2.1 x = ∑ ψ : PPowerTorsionChars p V n, ((ψ.1 y : ℂ_[p]ˣ) : ℂ_[p]) := by
      refine Finset.sum_congr rfl fun ψ _ => ?_
      have e : charExtendZero p hV ψ.1 ψ.2.1 x = ((ψ.1 ⟨x, hx⟩ : ℂ_[p]ˣ) : ℂ_[p]) :=
        charExtendZero_apply p hV ψ.1 ψ.2.1 ⟨x, hx⟩
      rw [e, ← Units.val_mul, hy, map_mul, map_inv]
    rw [hs, sum_pPowerTorsionChars_eq_ite p hAb n y]
    by_cases hN : (y : F) ∈ NN p n V
    · have hm : d0⁻¹ * x ∈ NN p n V := by rw [← hyF]; exact hN
      rw [(hf x).1 hm, if_pos hN, inv_mul_cancel₀ hc]
    · have hm : ¬ d0⁻¹ * x ∈ NN p n V := by rw [← hyF]; exact hN
      rw [(hf x).2 hm, if_neg hN, mul_zero]
  · have hnot : x ∉ {x | d0⁻¹ * x ∈ NN p n V} := fun h => hx (by
      have h' := (h : d0⁻¹ * x ∈ NN p n V).1
      simpa using V.mul_mem hd0 h')
    rw [(hf x).2 hnot, Finset.sum_eq_zero fun ψ _ => by rw [charExtendZero_of_not_mem p hV _ _ x hx, mul_zero],
      mul_zero]

end
end
end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
