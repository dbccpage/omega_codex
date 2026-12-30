import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.NormalClosure
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

abbrev additivePadicComplexUnits (l : ℕ) [Fact l.Prime] := Additive (ℂ_[l]ˣ)

theorem G0_F_surj {l : ℕ} [Fact l.Prime] {n : ℤ} (hn : n ≠ 0) :
    Function.Surjective (fun a : additivePadicComplexUnits l => n • a) := by
  intro u
  have hk : 0 < n.natAbs := Int.natAbs_pos.2 hn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul u : ℂ_[l]ˣ) : ℂ_[l]) hk
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne'] at hz
    exact (Additive.toMul u).ne_zero hz.symm
  let w : ℂ_[l]ˣ := Units.mk0 z hz0
  have hw : w ^ n.natAbs = Additive.toMul u := Units.ext (by simp [w, hz])
  rcases Int.natAbs_eq n with h | h
  · refine ⟨Additive.ofMul w, ?_⟩
    show n • Additive.ofMul w = u
    rw [← ofMul_zpow, h, zpow_natCast, hw]; rfl
  · refine ⟨Additive.ofMul w⁻¹, ?_⟩
    show n • Additive.ofMul w⁻¹ = u
    rw [← ofMul_zpow, h, inv_zpow', neg_neg, zpow_natCast, hw]; rfl

instance G0_F_div (l : ℕ) [Fact l.Prime] : DivisibleBy (additivePadicComplexUnits l) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn => G0_F_surj hn

theorem G0_F_inj (l : ℕ) [Fact l.Prime] : Module.Injective ℤ (additivePadicComplexUnits l) :=
  (Module.Baer.iff_injective).1 (Module.Baer.of_divisible (additivePadicComplexUnits l))

theorem zmod_addMonoidHom_injective_of_map_one_ne_zero {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] (φ : ZMod l →+ A)
    (h1 : φ 1 ≠ 0) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  apply h1
  have e : (a⁻¹).val • a = 1 := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne]
  rw [← e, map_nsmul, ha, smul_zero]

theorem nonempty_Ep (l : ℕ) [Fact l.Prime] : Nonempty (PruferCharEmbedding l) := by
  have hl := (Fact.out : l.Prime)
  have hx0 : (l : ℕ) • (((1 / l : ℚ) : AddCircle (1 : ℚ))) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, show ((l : ℚ) * (1 / l)) = 1 by
      rw [mul_one_div, div_self (by exact_mod_cast hl.ne_zero)], AddCircle.coe_period]
  let x₁ : PruferGroup l := ⟨((1 / l : ℚ) : AddCircle (1 : ℚ)), ⟨1, by rw [pow_one]; exact hx0⟩⟩
  have hord : addOrderOf (((1 / l : ℚ) : AddCircle (1 : ℚ))) = l :=
    AddCircle.addOrderOf_period_div (p := (1 : ℚ)) hl.pos
  let f : ZMod l →+ PruferGroup l := ZMod.lift l ⟨zmultiplesHom _ x₁, by
    apply Subtype.ext
    show ((l : ℤ) • x₁ : PruferGroup l).1 = 0
    rw [AddSubgroup.coe_zsmul, natCast_zsmul]; exact hx0⟩
  have hf1 : f 1 = x₁ := by
    have := ZMod.lift_coe l ⟨zmultiplesHom _ x₁, by
      apply Subtype.ext
      show ((l : ℤ) • x₁ : PruferGroup l).1 = 0
      rw [AddSubgroup.coe_zsmul, natCast_zsmul]; exact hx0⟩ 1
    simpa using this
  have hfm : ∀ m : ℕ, f m = m • x₁ := by
    intro m
    rw [← nsmul_one (m : ℕ), map_nsmul, hf1]
  have hx1 : x₁ ≠ 0 := by
    intro h0
    have : (((1 / l : ℚ) : AddCircle (1 : ℚ))) = 0 := congrArg Subtype.val h0
    rw [this, addOrderOf_zero] at hord
    exact hl.one_lt.ne hord
  have hfi : Function.Injective f := zmod_addMonoidHom_injective_of_map_one_ne_zero f (by rw [hf1]; exact hx1)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] l
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hl.ne_zero
  let q : additivePadicComplexUnits l := Additive.ofMul (Units.mk0 ζ hζ0)
  have hq : (l : ℤ) • q = 0 := by
    show Additive.ofMul ((Units.mk0 ζ hζ0) ^ (l : ℤ)) = Additive.ofMul 1
    congr 1
    exact Units.ext (by simp [hζ.pow_eq_one])
  let g : ZMod l →+ additivePadicComplexUnits l := ZMod.lift l ⟨zmultiplesHom _ q, by simpa using hq⟩
  have hg1 : g 1 = q := by
    have := ZMod.lift_coe l ⟨zmultiplesHom _ q, by simpa using hq⟩ 1
    simpa using this
  have hgi : Function.Injective g := zmod_addMonoidHom_injective_of_map_one_ne_zero g (by
    rw [hg1]
    intro h0
    have : Units.mk0 ζ hζ0 = 1 := h0
    exact hζ.ne_one hl.one_lt (congrArg Units.val this))
  obtain ⟨h, hh⟩ := (G0_F_inj l).out f.toIntLinearMap hfi g.toIntLinearMap
  have hker : ∀ z : PruferGroup l, h z = 0 → z = 0 := by
    intro z hz
    by_contra hz0
    have hex : ∃ n : ℕ, l ^ n • z = 0 := by
      obtain ⟨n, hn⟩ := z.2
      exact ⟨n, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hn)⟩
    let n0 := Nat.find hex
    have hn0 : l ^ n0 • z = 0 := Nat.find_spec hex
    have hn0pos : n0 ≠ 0 := by
      intro h0; rw [h0, pow_zero, one_smul] at hn0; exact hz0 hn0
    set w : PruferGroup l := l ^ (n0 - 1) • z with hw
    have hw0 : w ≠ 0 := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0pos) one_pos)
    have hlw : l • w = 0 := by
      rw [hw, smul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0pos)]; exact hn0
    have hwo : addOrderOf w.1 = l := by
      apply addOrderOf_eq_prime
      · rw [← AddSubgroup.coe_nsmul, hlw]; rfl
      · intro h0; exact hw0 (Subtype.ext h0)
    obtain ⟨m, hml, -, hmw⟩ := (AddCircle.addOrderOf_eq_pos_iff hl.pos).1 hwo
    have hwf : w = f m := by
      rw [hfm]
      apply Subtype.ext
      rw [← hmw, AddSubgroup.coe_nsmul]
      show _ = m • (((1 / l : ℚ) : AddCircle (1 : ℚ)))
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one, mul_one_div]
    have hhw : h w = 0 := by rw [hw, map_nsmul, hz, smul_zero]
    have hgm : g m = 0 := by
      have := hh (m : ZMod l)
      change h (f m) = g m at this
      rw [← hwf] at this
      rw [← this]; exact hhw
    have : (m : ZMod l) = 0 := hgi (by rw [hgm, map_zero])
    rw [this, map_zero] at hwf
    exact hw0 hwf
  let E : AddChar (PruferGroup l) ℂ_[l] :=
    { toFun := fun x => ((Additive.toMul (h x) : ℂ_[l]ˣ) : ℂ_[l])
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp [map_add, toMul_add] }
  refine ⟨⟨E, fun x y hxy => ?_⟩⟩
  have e1 : Additive.toMul (h x) = Additive.toMul (h y) := Units.ext hxy
  have e2 : h (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact e1
  exact sub_eq_zero.1 (hker _ e2)

end PadicSections.G.SectionDatumSenTheory
