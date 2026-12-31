import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.Divisors.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.FrobeniusExtension

namespace PadicSections.G.ThetaVarieties

open B

def ThetaCharacteristicCharTwo : Prop :=
  ∀ (k Fk : Type) [Field k] [Field Fk] [Algebra k Fk] (g : ℕ), IsAlgClosed k →
    CharP k 2 → B.IsFunField k Fk →
    B.IsGenus k Fk g → ∃ κ₀ : B.HDiv k Fk, κ₀.deg = (g : ℤ) - 1 ∧
      Module.finrank k (B.LSp (2 • κ₀)) = g

theorem finrank_two_smul_eq_genus_of_isDivOf {k Fk : Type} [Field k] [Field Fk] [Algebra k Fk] {g : ℕ}
    (hL0 : Module.finrank k (LSp (0 : HDiv k Fk)) = 1) {Kc : HDiv k Fk}
    (hKd : HDiv.deg Kc = 2 * (g : ℤ) - 2)
    (hK : ∀ D : HDiv k Fk,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (Kc - D)) = HDiv.deg D + 1 - g)
    {κ₀ : HDiv k Fk} {f : Fk} (hf0 : f ≠ 0) (hfD : IsDivOf k Fk f (Kc - 2 • κ₀)) :
    Module.finrank k (B.LSp (2 • κ₀)) = g := by
  have hsh := G.DivisorShiftDimension.finrank_shift f hf0 _ hfD (2 • κ₀)
  rw [add_sub_cancel] at hsh
  have h1 := hK Kc
  rw [sub_self, hL0, hKd] at h1
  push_cast at h1
  have h2 : (Module.finrank k (LSp Kc) : ℤ) = g := by linarith
  rw [← hsh]; exact_mod_cast h2

theorem exists_thetaCharacteristic_of_char_ne_two (hPDv : FunctionFieldLFunctionRoots₂.PDv) (p : ℕ) (k Fk : Type) [Field k] [Field Fk] [Algebra k Fk]
    (g : ℕ) (hp : p.Prime) (hk : IsAlgClosed k) (hc : CharP k p) (hp2 : p ≠ 2)
    (hF : B.IsFunField k Fk) (hg : B.IsGenus k Fk g) :
    ∃ κ₀ : B.HDiv k Fk, κ₀.deg = (g : ℤ) - 1 ∧ Module.finrank k (B.LSp (2 • κ₀)) = g := by
  classical
  obtain ⟨-, -, -, hL0, hInf, hdg, -⟩ := V.CBaseT_base k Fk hF
  obtain ⟨Kc, hKd, hK⟩ := G.RiemannRochInterpolation.canon hF hg
  obtain ⟨P0⟩ : Nonempty (HPlace k Fk) := inferInstance
  set D0 : HDiv k Fk := Kc - Finsupp.single P0 (2 * (g : ℤ) - 2) with hD0
  have hD0deg : HDiv.deg D0 = 0 := by
    rw [hD0, G.RiemannRochInterpolation.deg_sub, G.RiemannRochInterpolation.deg_single, hdg P0, hKd]; push_cast; ring
  have hD0mem : D0 ∈ DegreeZeroDivisors k Fk := hD0deg
  have h2k : ((2 : ℕ) : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  obtain ⟨y, hy⟩ := hPDv k Fk 2 hF h2k (QuotientAddGroup.mk (⟨D0, hD0mem⟩ : DegreeZeroDivisors k Fk))
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hy
  rw [AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨f, hf0, hfD⟩ := hy
  have hEdeg : HDiv.deg (E : HDiv k Fk) = 0 := E.2
  refine ⟨(E : HDiv k Fk) + Finsupp.single P0 ((g : ℤ) - 1), ?_, ?_⟩
  · rw [G.RiemannRochInterpolation.deg_add, G.RiemannRochInterpolation.deg_single, hdg P0, hEdeg]; push_cast; ring
  · refine finrank_two_smul_eq_genus_of_isDivOf hL0 hKd hK hf0 ?_
    have he : Kc - 2 • ((E : HDiv k Fk) + Finsupp.single P0 ((g : ℤ) - 1)) =
        ((-(2 • E) + ⟨D0, hD0mem⟩ : DegreeZeroDivisors k Fk) : HDiv k Fk) := by
      ext V
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul,
        Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, hD0, Finsupp.sub_apply,
        nsmul_eq_mul]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> push_cast <;> ring
    rw [he]; exact hfD

theorem thetaCharacteristic_of_divisible_of_charTwo (hPDv : FunctionFieldLFunctionRoots₂.PDv) (h2 : ThetaCharacteristicCharTwo) : PlaceDivisorFunctionFieldClause := by
  intro p k Fk _ _ _ g hp hk hc hF hg
  by_cases hp2 : p = 2
  · subst hp2; exact h2 k Fk g hk hc hF hg
  · exact exists_thetaCharacteristic_of_char_ne_two hPDv p k Fk g hp hk hc hp2 hF hg

end PadicSections.G.ThetaVarieties
