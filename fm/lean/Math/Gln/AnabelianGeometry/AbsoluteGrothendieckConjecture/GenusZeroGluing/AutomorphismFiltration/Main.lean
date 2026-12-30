import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.Filtration

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)

theorem scalarAutFiltration_of_separation (l : ℕ) [Fact l.Prime] : Sep_Cut l → ScalarAutFiltration l := by
  intro hsep F _ _ _ _ _ _ r b hF
  refine ⟨polyFixingSubgroup l F, fun m => {f : F → ℤ_[l] // Pol l (m + 2) f} × F,
    fun m i a => i.1.1 (a.1.1 i.2) - i.1.1 i.2, ⟨?_, J_normal, ?_, fun m hm => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  ·
    ext a
    refine ⟨fun h => MonoidHom.mem_ker.2 (mem_polyFixingSubgroup.1 h).1, fun h => mem_polyFixingSubgroup.2 ⟨MonoidHom.mem_ker.1 h,
      fun f hf y => ?_⟩⟩
    have h1 : (a.1.2 : ℤ_[l]) = 1 := by
      have : a.1.2 = 1 := MonoidHom.mem_ker.1 h
      rw [this, Units.val_one]
    have := (scalarAut_continuous_and_scalar a).2 _ (isHom_sub_of_pol_two hf) y
    rw [h1, one_mul] at this
    exact sub_left_injective this
  ·
    intro a ha
    have hw : a.1.2 = 1 := (mem_polyFixingSubgroup.1 (ha 1 le_rfl)).1
    have hid : ∀ y : F, a.1.1 y = y := by
      intro y
      by_contra hne
      have hg : a.1.1 y * y⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.1 h)
      obtain ⟨m, f, hf, hfg⟩ := hsep F r b hF _ hg
      have hf' : Pol l (m + 1 + 1) (fun z => f (z * y⁻¹)) :=
        polynomialFun_of_le (by omega) (pol_right_translate y⁻¹ hf)
      have := (mem_polyFixingSubgroup.1 (ha (m + 1) (by omega))).2 _ hf' y
      simp only [mul_inv_cancel] at this
      exact hfg this
    apply Subtype.ext
    apply Prod.ext
    · exact MulEquiv.ext hid
    · exact hw
  ·
    intro a
    refine ⟨fun h => ⟨mem_polyFixingSubgroup.2 ⟨(mem_polyFixingSubgroup.1 h).1, fun f hf y => (mem_polyFixingSubgroup.1 h).2 f (polynomialFun_succ_of hf) y⟩,
      fun i => sub_eq_zero.2 ((mem_polyFixingSubgroup.1 h).2 i.1.1 i.1.2 i.2)⟩, fun h => mem_polyFixingSubgroup.2
      ⟨(mem_polyFixingSubgroup.1 h.1).1, fun f hf y => sub_eq_zero.1 (h.2 ⟨⟨f, hf⟩, y⟩)⟩⟩
  ·
    intro i a ha a' ha'
    obtain ⟨⟨f, hf⟩, y⟩ := i
    have hψ : Pol l (m + 1) (fun y => f (a.1.1 y) - f y) :=
      polynomialFun_of_le (by omega) (hom_pol (isHom_sub_of_mem_polyFixingSubgroup ha hf))
    have := (mem_polyFixingSubgroup.1 ha').2 _ hψ y
    show f (a.1.1 (a'.1.1 y)) - f y = (f (a.1.1 y) - f y) + (f (a'.1.1 y) - f y)
    linear_combination this
  ·
    intro i β a ha
    obtain ⟨⟨f, hf⟩, y⟩ := i
    have hβ := scalarAut_continuous_and_scalar β
    have hg := pol_comp_sub_pow_smul β.1.1 hβ.1 _ hβ.2 hf
    have e1 := (mem_polyFixingSubgroup.1 ha).2 _ hg (β.1.1⁻¹ y)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulAut.apply_inv_self] at e1
    have e2 : f (a.1.1 (β.1.1⁻¹ y)) - f (β.1.1⁻¹ y) =
        ((β.1.2⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * (f (a.1.1 y) - f y) := (scalarAut_continuous_and_scalar β⁻¹).2 _ (isHom_sub_of_mem_polyFixingSubgroup ha hf) y
    have hu : (β.1.2 : ℤ_[l]) * ((β.1.2⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) = 1 := Units.mul_inv _
    show f (β.1.1 (a.1.1 (β.1.1⁻¹ y))) - f y = (β.1.2 : ℤ_[l]) ^ m * (f (a.1.1 y) - f y)
    linear_combination e1 + (β.1.2 : ℤ_[l]) ^ (m + 1) * e2 +
      (β.1.2 : ℤ_[l]) ^ m * (f (a.1.1 y) - f y) * hu
  ·
    intro X _ c hc m i
    exact ((pol_succ_iff_rightDiff.1 i.1.2).1.comp (hc i.2)).sub continuous_const

end AbsoluteGrothendieck.GenusZeroProLGluing
