import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.PrescribedValues
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGaloisProofs.KummerCharacter
namespace ArtinGalois.ReciprocityTheoremAssembly

theorem r11_2a_holds : ArtinGalois.ReciprocityTheoremAssembly.GaloisElementsMovingRoot := by
  intro hS _hS2 p _ D S u x hSS hu huS hx
  obtain ⟨g0, hg0⟩ := nonempty_U hS D S u x hSS hu huS hx
  refine ⟨fun g hg => hg.1, ⟨g0, hg0⟩, ?_⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcop : p.Coprime (1 + p) := Nat.coprime_add_self_right.2 (Nat.coprime_one_right p)
  have hunit : IsUnit (((1 + p : ℕ) : ℤ_[p])) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hcop)
  obtain ⟨τ', hτ'⟩ := eps_surjective (p := p) hunit.unit
  obtain ⟨n, hn0, -, hτK1⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := D.K1.toSubgroup)
    Subgroup.FiniteIndex.index_ne_zero τ'
  have hepsτ : ((eps p (τ' ^ n) : ℤ_[p]ˣ) : ℤ_[p]) = (((1 + p) ^ n : ℕ) : ℤ_[p]) := by
    rw [map_pow, hτ', Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    push_cast; rfl
  set a := (1 + p) ^ n with ha
  clear_value a
  have ha2 : 2 ≤ a := by
    rw [ha]; exact le_trans (by omega) (Nat.le_self_pow hn0.ne' (1 + p))
  obtain ⟨m, hm⟩ := D.ξ_open
  set N := p ^ m * (a - 1) with hNdef
  clear_value N
  have hN : 0 < N := by
    rw [hNdef]; exact Nat.mul_pos (pow_pos (by omega) m) (by omega)
  have hgen := gen_elem D hτK1 hepsτ (by omega) hm
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨g, hg, rfl⟩
  refine ⟨(fun f => (fun j => D.ξ j g)⁻¹ * f) ⁻¹' Set.range (fun z : ZMod p → D.W => z ^ N), ?_, ?_, ?_⟩
  · rintro f ⟨z, hz⟩
    obtain ⟨h, hhK1, hhfix, hhξ⟩ := hgen z
    refine ⟨g * h, ⟨mul_mem hg.1 hhK1, ?_, ?_⟩, ?_⟩
    · intro k y hy
      rw [map_mul, AlgEquiv.mul_apply, hhfix k y (fun g' hg' => hy.1 g' hg')]
      exact hg.2.1 k y hy
    · obtain ⟨y, hy, hmove⟩ := hg.2.2
      refine ⟨y, hy, ?_⟩
      rw [map_mul, AlgEquiv.mul_apply, hhfix 1 y (fun g' hg' => by rw [pow_one, hy]; exact hx.1.1 g' hg')]
      exact hmove
    · funext j
      show D.ξ j (g * h) = f j
      rw [xi_mul D j hg.1 hhK1, hhξ j, ← hNdef]
      have := congrFun hz j
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.inv_apply] at this
      rw [this, mul_inv_cancel_left]
  · exact (open_pow hN).preimage (continuous_const.mul continuous_id)
  · exact ⟨1, by simp⟩
end ArtinGalois.ReciprocityTheoremAssembly
