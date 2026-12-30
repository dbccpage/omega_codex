import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartProductStatement
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.LocalIdeles
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.AlgebraicValues
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.SmoothPartFiniteTwist
open ArtinAllFieldsProofs.Z

theorem root_mem_range {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {z : ℂ_[p]} {n : ℕ} (hn : 0 < n)
    (h : z ^ n = 1) : z ∈ Set.range ι := by
  have : NeZero n := ⟨hn.ne'⟩
  have hz := (Complex.isPrimitiveRoot_exp n hn.ne').map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one h
  exact ⟨_, (map_pow ι _ i).trans hi⟩

theorem inv_iota {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (c : ℂ) : ArtinAllFieldsProofs.Z.inv ι (ι c) = c :=
  ι.injective (Classical.epsilon_spec (p := fun x : ℂ => ι x = ι c) ⟨c, rfl⟩)

end ArtinAllFieldsLemmas.SmoothPartFiniteTwist

open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.SmoothPartFiniteTwist in
theorem ArtinAllFieldsProofs.Z.B.smoothPartMul_holds : ArtinAllFieldsProofs.Z.B.SmoothPartMul := by
  unfold ArtinAllFieldsProofs.Z.B.SmoothPartMul
  intro p _ ι E _ _ ιE hstd K _ _ _ S hS χ k hχ hcrit α hα w x hx
  obtain ⟨n, hn, hαn⟩ := hα
  obtain ⟨y, hy, hy'⟩ := ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headIdeles_holds K w x hx
  simp only [ArtinAllFieldsLemmas.SmoothPartLocalNorm.smoothPartAt_eq_inv ι S _ _ hy hy']
  obtain ⟨a, ha⟩ := ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headAlgValues_holds p ι E ιE hstd K S hS χ k hχ hcrit y
  obtain ⟨b, hb⟩ := root_mem_range ι hn (z := (α (cls K S y) : ℂ_[p]))
    (by rw [← Units.val_pow_eq_pow_val, hαn, Units.val_one])
  have h₁ : sm ι (χ * α) k y = ι (a * b) := by
    rw [map_mul, ha, hb]
    simp only [sm, MonoidHom.mul_apply, Units.val_mul]
    ring
  have h₂ : sm ι α (fun _ => 0) y = ι b := by
    simp [sm, hb]
  rw [h₁, h₂, ← ha, inv_iota, inv_iota, inv_iota]
