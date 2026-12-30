import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem repartitionDualSmul_add_left (f f' : F) (ω : Module.Dual k (RepartitionSpace k F)) :
    RepartitionDualSmul (f + f') ω = RepartitionDualSmul f ω + RepartitionDualSmul f' ω := by
  ext a; simp [repartitionDualSmul_apply, add_smul]

theorem repartitionDualSmul_smul_left (c : k) (f : F) (ω : Module.Dual k (RepartitionSpace k F)) :
    RepartitionDualSmul (c • f) ω = c • RepartitionDualSmul f ω := by
  ext a; simp [repartitionDualSmul_apply, smul_assoc]

theorem repartitionDualSmul_comp (f f' : F) (ω : Module.Dual k (RepartitionSpace k F)) :
    RepartitionDualSmul f (RepartitionDualSmul f' ω) = RepartitionDualSmul (f' * f) ω := by
  ext a; simp [repartitionDualSmul_apply, mul_smul]

theorem one_smul_functional (ω : Module.Dual k (RepartitionSpace k F)) : RepartitionDualSmul 1 ω = ω := by
  ext a; simp [repartitionDualSmul_apply]

theorem repartitionDualSmul_zero_left (ω : Module.Dual k (RepartitionSpace k F)) : RepartitionDualSmul 0 ω = 0 := by
  ext a; simp [repartitionDualSmul_apply]

theorem repartitionDualSmul_zero_right (f : F) : RepartitionDualSmul f (0 : Module.Dual k (RepartitionSpace k F)) = 0 := by
  ext a; simp [repartitionDualSmul_apply]

theorem repartitionDualSmul_add_right (f : F) (ω ω' : Module.Dual k (RepartitionSpace k F)) :
    RepartitionDualSmul f (ω + ω') = RepartitionDualSmul f ω + RepartitionDualSmul f ω' := by
  ext a; simp [repartitionDualSmul_apply]

theorem repartitionDualSmul_neg_left (f : F) (ω : Module.Dual k (RepartitionSpace k F)) : RepartitionDualSmul (-f) ω = -RepartitionDualSmul f ω := by
  ext a; simp [repartitionDualSmul_apply, neg_smul]

theorem riemannRochSpace_sub_single_le (D : HDiv k F) (V : HPlace k F) (n : ℕ) :
    LSp (D - Finsupp.single V (n : ℤ)) ≤ LSp D := by
  unfold LSp
  apply Submodule.span_mono
  intro f hf W t ht
  have h0 : 0 < W.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero W ht)
  refine (hf W t ht).trans (zpow_le_zpow_right_of_le_one₀ h0 ht.1.le ?_)
  have : 0 ≤ (Finsupp.single V (n : ℤ)) W := by
    classical
    rw [Finsupp.single_apply]; split_ifs <;> omega
  simp only [Finsupp.sub_apply]; omega

theorem divisor_deg_sub_single (D : HDiv k F) (V : HPlace k F) (n : ℕ) (hV : V.deg = 1) :
    HDiv.deg (D - Finsupp.single V (n : ℤ)) = HDiv.deg D - n := by
  have h := (degHom k F).map_sub D (Finsupp.single V (n : ℤ))
  change HDiv.deg _ = HDiv.deg D - HDiv.deg _ at h
  rw [h]
  congr 1
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hV]; simp

end

theorem weilDifferential_rank_one (h3 : WeilDifferentialDimension.{u}) (h4 : WeilDifferentialSmulMem.{u}) : WeilDifferentialsProportional.{u} := by
  intro k F _ _ _ hB g hg D ω ω' hω hω' hne
  by_contra hno
  simp only [not_exists] at hno
  have := hB.2.2.2.1
  obtain ⟨V⟩ := Infinite.nonempty (HPlace k F)
  have hV : V.deg = 1 := hB.2.2.2.2 V
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      (Module.finrank k (LSp D) : ℤ) - HDiv.deg D + 3 * g - 3 < n :=
    ⟨((Module.finrank k (LSp D) : ℤ) - HDiv.deg D + 3 * g - 3).toNat + 1, by omega⟩
  set Bd : HDiv k F := Finsupp.single V (n : ℤ) with hBd
  set E : HDiv k F := D - Bd with hE
  have hBdeg : HDiv.deg Bd = n := by
    rw [hBd]; unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hV]; simp
  let Φ : (LSp Bd × LSp Bd) →ₗ[k] WeilDifferentialsOfDivisor E :=
    { toFun := fun p => ⟨RepartitionDualSmul (p.1 : F) ω + RepartitionDualSmul (p.2 : F) ω',
        (WeilDifferentialsOfDivisor E).add_mem (h4 k F D Bd _ ω p.1.2 hω) (h4 k F D Bd _ ω' p.2.2 hω')⟩
      map_add' := fun p q => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, repartitionDualSmul_add_left]
        abel
      map_smul' := fun c p => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, repartitionDualSmul_smul_left,
          SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : RepartitionDualSmul (p.1 : F) ω + RepartitionDualSmul (p.2 : F) ω' = 0 := congrArg Subtype.val hp
    by_cases hf' : (p.2 : F) = 0
    · rw [hf', repartitionDualSmul_zero_left, add_zero] at h0
      by_cases hf : (p.1 : F) = 0
      · exact Prod.ext (Subtype.ext hf) (Subtype.ext hf')
      · exfalso
        apply hne
        have := congrArg (RepartitionDualSmul (p.1 : F)⁻¹) h0
        rwa [repartitionDualSmul_comp, mul_inv_cancel₀ hf, one_smul_functional, repartitionDualSmul_zero_right] at this
    · exfalso
      have := congrArg (RepartitionDualSmul (p.2 : F)⁻¹) h0
      rw [repartitionDualSmul_add_right, repartitionDualSmul_comp, repartitionDualSmul_comp, mul_inv_cancel₀ hf', one_smul_functional,
        repartitionDualSmul_zero_right] at this
      apply hno (-((p.1 : F) * (p.2 : F)⁻¹))
      rw [repartitionDualSmul_neg_left]
      exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact this)
  have : FiniteDimensional k (WeilDifferentialsOfDivisor E) := (h3 k F hB g hg E).1
  have : FiniteDimensional k (LSp Bd) := (hg.1 Bd).1
  have : FiniteDimensional k (LSp D) := (hg.1 D).1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at hle
  have hle' : (2 * Module.finrank k (LSp Bd) : ℤ) ≤ Module.finrank k (WeilDifferentialsOfDivisor E) := by
    have := (Nat.cast_le (α := ℤ)).2 hle; push_cast at this; omega
  have hB1 := (hg.1 Bd).2
  have h3E := (h3 k F hB g hg E).2
  have hdE : HDiv.deg E = HDiv.deg D - n := divisor_deg_sub_single D V n hV
  have hmono := Submodule.finrank_mono (riemannRochSpace_sub_single_le D V n)
  have hmono' : (Module.finrank k (LSp E) : ℤ) ≤ Module.finrank k (LSp D) := by
    exact_mod_cast hmono
  change HDiv.deg Bd + 1 - g ≤ _ at hB1
  rw [hBdeg] at hB1
  rw [hdE] at h3E
  omega

end K
end PadicSections
