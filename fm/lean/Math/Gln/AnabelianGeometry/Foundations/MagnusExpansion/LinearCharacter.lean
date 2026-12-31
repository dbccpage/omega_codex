import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationCharacteristic

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps

namespace LinearLetterCharacter

variable {p g w n : ℕ} [Fact p.Prime]

noncomputable def ee (N : ℕ) (hN : ∀ i : SL g, (N : ℤ) • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) = 0)
    (ρ : ℤ_[p] →+* ZMod N) (v : SL g → ℤ_[p]) : SurfaceWordRing p g w n :=
  ∑ i, ZMod.lift N ⟨zmultiplesHom _ (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)), by
    rw [zmultiplesHom_apply]; exact hN i⟩ (ρ (v i))

variable (N : ℕ) (hN : ∀ i : SL g, (N : ℤ) • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) = 0)
  (ρ : ℤ_[p] →+* ZMod N)

theorem residueCombination_add (v v' : SL g → ℤ_[p]) : ee N hN ρ (v + v') = ee N hN ρ v + ee N hN ρ v' := by
  unfold ee
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, map_add, map_add]

theorem linearCharacter_eq_zero_of_residue (v : SL g → ℤ_[p]) (h : ∀ i, ρ (v i) = 0) : ee N hN ρ v = 0 := by
  unfold ee
  exact Finset.sum_eq_zero fun i _ => by rw [h i, map_zero]

theorem residueCombination_mem (v : SL g → ℤ_[p]) : ee N hN ρ v ∈ J p g w n w := by
  unfold ee
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (ρ (v i))
  rw [← hm, ZMod.lift_coe, zmultiplesHom_apply]
  exact AddSubgroup.zsmul_mem _ (X_mem p g w n i) m

theorem linearCharacter_single (i : SL g) :
    ee N hN ρ (Pi.single i 1) = SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) := by
  unfold ee
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, map_zero])
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [Pi.single_eq_same, map_one, ← Int.cast_one, ZMod.lift_coe]
  show zmultiplesHom _ _ (1 : ℤ) = _
  rw [zmultiplesHom_apply, one_zsmul]

theorem ee_mul_ee_eq_zero (hn : n ≤ w + w) (v v' : SL g → ℤ_[p]) : ee N hN ρ v * ee N hN ρ v' = 0 :=
  eq_zero hn (mul_mem (residueCombination_mem N hN ρ v) (residueCombination_mem N hN ρ v'))

section chi

variable {F : Type} [Group F] [TopologicalSpace F] (ab : F → (SL g → ℤ_[p]))
  (hab : ∀ a b, ab (a * b) = ab a + ab b)
include hab

omit [TopologicalSpace F] in
theorem ab_one : ab 1 = 0 := by simpa using hab 1 1

noncomputable def linearCharacterHom (hn : n ≤ w + w) : F →* SurfaceWordRing p g w n where
  toFun f := 1 + ee N hN ρ (ab f)
  map_one' := by
    rw [ab_one ab hab, linearCharacter_eq_zero_of_residue N hN ρ 0 (fun i => map_zero ρ), add_zero]
  map_mul' a b := by
    rw [hab, residueCombination_add, mul_add, add_mul, add_mul, ee_mul_ee_eq_zero N hN ρ hn, one_mul, mul_one, one_mul]
    abel

theorem good_chi (hn : n ≤ w + w) (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (hc : Continuous ab) (hx : ∀ i, ab (x i) = Pi.single i 1) (j : ℕ)
    (hρ : ∀ z : ℤ_[p], z ∈ (Ideal.span {(p : ℤ_[p]) ^ j} : Ideal ℤ_[p]) → ρ z = 0) :
    Good p g w x n (linearCharacterHom N hN ρ ab hab hn).toHomUnits := by
  have := hF.prop.grp
  refine ⟨?_, fun i => ?_⟩
  · apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have hr : (0 : ℝ) < (p : ℝ) ^ (-(j : ℤ)) :=
      zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
    have hb : ab ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(j : ℤ))) ∈ nhds (1 : F) :=
      hc.continuousAt.preimage_mem_nhds (by rw [ab_one ab hab]; exact Metric.ball_mem_nhds _ hr)
    refine Filter.mem_of_superset hb fun f hf => ?_
    rw [Set.mem_preimage, mem_ball_zero_iff] at hf
    show f ∈ (linearCharacterHom N hN ρ ab hab hn).toHomUnits.ker
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [MonoidHom.coe_toHomUnits, Units.val_one]
    show 1 + ee N hN ρ (ab f) = 1
    rw [linearCharacter_eq_zero_of_residue N hN ρ _ (fun i => hρ _ ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp
      ((norm_le_pi_norm (ab f) i).trans hf.le))), add_zero]
  · rw [MonoidHom.coe_toHomUnits]
    show 1 + ee N hN ρ (ab (x i)) = _
    rw [hx i, linearCharacter_single]

theorem val_eq (hn : n ≤ w + w) (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (hc : Continuous ab) (hx : ∀ i, ab (x i) = Pi.single i 1) (j : ℕ)
    (hρ : ∀ z : ℤ_[p], z ∈ (Ideal.span {(p : ℤ_[p]) ^ j} : Ideal ℤ_[p]) → ρ z = 0)
    (φ : F →* (SurfaceWordRing p g w n)ˣ) (hφ : Good p g w x n φ) (f : F) :
    ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + ee N hN ρ (ab f) := by
  rw [unique p x hF n φ _ hφ (good_chi N hN ρ ab hab hn x hF hc hx j hρ),
    MonoidHom.coe_toHomUnits]
  rfl

end chi

end LinearLetterCharacter

end MagnusFiltration
end PadicSections
