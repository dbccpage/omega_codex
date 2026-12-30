import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.UltrafilterLimit

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ]

theorem cosetIndicator_congr {V W : Subgroup Φ} {y q y' q' : Φ} (h : q⁻¹ * y ∈ V ↔ q'⁻¹ * y' ∈ W) :
    cosetIndicator₂ p V y q = cosetIndicator₂ p W y' q' := by
  unfold cosetIndicator₂
  by_cases h' : q⁻¹ * y ∈ V
  · rw [if_pos (QuotientGroup.eq.2 h'), if_pos (QuotientGroup.eq.2 (h.1 h'))]
  · rw [if_neg fun e => h' (QuotientGroup.eq.1 e), if_neg fun e => h' (h.2 (QuotientGroup.eq.1 e))]

theorem cosetIndicator_inv (V : Subgroup Φ) [hV : V.Normal] (y t : Φ) : cosetIndicator₂ p V y t⁻¹ = cosetIndicator₂ p V y⁻¹ t :=
  cosetIndicator_congr p (by rw [inv_inv, ← mul_inv_rev, inv_mem_iff]; exact hV.mem_comm_iff)

theorem cosetIndicator_eq_sum {W W' : Subgroup Φ} (hle : W' ≤ W) [Fintype (W ⧸ W'.subgroupOf W)] (q : Φ) :
    cosetIndicator₂ p W q = ∑ u : W ⧸ W'.subgroupOf W, cosetIndicator₂ p W' (q * (u.out : Φ)) := by
  funext t
  rw [Finset.sum_apply]
  unfold cosetIndicator₂
  by_cases h : q⁻¹ * t ∈ W
  · have key : ∀ u : W ⧸ W'.subgroupOf W, (t : Φ ⧸ W') = ((q * (u.out : Φ) : Φ) : Φ ⧸ W') ↔
        ((⟨q⁻¹ * t, h⟩ : W) : W ⧸ W'.subgroupOf W) = u := fun u => by
      conv_rhs => rw [← QuotientGroup.out_eq' u]
      rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [if_pos (QuotientGroup.eq.2 h).symm,
      Finset.sum_eq_single ((⟨q⁻¹ * t, h⟩ : W) : W ⧸ W'.subgroupOf W), if_pos ((key _).2 rfl)]
    · exact fun u _ hu => if_neg fun e => hu ((key u).1 e).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg fun e => h (QuotientGroup.eq.1 e.symm)]
    refine (Finset.sum_eq_zero fun u _ => if_neg fun e => h ?_).symm
    have := W.mul_mem u.out.2 (hle (QuotientGroup.eq.1 e.symm))
    simpa [mul_assoc] using this

variable [TopologicalSpace Φ]

def equivarianceSubmodule (R : Subgroup Φ) (L : Φ → (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) : Submodule ℤ_[p] (Φ → ℤ_[p]) where
  carrier := {f | ContinuousOn (fun r : Φ => L r f) R ∧ (∀ r ∈ R, ∀ r' ∈ R, L (r * r') f = L r f + L r' f) ∧
    ∀ y : Φ, ∀ r ∈ R, L (y * r * y⁻¹) f = L r fun t : Φ => f (y * t)}
  zero_mem' := ⟨by simp only [map_zero]; exact continuousOn_const, fun _ _ _ _ => by simp, fun y r _ => by
    rw [map_zero]
    exact (map_zero (L r)).symm⟩
  add_mem' := fun {f f'} h h' => ⟨by simp only [map_add]; exact h.1.add h'.1, fun r hr r' hr' => by
    simp only [map_add, h.2.1 r hr r' hr', h'.2.1 r hr r' hr']
    ring, fun y r hr => by
    rw [map_add, h.2.2 y r hr, h'.2.2 y r hr, ← map_add]
    rfl⟩
  smul_mem' := fun a f h => ⟨by simp only [map_smul]; exact h.1.const_smul a, fun r hr r' hr' => by
    simp only [map_smul, h.2.1 r hr r' hr', smul_add], fun y r hr => by
    rw [map_smul, h.2.2 y r hr, ← map_smul]
    rfl⟩

theorem mem_Sb_of_approx_mod_prime_pow {R : Subgroup Φ} {L : Φ → (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]} {F : Φ → ℤ_[p]}
    (h : ∀ n : ℕ, ∃ f ∈ equivarianceSubmodule p R L, ∃ e : Φ → ℤ_[p], F = f + (p : ℤ_[p]) ^ n • e) : F ∈ equivarianceSubmodule p R L := by
  have z : ∀ (n : ℕ) (r : Φ) (f e : Φ → ℤ_[p]), PadicInt.toZModPow n (L r (f + (p : ℤ_[p]) ^ n • e)) =
      PadicInt.toZModPow n (L r f) := fun n r f e => by
    rw [map_add, map_smul, smul_eq_mul, map_add, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
  refine ⟨continuousOn_iff_continuous_domRestrict.2 (lm_cont p _ fun n => ?_), fun r hr r' hr' =>
    PadicInt.ext_of_toZModPow.1 fun n => ?_, fun y r hr => PadicInt.ext_of_toZModPow.1 fun n => ?_⟩
  · obtain ⟨f, hf, e, rfl⟩ := h n
    simp only [Set.domRestrict_apply, z]
    exact (IsLocallyConstant.iff_continuous _).2
      ((LatticeCellBound.toZMod_cont n).comp (continuousOn_iff_continuous_domRestrict.1 hf.1))
  · obtain ⟨f, hf, e, rfl⟩ := h n
    rw [z, map_add (PadicInt.toZModPow n), z, z, hf.2.1 r hr r' hr', map_add]
  · obtain ⟨f, hf, e, rfl⟩ := h n
    rw [z, hf.2.2 y r hr]
    exact (z n r (fun t => f (y * t)) fun t => e (y * t)).symm
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
