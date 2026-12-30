import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EdgeClassDual.ExactnessLemmas

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (o t : Y → X)

def edgeDifferenceKernelConstant (n : ℕ) : Prop :=
  ∀ f : LocallyConstant X (ZMod n), (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s

def edgeDifferenceSurjective (n : ℕ) : Prop :=
  ∀ h : LocallyConstant Y (ZMod n), ∃ f : LocallyConstant X (ZMod n), ∀ e, f (t e) - f (o e) = h e

theorem edgeDifferenceKernelConstant_pow_zero : edgeDifferenceKernelConstant o t (p ^ 0) := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  exact fun f _ => ⟨0, fun v => Subsingleton.elim _ _⟩

theorem edgeDifferenceSurjective_pow_zero : edgeDifferenceSurjective o t (p ^ 0) := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  exact fun h => ⟨0, fun e => Subsingleton.elim _ _⟩

theorem E1_succ (m : ℕ) (h1 : edgeDifferenceKernelConstant o t p) (hm : edgeDifferenceKernelConstant o t (p ^ m)) : edgeDifferenceKernelConstant o t (p ^ (m + 1)) := by
  intro f hf
  obtain ⟨s, hs⟩ := hm (f.map (zmodPowSuccReduction p m)) (fun e => by simp only [LocallyConstant.map_apply, Function.comp_apply, hf e])
  let g : LocallyConstant X (ZMod p) := f.map (fun y => zmodValDivPow p m (y - zmodPowSuccLift p m s))
  obtain ⟨s', hs'⟩ := h1 g (fun e => by simp only [g, LocallyConstant.map_apply, Function.comp_apply, hf e])
  refine ⟨zmodMulPowInclusion p m s' + zmodPowSuccLift p m s, fun v => ?_⟩
  have h0 : zmodPowSuccReduction p m (f v - zmodPowSuccLift p m s) = 0 := by
    rw [map_sub, zmodPowSuccReduction_zmodPowSuccLift]
    have := hs v
    simp only [LocallyConstant.map_apply, Function.comp_apply] at this
    rw [this, sub_self]
  have h2 := zmodInclusion_dv_of_pi_eq_zero p m _ h0
  have h3 := hs' v
  simp only [g, LocallyConstant.map_apply, Function.comp_apply] at h3
  rw [h3] at h2
  rw [h2]; ring

theorem edgeDifferenceSurjective_pow_succ (m : ℕ) (ho : Continuous o) (ht : Continuous t) (h2 : edgeDifferenceSurjective o t p)
    (hm : edgeDifferenceSurjective o t (p ^ m)) : edgeDifferenceSurjective o t (p ^ (m + 1)) := by
  intro h
  obtain ⟨f0, hf0⟩ := hm (h.map (zmodPowSuccReduction p m))
  let f1 : LocallyConstant X (ZMod (p ^ (m + 1))) := f0.map (zmodPowSuccLift p m)
  let d : Y → ZMod (p ^ (m + 1)) := fun e => h e - (f1 (t e) - f1 (o e))
  have hdl : IsLocallyConstant d :=
    h.isLocallyConstant.sub ((f1.isLocallyConstant.comp_continuous ht).sub
      (f1.isLocallyConstant.comp_continuous ho))
  have hd0 : ∀ e, zmodPowSuccReduction p m (d e) = 0 := by
    intro e
    have := hf0 e
    simp only [LocallyConstant.map_apply, Function.comp_apply] at this
    simp only [d, f1, LocallyConstant.map_apply, Function.comp_apply, map_sub, zmodPowSuccReduction_zmodPowSuccLift]
    rw [this, sub_self]
  obtain ⟨g, hg⟩ := h2 ⟨fun e => zmodValDivPow p m (d e), hdl.comp (zmodValDivPow p m)⟩
  refine ⟨f1 + g.map (zmodMulPowInclusion p m), fun e => ?_⟩
  have hge := hg e
  simp only [LocallyConstant.coe_mk] at hge
  have key : zmodMulPowInclusion p m (g (t e)) - zmodMulPowInclusion p m (g (o e)) = d e := by
    rw [← map_sub, hge, zmodInclusion_dv_of_pi_eq_zero p m _ (hd0 e)]
  simp only [LocallyConstant.coe_add, Pi.add_apply, LocallyConstant.map_apply, Function.comp_apply]
  have : f1 (t e) + zmodMulPowInclusion p m (g (t e)) - (f1 (o e) + zmodMulPowInclusion p m (g (o e))) =
      (f1 (t e) - f1 (o e)) + (zmodMulPowInclusion p m (g (t e)) - zmodMulPowInclusion p m (g (o e))) := by ring
  rw [this, key]
  simp only [d]; ring

theorem edgeDifference_exact_mod_prime_pow (ho : Continuous o) (ht : Continuous t) (h1 : edgeDifferenceKernelConstant o t p) (h2 : edgeDifferenceSurjective o t p) :
    ∀ m : ℕ, edgeDifferenceKernelConstant o t (p ^ m) ∧ edgeDifferenceSurjective o t (p ^ m) := by
  intro m
  induction m with
  | zero => exact ⟨edgeDifferenceKernelConstant_pow_zero p o t, edgeDifferenceSurjective_pow_zero p o t⟩
  | succ m ih => exact ⟨E1_succ p o t m h1 ih.1, edgeDifferenceSurjective_pow_succ p o t m ho ht h2 ih.2⟩
end
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
