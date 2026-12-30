import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LiftPowers

namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C Multiplicative
theorem unipotent_and_difference_mem_of_padic_power {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {υ : Multiplicative ℤ_[p] →* MulAut Y.Q} (cυ : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => υ z.1 z.2) (z : Multiplicative ℤ_[p]) : (C.IsFrattiniTrivial p (υ (.ofAdd 1)) → C.IsFrattiniTrivial p (υ z)) ∧ (HasMultiplier₂ (υ (.ofAdd 1)) 1 → HasMultiplier₂ (υ z) 1) ∧
    ∀ U : Subgroup Y.Q, C.IsOpenInvariant (υ (.ofAdd 1)) U → C.IsOpenInvariant (υ z) U ∧ (SO.U.isUnipotentOnForms U (υ (.ofAdd 1)) → SO.U.isUnipotentOnForms U (υ z)) ∧ ∀ H : Subgroup Y.Q, IsClosed (H : Set Y.Q) → (∀ y ∈ U, υ (.ofAdd 1) y * y⁻¹ ∈ H) → ∀ y ∈ U, υ z y * y⁻¹ ∈ H := by
  have c1 : Continuous (υ z) := cυ.comp (.prodMk_right z)
  have c2 : ∀ y, Continuous (υ · y) := fun y => cυ.comp (.prodMk_left y)
  have d : ∀ P : MulAut Y.Q → Prop, IsClosed {z | P (υ z)} → (∀ n : ℕ, P (υ (ofAdd 1) ^ n)) → ∀ z, P (υ z) := fun P c h z =>
    PadicInt.denseRange_natCast.induction_on (p := fun z => P (υ (ofAdd z))) z.toAdd c fun n => by rw [← nsmul_one, ofAdd_nsmul, map_pow]; exact h n
  refine ⟨fun h => ⟨c1, fun f o => funext fun y => d (fun k => f (k y) = f y) (isClosed_eq (o.1.comp (c2 y)) continuous_const) (fun n => congrFun ((h.pow n).2 f o) y) z⟩, fun h => ⟨c1, fun l l' a b => ?_⟩, fun U e => ?_⟩
  · refine d (fun k => om p (k ∘ Y.a) (k ∘ Y.b) l l' = _) (isClosed_eq ?_ continuous_const) (fun n => by simpa only [one_pow] using (hasMultiplier_pow h n).2 l l' a b) z
    have f := fun {l : Y.Q →* Multiplicative ℤ_[p]} (a : Continuous l) y => continuous_toAdd.comp (a.comp (c2 y))
    exact continuous_finsetSum _ fun i _ => ((f a _).mul (f b _)).sub ((f a _).mul (f b _))
  have k : ∀ y ∈ U, ∀ z, υ z y ∈ U := fun y m => d (· y ∈ U) ((U.isClosed_of_isOpen e.1).preimage (c2 y)) fun n => ((e.pow n).2 y).2 m
  refine ⟨⟨e.1, fun y => ⟨fun m => by simpa using k _ m z⁻¹, (k y · z)⟩⟩, .imp fun m h l o => funext fun y => ?_, fun H c h y m => d (fun k => k y * y⁻¹ ∈ H) (c.preimage ((c2 y).mul continuous_const))
    (Nat.rec (by simp) fun n i => by simpa [pow_succ', mul_assoc] using mul_mem (h _ (((e.pow n).2 y).2 m)) i) z⟩
  have g : ∀ m : ℕ, Continuous fun w : Multiplicative ℤ_[p] × Y.Q => ((pb (υ w.1) - 1) ^ m) l w.2 := fun m => by
    induction m with
    | zero => exact o.1.comp continuous_snd
    | succ m i => exact ((i.comp (continuous_fst.prodMk cυ)).sub i).congr fun w => by rw [pow_succ']; rfl
  have g' := (g m).comp (.prodMk_left y)
  refine d (fun k => ((pb k - 1) ^ m) l y = 0) (isClosed_eq g' continuous_const) (fun n => ?_) z
  have := SO.U.pow_sub_pow_smul_one_pow_apply_eq_zero (pb (υ (ofAdd 1))) 1 (z := l) (m := m) (by rw [one_smul]; exact h l o) n
  rw [one_pow, one_smul, ← SO.U.pullback_pow₂] at this
  exact congrFun this y
end ProPGrothendieck.SO.A.B
