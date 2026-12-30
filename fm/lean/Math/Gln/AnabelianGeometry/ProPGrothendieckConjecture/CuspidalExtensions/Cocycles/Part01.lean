import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Cocycles.LeftTranslation

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
theorem thD1 : SurfaceGroupBasicProperties → OneMeasureBoundsAll → CyclesFromUniqueCocycles → SurfaceDualityFormula → D1 := by
  intro _ hH hC hF p _ g Q _ _ _ S q c hq hc c0
  obtain ⟨m, hm, hb⟩ := hH p Q (Fin (g + 2) ⊕ Fin (g + 2)) (fun s t => s = t * q) (fun i t => Sum.elim S.a S.b i * t)
    (fun i => c (Sum.elim S.a S.b i)) (fun _ => continuous_const_mul _) (fun _ => hc.1 _) (by
      intro k ψ iv cyc
      obtain ⟨z, ⟨hz, du⟩, -⟩ := hC p _ Q S q k (fun i => ψ (.inl i)) (fun i => ψ (.inr i)) (fun i t => iv _ _ _ rfl) (fun i t => iv _ _ _ rfl)
        (fun t => by rw [Finset.sum_add_distrib]; exact (Fintype.sum_sum_type _).symm.trans (cyc t))
      have := hF p g Q S q c k z _ _ hq hc hz du
      rw [c0, neg_zero, Finset.sum_add_distrib] at this
      exact (Fintype.sum_sum_type _).trans this)
  refine ⟨m, hm, fun x k φ ψ hφ e => ?_⟩
  obtain rfl : ψ = by_L x φ := LocallyConstant.ext e
  have iv : ∀ x (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * q) = φ t) → ∀ t, by_L x φ (t * q) = by_L x φ t :=
    fun x φ h t => by rw [by_L_apply, by_L_apply, ← mul_assoc, h]
  have LL : ∀ x y (φ : LocallyConstant Q (ZMod (p ^ k))), by_L y (by_L x φ) = by_L (x * y) φ := fun x y φ => by
    ext t; simp only [by_L_apply, mul_assoc]
  have L1 : ∀ φ : LocallyConstant Q (ZMod (p ^ k)), by_L 1 φ = φ := fun φ => by ext t; simp only [by_L_apply, one_mul]
  have o1 : ∀ φ : LocallyConstant Q (ZMod (p ^ k)), (∀ t, φ (t * q) = φ t) → c 1 k φ = 0 := fun φ h => by
    simpa using hc.2.2 1 1 k φ φ h (by simp)
  let H : Subgroup Q :=
    { carrier := {x | ∀ φ : LocallyConstant Q (ZMod (p ^ k)), (∀ t, φ (t * q) = φ t) → c x k φ = m k (by_L x φ) - m k φ}
      one_mem' := fun φ h => by rw [o1 φ h, L1, sub_self]
      mul_mem' := fun {x y} hx hy φ h => by
        rw [hc.2.2 x y k φ (by_L x φ) h fun _ => rfl, hx φ h, hy _ (iv x φ h), LL]; abel
      inv_mem' := fun {x} hx φ h => by
        have := hc.2.2 x⁻¹ x k φ (by_L x⁻¹ φ) h fun _ => rfl
        rw [hx _ (iv x⁻¹ φ h), LL, inv_mul_cancel, o1 φ h, L1] at this
        rw [eq_neg_of_add_eq_zero_left this.symm, neg_sub] }
  refine by_ind S H ?_ (fun i φ h => hb (.inl i) k φ _ (fun s t e => e ▸ h t) fun _ => rfl)
    (fun i φ h => hb (.inr i) k φ _ (fun s t e => e ▸ h t) fun _ => rfl) x φ hφ
  change IsClosed {x | ∀ φ : LocallyConstant Q (ZMod (p ^ k)), (∀ t, φ (t * q) = φ t) → c x k φ = m k (by_L x φ) - m k φ}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun φ => isClosed_iInter fun _ => ?_
  have := ((hc.2.1 k φ).sub ((by_lc φ).comp fun v => m k v - m k φ)).isClosed_fiber 0
  simpa [sub_eq_zero] using this
end ProPGrothendieck.CuspidalExtension
