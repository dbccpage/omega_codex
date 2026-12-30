import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.HeisenbergHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.Naturality

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem crossedHom_cusp_pow_formula {V R : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]
    (ψ : V →* Rˣ) (hψ : Continuous fun v : V => (ψ v : R)) (φ φ' z : V → R)
    (hφ : Continuous φ) (hφ' : Continuous φ') (hzc : Continuous z)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w)
    (h2 : ∀ v w : V, φ' (v * w) = φ' v + (ψ⁻¹ v : Rˣ) * φ' w)
    (hz : ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w)
    (e : Multiplicative ℤ_[p] →* V) (he : Continuous e) (m : R)
    (hm : ((((ψ (e (Multiplicative.ofAdd 1)))⁻¹ : Rˣ) : R) - 1) * m = φ' (e (Multiplicative.ofAdd 1)))
    (κ : ℤ_[p]) :
    ((((ψ (e (Multiplicative.ofAdd κ)))⁻¹ : Rˣ) : R) - 1) * m = φ' (e (Multiplicative.ofAdd κ)) ∧
      m * φ (e (Multiplicative.ofAdd κ)) + z (e (Multiplicative.ofAdd κ)) =
        κ • (m * φ (e (Multiplicative.ofAdd 1)) + z (e (Multiplicative.ofAdd 1))) := by
  set f : V → R := fun v => φ' v - ((((ψ v)⁻¹ : Rˣ) : R) - 1) * m with hfdef
  have hmul : ∀ v w : V, f (v * w) = f v + (((ψ v)⁻¹ : Rˣ) : R) * f w := by
    intro v w
    simp only [f, h2, map_mul, mul_inv_rev, Units.val_mul, MonoidHom.inv_apply]
    ring
  have hf1 : f 1 = 0 := by simp [f, crossedHom_map_one_eq_zero ψ⁻¹ φ' h2]
  let H : Subgroup V :=
    { carrier := {v | f v = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [hmul, ha, hb, mul_zero, add_zero]
      one_mem' := hf1
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        have h := hmul a⁻¹ a
        rw [inv_mul_cancel, hf1, ha, mul_zero, add_zero] at h
        exact h.symm }
  have hψi : Continuous fun v : V => (((ψ v)⁻¹ : Rˣ) : R) := by simpa using as_cont_inv ψ hψ
  have hfc : Continuous f := hφ'.sub ((hψi.sub continuous_const).mul continuous_const)
  have hec : Continuous fun κ : ℤ_[p] => e (Multiplicative.ofAdd κ) := he.comp continuous_ofAdd
  have hint : ∀ k : ℤ, e (Multiplicative.ofAdd ((k : ℤ) : ℤ_[p])) = e (Multiplicative.ofAdd 1) ^ k := by
    intro k
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_one]
  have hx : e (Multiplicative.ofAdd 1) ∈ H := by
    show f _ = 0
    simp only [f, hm, sub_self]
  have hzero : ∀ κ : ℤ_[p], f (e (Multiplicative.ofAdd κ)) = 0 := by
    have := PadicInt.denseRange_intCast.equalizer (hfc.comp hec) (continuous_const (y := (0 : R)))
      (funext fun k => by
        show f (e (Multiplicative.ofAdd ((k : ℤ) : ℤ_[p]))) = 0
        rw [hint]
        exact H.zpow_mem hx k)
    exact fun κ => congrFun this κ
  refine ⟨by linear_combination -(hzero κ), ?_⟩
  have hτ : ∀ v w : V, f v = 0 → m * φ (v * w) + z (v * w) = (m * φ v + z v) + (m * φ w + z w) := by
    intro v w hv
    simp only [f] at hv
    have hU : (((ψ v)⁻¹ : Rˣ) : R) * (ψ v : R) = 1 := Units.inv_mul _
    rw [h1, hz]
    linear_combination (φ w * (ψ v : R)) * hv + (φ w * m) * hU
  let G : ℤ_[p] →+ R := AddMonoidHom.mk' (fun κ => m * φ (e (Multiplicative.ofAdd κ)) + z (e (Multiplicative.ofAdd κ)))
    (fun a b => by
      show m * φ (e (Multiplicative.ofAdd (a + b))) + z (e (Multiplicative.ofAdd (a + b))) = _
      rw [ofAdd_add, map_mul, hτ _ _ (hzero a)])
  have hGc : Continuous G := ((continuous_const.mul hφ).add hzc).comp hec
  have := PadicInt.denseRange_intCast.equalizer hGc
    (continuous_id.smul (continuous_const (y := G 1)))
    (funext fun k => by
      show G ((k : ℤ) : ℤ_[p]) = ((k : ℤ) : ℤ_[p]) • G 1
      rw [Int.cast_smul_eq_zsmul, ← map_zsmul, zsmul_one])
  exact congrFun this κ
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
