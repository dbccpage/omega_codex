import Gln.AnabelianGeometry.Foundations.MagnusExpansion.GeneratorsLinearPart

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps CharacteristicSteps GeneratingFamilyLinearPart

namespace GeneratorRaisingSteps

theorem split_lin {R Y : Type} [Ring R] [Fintype Y] (θ : R →+* R) (X : R) (M : Y → ℤ)
    (a : Y → R) : θ X - X = (θ (X - ∑ b, M b • a b) - (X - ∑ b, M b • a b)) +
      ∑ b, M b • (θ (a b) - a b) := by
  rw [map_sub, map_sum]
  simp only [map_zsmul, zsmul_sub, Finset.sum_sub_distrib]
  abel

theorem raise {p g w : ℕ} [Fact p.Prime] (hw : 1 ≤ w) {F : Type} [Group F] [TopologicalSpace F]
    (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (ab : F → (SL g → ℤ_[p])) (hc : Continuous ab) (hab : ∀ a b, ab (a * b) = ab a + ab b)
    (hx : ∀ i, ab (x i) = Pi.single i 1) (Y : Type) [Finite Y] (y : Y → F)
    (hspan : Submodule.span (ZMod p) (Set.range fun b i => PadicInt.toZMod (ab (y b) i)) = ⊤)
    (φ : MulAut F) (hφc : Continuous φ) (v : ℕ)
    (hv : ∀ b, (y b)⁻¹ * φ (y b) ∈ SurfaceMagnusStep p g w x (w + v))
    (m : ℕ) (hm : w ≤ m) (f : F) (hf : f ∈ SurfaceMagnusStep p g w x m) :
    f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + v) := by
  have := hF.prop.grp
  have := Fintype.ofFinite Y
  obtain ⟨Φ, hΦ⟩ := exists_good p hw x hF (m + v)
  have hθa : ∀ b, theta p hw x hF (m + v) Φ hΦ φ
        (((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1) -
      (((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1) ∈
        J p g w (m + v) (w + v) := fun b => by
    have h1 := mem_J p hw x hF (by omega : w + v ≤ m + v) Φ hΦ _ (hv b)
    have e : theta p hw x hF (m + v) Φ hΦ φ
        (((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1) -
      (((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1) =
        ((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) *
          (((Φ ((y b)⁻¹ * φ (y b)) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1) := by
      rw [map_sub, map_one, theta_comp p hw x hF (m + v) Φ hΦ φ hφc, map_mul, map_inv,
        Units.val_mul, mul_sub, ← mul_assoc, Units.mul_inv, one_mul, mul_one]
      abel
    rw [e]; exact mul_left_mem _ h1
  have hT : ∀ i, theta p hw x hF (m + v) Φ hΦ φ (SurfaceWordRing.mk p g w (m + v) (FreeAlgebra.ι ℤ i)) ∈
      J p g w (m + v) w := fun i => by
    rw [theta_X]; exact cc_mem p x hF (m + v) Φ hΦ φ i
  have hind : ∀ t, t ≤ v → ∀ i,
      theta p hw x hF (m + v) Φ hΦ φ (SurfaceWordRing.mk p g w (m + v) (FreeAlgebra.ι ℤ i)) -
        SurfaceWordRing.mk p g w (m + v) (FreeAlgebra.ι ℤ i) ∈ J p g w (m + v) (w + t) := by
    intro t
    induction t with
    | zero => intro _ i; rw [Nat.add_zero]; exact sub_mem (hT i) (X_mem p g w _ i)
    | succ t ih =>
      intro ht i
      obtain ⟨M, hM⟩ := lin hw x hF ab hc hab hx y hspan (by omega : w + 1 ≤ m + v) Φ hΦ i
      have hr := LetterRaisingWeights.shift (theta p hw x hF (m + v) Φ hΦ φ) t hT (ih (by omega)) (w + 1) _ hM
      have e : theta p hw x hF (m + v) Φ hΦ φ (SurfaceWordRing.mk p g w (m + v) (FreeAlgebra.ι ℤ i)) -
          SurfaceWordRing.mk p g w (m + v) (FreeAlgebra.ι ℤ i) =
        (theta p hw x hF (m + v) Φ hΦ φ (SurfaceWordRing.mk p g w (m + v) (FreeAlgebra.ι ℤ i) -
            ∑ b, M b • (((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1)) -
          (SurfaceWordRing.mk p g w (m + v) (FreeAlgebra.ι ℤ i) -
            ∑ b, M b • (((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1))) +
        ∑ b, M b • (theta p hw x hF (m + v) Φ hΦ φ
            (((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1) -
          (((Φ (y b) : (SurfaceWordRing p g w (m + v))ˣ) : SurfaceWordRing p g w (m + v)) - 1)) := by
        exact split_lin _ _ _ _
      rw [e]
      refine add_mem (anti (le_of_eq (by omega)) hr) (AddSubgroup.sum_mem _ fun b _ =>
        AddSubgroup.zsmul_mem _ (anti (by omega) (hθa b)) _)
  have hu := mem_J p hw x hF (by omega : m ≤ m + v) Φ hΦ f hf
  have hs := LetterRaisingWeights.shift (theta p hw x hF (m + v) Φ hΦ φ) v hT (hind v le_rfl) m _ hu
  have h0 := eq_zero (le_refl _) hs
  rw [map_sub, map_one, theta_comp p hw x hF (m + v) Φ hΦ φ hφc, sub_sub_sub_cancel_right,
    sub_eq_zero] at h0
  rw [step_eq p x hF (m + v) Φ hΦ, MonoidHom.mem_ker]
  apply Units.ext
  rw [map_mul, map_inv, Units.val_mul, h0, Units.inv_mul, Units.val_one]

end GeneratorRaisingSteps

end MagnusFiltration
end PadicSections
