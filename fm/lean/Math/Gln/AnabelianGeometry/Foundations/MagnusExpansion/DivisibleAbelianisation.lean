import Gln.AnabelianGeometry.Foundations.MagnusExpansion.LinearCharacter

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps LinearLetterCharacter

namespace DivisibleAbelianizationStep

theorem hNk (p g w n k : ℕ) [Fact p.Prime] (hn : n ≤ k + w) (i : SL g) :
    ((p ^ k : ℕ) : ℤ) • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) = 0 := by
  have h := mono_mem p w n k [i]
  have e : SurfaceWordRing.mk p g w n ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord [i]) =
      ((p ^ k : ℕ) : ℤ) • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) := by
    rw [zsmul_eq_mul, map_mul, map_pow, map_natCast]; simp [freeAlgebraWord]
  rw [← e]
  exact eq_zero (by simp only [List.length_singleton, mul_one]; omega) h

theorem mem_step_of_pow_dvd_abelianization {p g w : ℕ} [Fact p.Prime] (hw : 1 ≤ w) {F : Type} [Group F]
    [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (ab : F → (SL g → ℤ_[p])) (hc : Continuous ab) (hab : ∀ a b, ab (a * b) = ab a + ab b)
    (hx : ∀ i, ab (x i) = Pi.single i 1) (k : ℕ) (hk : k ≤ w) (f : F)
    (hy : ∃ y : SL g → ℤ_[p], ab f = (p : ℤ_[p]) ^ k • y) :
    f ∈ SurfaceMagnusStep p g w x (w + k) := by
  have := hF.prop.grp
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (w + k)
  have hρ : ∀ z : ℤ_[p], z ∈ (Ideal.span {(p : ℤ_[p]) ^ k} : Ideal ℤ_[p]) →
      PadicInt.toZModPow k z = 0 :=
    fun z hz => RingHom.mem_ker.mp (by rw [PadicInt.ker_toZModPow]; exact hz)
  have hv := val_eq (p ^ k) (hNk p g w (w + k) k (by omega)) (PadicInt.toZModPow k) ab hab
    (by omega) x hF hc hx k hρ φ hφ f
  obtain ⟨y, hy⟩ := hy
  rw [step_eq p x hF _ φ hφ, MonoidHom.mem_ker]
  apply Units.ext
  rw [hv, Units.val_one, linearCharacter_eq_zero_of_residue _ _ _ _ (fun i => hρ _ (by
    rw [hy, Pi.smul_apply, smul_eq_mul]; exact Ideal.mem_span_singleton.mpr ⟨y i, rfl⟩)),
    add_zero]

end DivisibleAbelianizationStep

end MagnusFiltration
end PadicSections
