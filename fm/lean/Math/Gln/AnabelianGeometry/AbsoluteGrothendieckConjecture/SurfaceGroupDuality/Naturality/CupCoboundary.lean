import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.CupDegree

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_continuous_cup_primitive {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] {g n : ℕ} (s : Gen g n → V) (hP : ProP p V) (hs : Pres p s)
    (hn : 0 < n) (hS : Sec_Cut p) {R : Type} [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R]
    (hR : IsCoef p R) (ψ : V →* Rˣ) (hψ : Continuous fun v : V => (ψ v : R)) (φ φ' : V → R)
    (hφ : IsCoc ψ φ) (hφ' : IsCoc ψ⁻¹ φ') :
    ∃ z : V → R, Continuous z ∧ ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w := by
  have hTR := hR.2.1
  have h1 := hφ.2
  have h2 := hφ'.2
  have hrule : ∀ (ζ : Gen g n → R) (v w : FreeGroup (Gen g n)),
      (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), ζ j⟩ : TwistedHeisenbergMatrix R)) (v * w)).z =
        (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), ζ j⟩ : TwistedHeisenbergMatrix R)) v).z +
        (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), ζ j⟩ : TwistedHeisenbergMatrix R)) w).z +
        φ' (FreeGroup.lift s v) * ψ (FreeGroup.lift s v) * φ (FreeGroup.lift s w) := by
    intro ζ v w
    rw [map_mul, TwistedHeisenbergMatrix.mul_def]
    have hv := freeGroup_lift_heisenberg_entries ψ φ φ' h1 h2 s ζ v
    have hw := freeGroup_lift_heisenberg_entries ψ φ φ' h1 h2 s ζ w
    simp only
    rw [hv.1, hv.2.2, hw.2.1]
  set A := (ev (ψ ∘ s) (φ ∘ s) (φ' ∘ s)).z with hA
  set ζ : Gen g n → R := Pi.single (gx (⟨0, hn⟩ : Fin n)) (-A) with hζ
  have key := sub_freeGroup_surfaceRelator_eq_sum_cusps
    (fun w => (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), ζ j⟩ : TwistedHeisenbergMatrix R)) w).z)
    (fun w => (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), (0 : Gen g n → R) j⟩ : TwistedHeisenbergMatrix R)) w).z)
    (fun v w => φ' (FreeGroup.lift s v) * ψ (FreeGroup.lift s v) * φ (FreeGroup.lift s w))
    (hrule ζ) (hrule 0)
  have e2 : (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), (0 : Gen g n → R) j⟩ : TwistedHeisenbergMatrix R))
      (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j)).z = A := by
    rw [map_surfaceRelator₅]
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
    rfl
  have hsum : ∑ c : Fin n, ζ (gx c) = -A := by
    simp [hζ, Pi.single_apply]
  simp only [Pi.zero_apply] at e2
  simp only [FreeGroup.lift_apply_of, Pi.zero_apply, sub_zero, hsum] at key
  obtain ⟨z, hzc, hz, -⟩ := hS V g n s hP hs R hR 1 (by simpa using continuous_const)
    (fun v w => φ' v * ψ v * φ w)
    (((hφ'.1.comp continuous_fst).mul (hψ.comp continuous_fst)).mul (hφ.1.comp continuous_snd))
    (by simp [crossedHom_map_one_eq_zero ψ φ h1])
    (fun v w x => by
      have hU : (((ψ v)⁻¹ : Rˣ) : R) * (ψ v : R) = 1 := Units.inv_mul _
      simp only [MonoidHom.one_apply, Units.val_one, one_mul, h1, h2, map_mul, Units.val_mul,
        MonoidHom.inv_apply]
      linear_combination (φ' w * (ψ w : R) * φ x) * hU)
    (fun w => (FreeGroup.lift (fun j => (⟨ψ (s j), φ (s j), φ' (s j), ζ j⟩ : TwistedHeisenbergMatrix R)) w).z)
    (fun v w => by
      simp only [MonoidHom.one_apply, Units.val_one, one_mul]
      exact hrule ζ v w)
    (by linear_combination key + e2)
  exact ⟨z, hzc, fun v w => by simpa using hz v w⟩
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
