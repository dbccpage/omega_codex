import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem x2_hom {g h : ℕ} (G : GaussField₂ p g) (W : Subgroup G.De) (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P)
    (hPa : ∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ) (L : Subfield G.CC) (hle : G.FF ≤ L)
    (hjW : ∀ σ : isometricAutFixing L, (⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hle ha)⟩ : G.De) ∈ W) (i : Fin h) :
    GaussFieldAbelConverse.Hom L fun σ => P ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hle ha)⟩ i := by
  let j : isometricAutFixing L → G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hle ha)⟩
  refine ⟨fun σ τ => congrFun (hPa _ (hjW σ) _ (hjW τ)) i, fun n => ?_⟩
  obtain ⟨T, t1, t2⟩ := hP.choose_spec.2.2 n
  refine ⟨T, fun s hs => ?_, fun σ τ hst => ?_⟩
  · obtain ⟨q, q0, q1, q2⟩ := t1 s hs
    exact ⟨q, q0, fun m => hle (q1 m), q2⟩
  · have h1 := t2 (j (τ⁻¹ * σ)) (fun s hs => by
      change τ.1.symm (σ.1 s) = s
      rw [hst s hs, RingEquiv.symm_apply_apply]) i
    have h2 : j σ = j τ * j (τ⁻¹ * σ) := by
      change j σ = j (τ * (τ⁻¹ * σ))
      rw [mul_inv_cancel_left]
    change PadicInt.toZModPow n (P (j σ) i) = PadicInt.toZModPow n (P (j τ) i)
    rw [h2, hPa _ (hjW _) _ (hjW _), Pi.add_apply, map_add, add_eq_left, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact h1

omit [Fact p.Prime] in
theorem x2_roots_pow {CC : Type} [NontriviallyNormedField CC] {f : CC} {r : ℕ → CC}
    (hr : isCompatiblePowRoots p f r) (n : ℕ) : r n ^ p ^ n = f := by
  induction n with
  | zero => simpa using hr.1
  | succ n ih => rw [pow_succ', pow_mul, hr.2, ih]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
