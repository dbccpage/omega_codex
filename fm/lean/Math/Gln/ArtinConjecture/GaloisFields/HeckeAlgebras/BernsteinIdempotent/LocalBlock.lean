import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinIdempotent.LatticeBoundedness
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinLocalCosetScaling
open DworkFamily.St (Ql)

theorem bernLocW_of (H : ArtinGalois.Fam.BernIdemW) : ArtinGalois.Fam.BernLocW := by
  unfold ArtinGalois.Fam.BernLocW
  intro B D c W0 hOK w hw φ0 hφ0 ht hi
  obtain ⟨e0, R0, hE, hbi, hR0, uR0, hconv, hspec⟩ := H B D c hOK w hw φ0 hφ0 ht hi
  have u1 : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ Ucg (D := D) w := ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup
  have e0R : ∀ g u, u ∈ Ucg (D := D) w → e0 (g * u) = e0 g := fun g u hu => by
    simpa using hbi g 1 u u1 hu
  have e0L : ∀ g u, u ∈ Ucg (D := D) w → e0 (u * g) = e0 g := fun g u hu => by
    simpa using hbi g u 1 hu u1
  obtain ⟨m1, hm1⟩ := exists_pow_int R0 e0
  obtain ⟨m2, hm2⟩ := coset_scale c W0 w hw R0
  have hmem : ∀ y, (B.p : Ql B.p) ^ m1 * e0 y ∈ Oof B c.Ep := by
    intro y
    have hv : Valued.v ((B.p : Ql B.p) ^ m1 * e0 y) ≤ 1 := by
      by_cases h0 : e0 y = 0
      · rw [h0, mul_zero, map_zero]; exact zero_le_one
      · obtain ⟨x, ⟨hx, hxy⟩, -⟩ := uR0 y h0
        have : e0 y = e0 x := by
          calc e0 y = e0 (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
            _ = e0 x := e0R _ _ hxy
        rw [this]; exact hm1 x hx
    refine ⟨?_, ?_⟩
    · show _ ∈ c.Ep
      exact mul_mem (pow_mem (natCast_mem _ B.p) m1) (hE y)
    · exact (Valuation.mem_valuationSubring_iff _ _).2 hv
  let e1 : GL (Fin D.N) (w.adicCompletion D.K) → c.O := fun y => ⟨_, hmem y⟩
  let e : GL (Fin D.N) (w.adicCompletion D.K) → c.O := fun y => e1 y * (B.p : c.O) ^ m2
  have hev : ∀ y, ((e y : c.O) : Ql B.p) = (B.p : Ql B.p) ^ (m1 + m2) * e0 y := fun y => by
    show ((e1 y * (B.p : c.O) ^ m2 : c.O) : Ql B.p) = _
    push_cast
    show (B.p : Ql B.p) ^ m1 * e0 y * (B.p : Ql B.p) ^ m2 = _
    ring
  have hpm : (B.p : Ql B.p) ^ (m1 + m2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : B.p.Prime).ne_zero)
  have hne : ∀ y, e y ≠ 0 ↔ e0 y ≠ 0 := by
    intro y
    rw [not_iff_not, ← Subtype.coe_inj, hev]
    simp [hpm]
  have eR : ∀ g u, u ∈ Ucg (D := D) w → e (g * u) = e g := fun g u hu =>
    Subtype.ext (by rw [hev, hev, e0R _ _ hu])
  have eL : ∀ g u, u ∈ Ucg (D := D) w → e (u * g) = e g := fun g u hu =>
    Subtype.ext (by rw [hev, hev, e0L _ _ hu])
  have uinv : ∀ a, a ∈ Ucg (D := D) w → a⁻¹ ∈ Ucg (D := D) w := fun a ha => ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ ha
  have hR0' : ∀ x ∈ R0, e x ≠ 0 := fun x hx => (hne x).2 (hR0 x hx)
  have uR0' : ∀ y, e y ≠ 0 → ∃! x, x ∈ R0 ∧ x⁻¹ * y ∈ Ucg (D := D) w := fun y hy => uR0 y ((hne y).1 hy)
  refine ⟨e, m1 + m2, ?_, ⟨R0, hR0', uR0'⟩, ?_, ?_⟩
  · intro g u u' hu hu'
    exact Subtype.ext (by rw [hev, hev, hbi g u u' hu hu'])
  · intro R hR uR
    refine ⟨?_, ?_⟩
    · intro y
      rw [sum_reps (Ucg (D := D) w) uinv (fun y => e y ≠ 0) (fun x => e x * e (x⁻¹ * y)) ?_ R R0 hR hR0' uR uR0']
      · apply Subtype.ext
        push_cast
        simp only [hev]
        rw [← hconv y, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      · intro x u hu
        rw [eR _ _ hu, _root_.mul_inv_rev, mul_assoc u⁻¹ x⁻¹ y, eL _ _ (uinv u hu)]
    · intro φ hφ σ hσ v hv
      have hfix : ∀ u ∈ Ucg (D := D) w, σ.π u v = v := by
        intro u hu
        have h := (Submodule.mem_iInf _).1 hv u
        have h2 := (Submodule.mem_iInf _).1 h hu
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
        simpa using h2
      rw [sum_reps (Ucg (D := D) w) uinv (fun y => e y ≠ 0)
        (fun x => B.iC ((e x : c.O) : Ql B.p) • σ.π x v) ?_ R R0 hR hR0' uR uR0']
      · simp only [hev, map_mul, mul_smul]
        rw [← Finset.smul_sum, hspec φ hφ σ hσ v hv]
        split_ifs <;> simp
      · intro x u hu
        simp only [eR _ _ hu, map_mul, Module.End.mul_apply, hfix u hu]
  · intro g hout hin v hv
    by_cases he : e (atW D w g) = 0
    · rw [he]
      simp only [ZeroMemClass.coe_zero, zero_smul]
      exact (DescendedBasicLattice c W0).zero_mem
    · obtain ⟨x, hx, -⟩ := uR0' _ he
      have h := (DescendedBasicLattice c W0).smul_mem (e1 (atW D w g)) (hm2 g hout hin ⟨x, hx.1, hx.2⟩ v hv)
      rw [smul_smul] at h
      rw [LinearMap.smul_apply]
      exact h

end ArtinGaloisProofs.BernsteinLocalCosetScaling

theorem ArtinGalois.Fam.bernsteinLocalOfIdempotent_holds : ArtinGalois.Fam.BernsteinLocalOfIdempotent := by
  unfold ArtinGalois.Fam.BernsteinLocalOfIdempotent
  exact ArtinGaloisProofs.BernsteinLocalCosetScaling.bernLocW_of
