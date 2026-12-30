import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Eigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelEigensections


namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}
variable (D : PDcAtEveryPrime p h R)

def eigensectionSubmoduleAtEveryPrime (n : ℕ) (y : D.K) (c : Prop) : Submodule (TT D.K (D.ρ n)) (Fin R → IteratedPowerSeries D.K) where
  carrier := {w | (∀ r, w r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧ IsThetaEigenvector D.T y w ∧ (c → D.d w = 0)}
  zero_mem' := ⟨fun _ => zero_mem _, fr_eig_zero, fun _ => fr_d_zero⟩
  add_mem' := fun {v w} hv hw => ⟨fun r => add_mem (hv.1 r) (hw.1 r), fr_eig_add hv.2.1 hw.2.1, fun hc => by
    have h1 := hv.2.2 hc; have h2 := hw.2.2 hc
    unfold PDcAtEveryPrime.d at h1 h2 ⊢
    rw [fr_d_add, h1, h2, add_zero]⟩
  smul_mem' := fun f w hw => by
    have e : f • w = (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K) • w := by
      ext1 r; exact PowerSeries.smul_eq_C_mul _ _
    rw [e]
    refine ⟨fun r => mul_mem (fr_C_A_atEveryPrime D.toPBAtEveryPrime f) (hw.1 r), fr_eig_C hw.2.1 _, fun hc => ?_⟩
    have h1 := hw.2.2 hc
    unfold PDcAtEveryPrime.d at h1 ⊢
    rw [fr_d_smul, h1, mul_zero]

theorem TT_smul_eq_C_smul_atEveryPrime {n : ℕ} (f : TT D.K (D.ρ n)) (w : Fin R → IteratedPowerSeries D.K) :
    f • w = (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K) • w := by
  ext1 r; exact PowerSeries.smul_eq_C_mul _ _

theorem mem_eigensections_iff_atEveryPrime {n : ℕ} {y : D.K} {c : Prop} {w : Fin R → IteratedPowerSeries D.K} : w ∈ eigensectionSubmoduleAtEveryPrime D n y c ↔
    (∀ r, w r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧ IsThetaEigenvector D.T y w ∧ (c → D.d w = 0) := Iff.rfl

theorem hor_iff_mem_eigensections_atEveryPrime {n : ℕ} {w : Fin R → IteratedPowerSeries D.K} : D.IsHorizontalCycle n ⊤ w ↔ w ∈ eigensectionSubmoduleAtEveryPrime D n D.x True := by
  simp only [PDcAtEveryPrime.IsHorizontalCycle, mem_eigensections_iff_atEveryPrime, fr_mem_atEveryPrime, forall_true_left]

theorem mem_eigensections_of_C_smul_mem_atEveryPrime {n : ℕ} {y : D.K} {c : Prop} {w : Fin R → IteratedPowerSeries D.K} {f : PowerSeries D.K} (hf : f ≠ 0)
    (hA : ∀ r, w r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) (hw : (PowerSeries.C f : IteratedPowerSeries D.K) • w ∈ eigensectionSubmoduleAtEveryPrime D n y c) : w ∈ eigensectionSubmoduleAtEveryPrime D n y c := by
  refine ⟨hA, fr_eig_div hf hw.2.1, fun hc => ?_⟩
  have h1 := hw.2.2 hc
  unfold PDcAtEveryPrime.d at h1 ⊢
  rw [fr_d_smul] at h1
  exact (mul_eq_zero.1 h1).resolve_left ((map_ne_zero_iff _ PowerSeries.C_injective).2 hf)

theorem d_mem_frA_atEveryPrime {n : ℕ} {w : Fin R → IteratedPowerSeries D.K} (hw : ∀ r, w r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) : D.d w ∈ frAAtEveryPrime D.toPBAtEveryPrime n := by
  unfold PDcAtEveryPrime.d dP
  exact sum_mem fun r _ => mul_mem (hw r) (sub_mem ((fr_mem_atEveryPrime _ _ _).2 (D.bracket_mem_levelRing n ⊤ (D.δ r))) (one_mem _))

theorem Ep_d_of_eigP_atEveryPrime {y : D.K} {w : Fin R → IteratedPowerSeries D.K} (hw : IsThetaEigenvector D.T y w) :
    PlaneEulerOperator (D.d w) = (1 + kC y * PowerSeries.X) * D.d w := by
  unfold PDcAtEveryPrime.d
  rw [← D.dTh, fr_eig_Th hw, fr_d_smul]

theorem bP_mem_frA_atEveryPrime {n : ℕ} {v w : Fin R → IteratedPowerSeries D.K} (hv : ∀ r, v r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) (hw : ∀ r, w r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) :
    bP D.Bm v w ∈ frAAtEveryPrime D.toPBAtEveryPrime n := by
  unfold bP Matrix.mulVec dotProduct
  exact sum_mem fun r _ => mul_mem (hv r) (sum_mem fun r' _ => mul_mem (fr_F_A_atEveryPrime _ (D.B_A n r r').1) (planeInvolution_mem_levelRing_atEveryPrime _ (hw r')))

theorem Ep_bP_of_mem_eigensections_atEveryPrime {n : ℕ} {y y' : D.K} {v w : Fin R → IteratedPowerSeries D.K} (hv : v ∈ eigensectionSubmoduleAtEveryPrime D n y True) (hw : w ∈ eigensectionSubmoduleAtEveryPrime D n y' True) :
    PlaneEulerOperator (bP D.Bm v w) = (1 + kC (y - y') * PowerSeries.X) * bP D.Bm v w := by
  have h1 := D.D1 v w (hv.2.2 trivial) (hw.2.2 trivial)
  have h2 := fr_b_left (Bm := D.Bm) {()} (fun _ => 1 + kC y * PowerSeries.X) (fun _ => v) w
  simp only [Finset.sum_singleton] at h2
  have h3 : io2 (1 + kC y' * PowerSeries.X) = 1 - kC y' * PowerSeries.X := by
    have h4 : ∀ (A : Type) [CommRing A] (a : A), PowerSeries.rescale (-1 : A) (PowerSeries.C a) = PowerSeries.C a := by
      intro A _ a; ext i; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with hi <;> simp [*]
    simp [io2, kC, h4, sub_eq_add_neg]
  rw [fr_eig_Th hv.2.1, fr_eig_Th hw.2.1, h2, fr_b_smul, h3] at h1
  rw [map_sub]; linear_combination h1

theorem dd_res0_eq_res0_d_atEveryPrime (w : Fin R → IteratedPowerSeries D.K) : dd D.β D.δ (fun r => restrictYZero (w r)) = restrictYZero (D.d w) := by
  simp [dd, PDcAtEveryPrime.d, dP, restrictYZero_planeExp]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
