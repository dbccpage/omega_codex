import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.SesquilinearDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.W71.EigensectionDuality₂
open AbsoluteGrothendieck.L0 PowerSeries Matrix
noncomputable section

section Ring
variable {S : Type} [CommRing S] {g n : ℕ} (u : ProPSurfaceGroupDuality.Gen g n → Sˣ)

theorem chainForm_bf_add_left (h1 h2 h' : ProPSurfaceGroupDuality.Gen g n → S) : ProPSurfaceGroupDuality.bf u (h1 + h2) h' = ProPSurfaceGroupDuality.bf u h1 h' + ProPSurfaceGroupDuality.bf u h2 h' := by
  simp [ProPSurfaceGroupDuality.bf, mulVec_add, dotProduct_add]

theorem chainForm_bf_add_right (h h1 h2 : ProPSurfaceGroupDuality.Gen g n → S) : ProPSurfaceGroupDuality.bf u h (h1 + h2) = ProPSurfaceGroupDuality.bf u h h1 + ProPSurfaceGroupDuality.bf u h h2 := by
  simp [ProPSurfaceGroupDuality.bf, add_dotProduct]

theorem chainForm_bf_smul_left (a : S) (h h' : ProPSurfaceGroupDuality.Gen g n → S) : ProPSurfaceGroupDuality.bf u (a • h) h' = a * ProPSurfaceGroupDuality.bf u h h' := by
  simp [ProPSurfaceGroupDuality.bf, mulVec_smul, dotProduct_smul]

theorem chainForm_bf_smul_right (a : S) (h h' : ProPSurfaceGroupDuality.Gen g n → S) : ProPSurfaceGroupDuality.bf u h (a • h') = a * ProPSurfaceGroupDuality.bf u h h' := by
  simp [ProPSurfaceGroupDuality.bf, smul_dotProduct]

theorem chainForm_bf_comp_eq_map {S' : Type} [CommRing S'] (θ : S →+* S') (u' : ProPSurfaceGroupDuality.Gen g n → S'ˣ)
    (hB : ProPSurfaceGroupDuality.ChainToCochainMatrix u' = (ProPSurfaceGroupDuality.ChainToCochainMatrix u).map θ) (h h' : ProPSurfaceGroupDuality.Gen g n → S) :
    ProPSurfaceGroupDuality.bf u' (θ ∘ h) (θ ∘ h') = θ (ProPSurfaceGroupDuality.bf u h h') := by
  rw [ProPSurfaceGroupDuality.bf, ProPSurfaceGroupDuality.bf, hB, RingHom.map_dotProduct]
  congr 1
  funext i
  exact (RingHom.map_mulVec θ _ _ i).symm

end Ring

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {g n R : ℕ}

def seriesSectionLift (G : Fin R → ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) (w : Fin R → PowerSeries CC) : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC :=
  fun t => ∑ i, w i * G i t

def chainImage (A : ProPSurfaceGroupDuality.Gen g n → Fin R → PowerSeries CC) (h : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) : Fin R → PowerSeries CC :=
  fun r => ∑ t, h t * A t r

variable {A : ProPSurfaceGroupDuality.Gen g n → Fin R → PowerSeries CC} {G : Fin R → ProPSurfaceGroupDuality.Gen g n → PowerSeries CC}

theorem projection_lift_eq_self (hG : ∀ i r, ∑ t, G i t * A t r = if i = r then 1 else 0) (w : Fin R → PowerSeries CC) :
    chainImage A (seriesSectionLift G w) = w := by
  funext r
  simp only [chainImage, seriesSectionLift, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hG, mul_ite, mul_one, mul_zero]
  simp

theorem seriesSectionLift_add (w w' : Fin R → PowerSeries CC) : seriesSectionLift G (w + w') = seriesSectionLift G w + seriesSectionLift G w' := by
  funext t
  simp [seriesSectionLift, add_mul, Finset.sum_add_distrib]

theorem seriesSectionLift_smul (a : PowerSeries CC) (w : Fin R → PowerSeries CC) : seriesSectionLift G (a • w) = a • seriesSectionLift G w := by
  funext t
  simp [seriesSectionLift, Finset.mul_sum, mul_assoc]

theorem chainImage_sub (h h' : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) : chainImage A (h - h') = chainImage A h - chainImage A h' := by
  funext r
  simp [chainImage, sub_mul, Finset.sum_sub_distrib]

theorem bd_dotProduct_eq_sum_chainImage (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries CC)ˣ) {d : Fin R → PowerSeries CC}
    (hd : ∀ t, (u t : PowerSeries CC) - 1 = ∑ r, A t r * d r) (h : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) :
    ProPSurfaceGroupDuality.bd u ⬝ᵥ h = ∑ r, chainImage A h r * d r := by
  simp only [dotProduct, ProPSurfaceGroupDuality.bd, hd, chainImage, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring

theorem rescale_neg_one_comp_add_smul (a b : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) (c : PowerSeries CC) :
    (rescale (-1 : CC)) ∘ (a + c • b) = (rescale (-1 : CC)) ∘ a + rescale (-1 : CC) c • ((rescale (-1 : CC)) ∘ b) := by
  funext t
  simp

theorem bd_inv_dotProduct_rescale_neg_one (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries CC)ˣ)
    (hι : ∀ t, rescale (-1 : CC) (u t : PowerSeries CC) = ((u t)⁻¹ : (PowerSeries CC)ˣ))
    (h : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC) :
    ProPSurfaceGroupDuality.bd u⁻¹ ⬝ᵥ ((rescale (-1 : CC)) ∘ h) = rescale (-1 : CC) (ProPSurfaceGroupDuality.bd u ⬝ᵥ h) := by
  simp only [dotProduct, ProPSurfaceGroupDuality.bd, map_sum, map_mul, map_sub, map_one, hι, Function.comp_apply, Pi.inv_apply]

theorem bf_eq_bf_seriesSectionLift (hF : ProPSurfaceGroupDuality.FormStatement) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries CC)ˣ) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1)
    (hι : ∀ t, rescale (-1 : CC) (u t : PowerSeries CC) = ((u t)⁻¹ : (PowerSeries CC)ˣ))
    (hrι : ProPSurfaceGroupDuality.rho u⁻¹ = (rescale (-1 : CC)) ∘ ProPSurfaceGroupDuality.rho u)
    (hK : ∀ h, chainImage A h = 0 → ∃ f : PowerSeries CC, h = f • ProPSurfaceGroupDuality.rho u)
    (hG : ∀ i r, ∑ t, G i t * A t r = if i = r then 1 else 0) {d : Fin R → PowerSeries CC}
    (hd : ∀ t, (u t : PowerSeries CC) - 1 = ∑ r, A t r * d r)
    {h h' : ProPSurfaceGroupDuality.Gen g n → PowerSeries CC} {w w' : Fin R → PowerSeries CC} (hh : chainImage A h = w)
    (hh' : chainImage A h' = w') (hw : ∑ r, w r * d r = 0) (hw' : ∑ r, w' r * d r = 0) :
    ProPSurfaceGroupDuality.bf u h ((rescale (-1 : CC)) ∘ h') = ProPSurfaceGroupDuality.bf u (seriesSectionLift G w) ((rescale (-1 : CC)) ∘ seriesSectionLift G w') := by
  obtain ⟨-, hF2, -, -, -, hF6, hF7, -⟩ := hF (PowerSeries CC) g n u hrel
  obtain ⟨f, hf⟩ := hK (h - seriesSectionLift G w) (by rw [chainImage_sub, projection_lift_eq_self hG, hh, sub_self])
  obtain ⟨f', hf'⟩ := hK (h' - seriesSectionLift G w') (by rw [chainImage_sub, projection_lift_eq_self hG, hh', sub_self])
  rw [show h = seriesSectionLift G w + f • ProPSurfaceGroupDuality.rho u from by rw [← hf]; abel,
    show h' = seriesSectionLift G w' + f' • ProPSurfaceGroupDuality.rho u from by rw [← hf']; abel, rescale_neg_one_comp_add_smul,
    chainForm_bf_add_left, chainForm_bf_smul_left, hF6, chainForm_bf_add_right, chainForm_bf_smul_right, ← hrι, hF7, hrι]
  simp only [dotProduct_add, dotProduct_smul, bd_inv_dotProduct_rescale_neg_one u hι, hF2, bd_dotProduct_eq_sum_chainImage u hd, projection_lift_eq_self hG, hw, hw', map_zero,
    smul_zero, neg_zero, mul_zero, add_zero, smul_eq_mul]

end
end AbsoluteGrothendieck.W71.EigensectionDuality₂
