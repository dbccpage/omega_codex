import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CoefficientLifting.CoordinateDivisibility
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.lift178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def LiftCoordinates {G' : Subgroup (Γ p)} {n : ℕ} {b : Fin n → Fl p} {d : Fl p}
    (hspan : ∀ x ∈ OE' G', ∃ a : Fin n → Fl p, (∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) ∧ d * x = ∑ i, a i * b i)
    (u : Fl p) (e : ℕ) (f : ℤ → Fl p) (i : Fin n) : ℤ → Fl p :=
  fun m => u * co hspan (f (m - e)) i

theorem main : ArtinGalois.CyclotomicTiltDescent.Lift178 (p := p) := by
  intro z hz hp G' hG'n hG'o n b d hd0 hdE hb hind hspan γ hγ B hBE hB a hBound
  obtain ⟨e, u, hu⟩ := ArtinGaloisProofs.fin178.exists_pow_dvd hz hd0
  have huE : u ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
    intro h hh
    have h1 : σF h (varpi z ^ e) = varpi z ^ e := by rw [map_pow, ArtinGaloisProofs.gap178k.varpi_mem_fixedFieldIntegers hz h hh]
    rw [hu, map_mul, hdE h hh] at h1
    exact mul_left_cancel₀ hd0 h1
  have hDmem : ∀ f, InD z (Hof p G') f → ∀ m, f m ∈ OE' G' := by
    intro f hf m g hg
    have h1 := congrFun (hf.2 g hg) m
    simp only [completedCircleAction, ArtinGaloisProofs.CyclotomicDescentTrace.ratio_one hz (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem (Subgroup.mem_inf.1 hg).2), one_zpow,
      Units.val_one, mul_one] at h1
    exact h1
  have hFE : ∀ f, InD z (Hof p G') f → ∀ i, IsFixedFieldSeries z (LiftCoordinates hspan u e f i) := by
    intro f hf i
    refine ⟨fun k => ?_, fun m => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).mul_mem huE (co_mem hspan _ i)⟩
    refine ((hf.1 k).image (· + (e : ℤ))).subset fun m hm => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_image] at hm ⊢
    refine ⟨m - e, fun hc => hm ?_, by ring⟩
    exact (co_dvd hspan hz hind (hDmem f hf _) hc i).mul_left _
  have hFc : ∀ f, InD z (Hof p G') f → comb b (LiftCoordinates hspan u e f) = completedCircleMulXPow z e f := by
    intro f hf; funext m
    simp only [comb, completedCircleMulXPow, LiftCoordinates]
    rw [hu, show d * u * f (m - e) = u * (d * f (m - e)) by ring, co_spec hspan (hDmem f hf _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨a + 2 * e, fun c => ⟨?_, ?_⟩⟩
  · intro f hf hδ
    have hw : ∀ j, IsFixedFieldSeries z (DeltaB z c γ B (LiftCoordinates hspan u e f) j) :=
      ArtinGaloisProofs.gap178k.eSer_deltaB_of_isZeta hz c γ hBE (hFE f hf)
    have hcomb : comb b (fun j => DeltaB z c γ B (LiftCoordinates hspan u e f) j) = completedCircleMulXPow z e (ArtinGalois.CyclotomicTiltDescent.delta z c γ f) := by
      rw [← delta_comb z c γ b B hB, hFc f hf, delta_completedCircleMulXPow]
    have hdv : ∀ j m, varpi z ^ c ∣ varpi z ^ e * DeltaB z c γ B (LiftCoordinates hspan u e f) j m := by
      intro j m
      have h1 : varpi z ^ c ∣ ∑ i, b i * DeltaB z c γ B (LiftCoordinates hspan u e f) i m := by
        have := congrFun hcomb m
        simp only [comb] at this
        rw [this, completedCircleMulXPow]
        have h3 : varpi z ^ c ∣ ArtinGalois.CyclotomicTiltDescent.delta z c γ f (m - e) := by simpa using hδ (m - e)
        exact h3.mul_left _
      have h2 := dvd_coeffs hspan hz hdE hb hind (fun i => (hw i).2 m) h1 j
      rw [hu, mul_comm d u, mul_assoc]; exact h2.mul_left _
    have hK := (hBound c).1 (fun i => completedCircleMulXPow z e (LiftCoordinates hspan u e f i))
      (fun i => ArtinGaloisProofs.gap178k.eSer_completedCircleMulXPow hz e (hFE f hf i))
      (fun j => by
        rw [deltaB_completedCircleMulXPow]; intro m; simp only [completedCircleMulXPow, Pi.zero_apply, sub_zero]; exact hdv j (m - e))
    have e2 : completedCircleMulXPow z (a + 2 * e) f = comb b (fun j => completedCircleMulXPow z a (completedCircleMulXPow z e (LiftCoordinates hspan u e f j))) := by
      rw [show a + 2 * e = a + (e + e) by ring, ← ArtinGaloisProofs.CircleCohomologyDescent.completedCircleMulXPow_completedCircleMulXPow z a (e + e),
        ← ArtinGaloisProofs.CircleCohomologyDescent.completedCircleMulXPow_completedCircleMulXPow z e e, ← hFc f hf, completedCircleMulXPow_comb z e, completedCircleMulXPow_comb z a]
    rw [e2]
    have := congruent_linearCombination b (X := fun j => completedCircleMulXPow z a (completedCircleMulXPow z e (LiftCoordinates hspan u e f j))) (Y := fun _ => 0) hK
    have h0 : comb b (fun _ : Fin n => (0 : ℤ → Fl p)) = 0 := by funext m; simp [comb]
    rwa [h0] at this
  · intro f hf
    obtain ⟨G, hG, hGc⟩ := (hBound c).2 (LiftCoordinates hspan u e f) (hFE f hf)
    refine ⟨completedCircleMulXPow z e (comb b G), ⟨ArtinGaloisProofs.gap178k.isHat_completedCircleMulXPow e (isHat_comb b fun i => (hG i).1), ?_⟩, ?_⟩
    · intro g hg
      funext m
      simp only [completedCircleAction, ArtinGaloisProofs.CyclotomicDescentTrace.ratio_one hz (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem (Subgroup.mem_inf.1 hg).2), one_zpow,
        Units.val_one, mul_one]
      have hm : completedCircleMulXPow z e (comb b G) m ∈ OE' G' := by
        simp only [completedCircleMulXPow, comb]
        exact (OE' G').mul_mem (tiltIntegerSubring_sub ((ArtinGalois.CyclotomicTiltDescent.OE (p := p)).pow_mem (ArtinGaloisProofs.gap178k.varpi_mem_fixedFieldIntegers hz) _))
          ((OE' G').sum_mem fun i _ => (OE' G').mul_mem (hb i) (tiltIntegerSubring_sub ((hG i).2 _)))
      exact hm g hg
    · rw [delta_completedCircleMulXPow, delta_comb z c γ b B hB, show a + 2 * e = e + (a + e) by ring,
        ← ArtinGaloisProofs.CircleCohomologyDescent.completedCircleMulXPow_completedCircleMulXPow z e (a + e), ← ArtinGaloisProofs.CircleCohomologyDescent.completedCircleMulXPow_completedCircleMulXPow z a e, ← hFc f hf, completedCircleMulXPow_comb z a]
      exact congH_completedCircleMulXPow e (congruent_linearCombination b hGc)

end
end ArtinGaloisProofs.lift178
