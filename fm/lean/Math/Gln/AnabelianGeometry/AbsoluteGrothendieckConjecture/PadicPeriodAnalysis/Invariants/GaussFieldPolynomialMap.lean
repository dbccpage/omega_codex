import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.GaussField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

abbrev polydiscGaussField : Type := GaussCompletion Cp S.e

def polyToGaussField : MvPolynomial (Fin S.g) Cp →+* polydiscGaussField S :=
  (toGaussCompletion Cp S.e).comp ((algebraMap (MvPolynomial (Fin (S.e + 1)) Cp) (MvRationalFunctionField Cp S.e)).comp
    (radiiRescale S).toRingHom)

theorem norm_polynomialMap_eq_polyradiusGaussNorm (f : MvPolynomial (Fin S.g) Cp) :
    ‖polyToGaussField S f‖ = polyradiusGaussNorm S.rad (f : MvPowerSeries (Fin S.g) Cp) := by
  have h : polyToGaussField S f = toGaussCompletion Cp S.e
      (algebraMap _ (MvRationalFunctionField Cp S.e) (radiiRescale S f) /
        algebraMap _ (MvRationalFunctionField Cp S.e) (1 : MvPolynomial (Fin (S.e + 1)) Cp)) := by
    rw [map_one, div_one]; rfl
  rw [h, norm_ι_div _ _ one_ne_zero, mvPolyGaussNorm_one, div_one, gaussNorm_sigma_eq_polyradiusGaussNorm]

theorem polyToGaussField_σinv (f : MvPolynomial (Fin S.g) Cp) :
    polyToGaussField S (radiiRescaleInv S f) = toGaussCompletion Cp S.e (algebraMap _ (MvRationalFunctionField Cp S.e) f) := by
  show toGaussCompletion Cp S.e (algebraMap _ _ (radiiRescale S (radiiRescaleInv S f))) = _
  rw [radiiRescale_σinv]

theorem isGaussFieldOfPolydisc_polynomialMap : AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.isGaussFieldOfPolydisc S.rad (polyToGaussField S) := by
  refine ⟨fun f => norm_polynomialMap_eq_polyradiusGaussNorm S f, fun x ε hε => ?_⟩
  obtain ⟨r, hr⟩ := (denseRange_ι (K := Cp) (d := S.e)).exists_dist_lt x hε
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (S.e + 1)) Cp) r
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  refine ⟨radiiRescaleInv S P, radiiRescaleInv S Q, ?_, ?_⟩
  · rw [polyToGaussField_σinv]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hQ0)
  · rw [polyToGaussField_σinv, polyToGaussField_σinv, ← map_div₀]
    rwa [dist_eq_norm] at hr

def constBoxExponent (N : ℕ) : Fin S.g →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N

theorem le_boxExponent_iff {I : Fin S.g →₀ ℕ} {N : ℕ} : I ≤ constBoxExponent S N ↔ ∀ i, I i ≤ N := by
  simp [constBoxExponent, Finsupp.le_def]

def seriesBoxTruncation (N : ℕ) (f : S.PS) : MvPolynomial (Fin S.g) Cp := MvPowerSeries.trunc' Cp (constBoxExponent S N) f

theorem coeff_sub_T (N : ℕ) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    MvPowerSeries.coeff I (f - (seriesBoxTruncation S N f : S.PS)) =
      if I ≤ constBoxExponent S N then 0 else MvPowerSeries.coeff I f := by
  rw [map_sub, MvPolynomial.coeff_coe, seriesBoxTruncation, MvPowerSeries.coeff_trunc']
  split_ifs <;> simp

theorem seriesBoxTruncation_mem (N : ℕ) (f : S.PS) :
    ((seriesBoxTruncation S N f : MvPolynomial (Fin S.g) Cp) : S.PS) ∈ polyradiusTateAlgebra Cp S.g S.rad :=
  isRestricted_rad_coe_mvPolynomial S _

theorem gauss_T_le {f : S.PS} (hf : f ∈ polyradiusTateAlgebra Cp S.g S.rad) (N : ℕ) :
    polyradiusGaussNorm S.rad ((seriesBoxTruncation S N f : MvPolynomial (Fin S.g) Cp) : S.PS) ≤ polyradiusGaussNorm S.rad f := by
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) fun I => ?_
  rw [MvPolynomial.coeff_coe, seriesBoxTruncation, MvPowerSeries.coeff_trunc']
  split_ifs
  · exact AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hf I
  · rw [norm_zero, zero_mul]; exact AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
