import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.ExponentialCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.GaussField

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

structure triangularChartInvariant (L : AddSubgroup (padicRationalSpace p S.h)) (Z : Fin S.g → S.PS) : Prop where
  coord : Coord Z
  law : ∃ F : Fin S.g → MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp, Law Z F ∧ Tri F
  sur : ∃ c : ℝ, 0 ≤ c ∧ ∀ f : S.PS, IsInUnitTateAlgebra f → isBoundedExpSum S L (c * gn f) (subst Z f)
  inn : ∀ a ∈ L, ∀ f ∈ S.PolydiscTateAlgebra ⊤, ∃ f' : S.PS, IsInUnitTateAlgebra f' ∧ gn f' ≤ S.gauss f ∧ expCharacter S a * f = subst Z f'

open AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

theorem norm_coeff_rescale_polydiscRadii (φ : S.PS) (I : Fin S.g →₀ ℕ) :
    ‖coeff I (rescale (polydiscRadii S) φ)‖ = ‖coeff I φ‖ * I.prod (S.rad · ^ ·) := by
  rw [coeff_rescale, norm_mul, mul_comm, ← norm_radiiMonomial]
  rfl

theorem Rs_rescale_polydiscRadii_iff_mem_OP (φ : S.PS) : IsInUnitTateAlgebra (rescale (polydiscRadii S) φ) ↔ φ ∈ S.PolydiscTateAlgebra ⊤ := by
  rw [isInUnitTateAlgebra_iff_tendsto]
  simp only [norm_coeff_rescale_polydiscRadii]
  exact ⟨fun h => Subring.mem_inf.2 ⟨h, fun _ => Subfield.mem_top _⟩,
    fun h => (Subring.mem_inf.1 h).1⟩

theorem gaussNorm_rescale_polydiscRadii (φ : S.PS) : gn (rescale (polydiscRadii S) φ) = S.gauss φ := by
  unfold gn W4Base.gauss gaussNorm
  simp only [norm_coeff_rescale_polydiscRadii]
  simp

def normalizedCoordinates : Fin S.g → S.PS := (fun i => (polydiscRadii S i)⁻¹) • (X : Fin S.g → S.PS)

theorem normalizedCoordinates_apply (i : Fin S.g) : normalizedCoordinates S i = C (polydiscRadii S i)⁻¹ * X i := by
  rw [normalizedCoordinates, Pi.smul_apply', smul_eq_C_mul]

theorem Z0_const (i : Fin S.g) : constantCoeff (normalizedCoordinates S i) = 0 := by
  simp [normalizedCoordinates_apply]

theorem Z0_left (f : S.PS) : rescale (polydiscRadii S) (subst (normalizedCoordinates S) f) = f := by
  rw [normalizedCoordinates, ← rescale_eq_subst, rescale_rescale]
  have : (fun i => (polydiscRadii S i)⁻¹) * polydiscRadii S = 1 := by
    funext i; exact inv_mul_cancel₀ (polydiscRadii_ne S i)
  rw [this, rescale_one]; rfl

theorem Z0_right (f : S.PS) : subst (normalizedCoordinates S) (rescale (polydiscRadii S) f) = f := by
  rw [normalizedCoordinates, ← rescale_eq_subst, rescale_rescale]
  have : (fun i => (polydiscRadii S i)⁻¹) * polydiscRadii S = 1 := by
    funext i; exact inv_mul_cancel₀ (polydiscRadii_ne S i)
  rw [mul_comm, this, rescale_one]; rfl

theorem Z0_coord : Coord (normalizedCoordinates S) := by
  classical
  refine ⟨Z0_const S, ?_⟩
  have : (Matrix.of fun i j : Fin S.g => coeff (Finsupp.single j 1) (normalizedCoordinates S i)) =
      Matrix.diagonal fun i => (polydiscRadii S i)⁻¹ := by
    ext i j
    rw [Matrix.of_apply, normalizedCoordinates_apply, coeff_C_mul, coeff_X, Matrix.diagonal_apply]
    by_cases h : i = j
    · simp [h]
    · rw [if_neg h, if_neg, mul_zero]
      intro e
      exact h (Finsupp.single_left_injective one_ne_zero e).symm
  rw [this, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (polydiscRadii_ne S i)

theorem Z0_law : Law (normalizedCoordinates S) (fun i => X (Sum.inl i) + X (Sum.inr i)) := by
  intro i
  have hb : HasSubst (both (normalizedCoordinates S)) :=
    hasSubst_of_constantCoeff_zero (both_const (Z0_const S))
  have hA : HasSubst fun i : Fin S.g =>
      (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have hL : HasSubst fun i : Fin S.g => (X (Sum.inl i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have hR : HasSubst fun i : Fin S.g => (X (Sum.inr i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) :=
    hasSubst_of_constantCoeff_zero (by simp)
  rw [subst_add hb, subst_X hb, subst_X hb]
  simp only [both, Sum.elim_inl, Sum.elim_inr, addV, inL, inR, normalizedCoordinates_apply]
  rw [subst_mul hA, subst_mul hL, subst_mul hR, subst_C, subst_X hA, subst_X hL,
    subst_X hR]
  simp only [subst_C]
  ring

theorem add_tri {g : ℕ} : Tri (fun i : Fin g =>
    (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) Cp)) := by
  intro i
  have hr : IsInUnitTateAlgebra (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) Cp) :=
    (isInUnitTateAlgebra_X _).add (isInUnitTateAlgebra_X _)
  refine ⟨hr, (hasIntegralCoeffs_iff_gaussNorm_le_one hr).2 ((gaussNorm_add_le_max₂ (isInUnitTateAlgebra_X _) (isInUnitTateAlgebra_X _)).trans (by rw [gaussNorm_X, gaussNorm_X, max_self])),
    by simp, fun I j _ _ => ?_⟩
  simp

theorem triangularChartInvariant_smallNormSubgroup : triangularChartInvariant S (smallNormSubgroup S) (normalizedCoordinates S) where
  coord := Z0_coord S
  law := ⟨_, Z0_law S, add_tri⟩
  sur := ⟨1, zero_le_one, fun f hf => by
    have h1 : subst (normalizedCoordinates S) f ∈ S.PolydiscTateAlgebra ⊤ := by rw [← Rs_rescale_polydiscRadii_iff_mem_OP, Z0_left]; exact hf
    have h2 : S.gauss (subst (normalizedCoordinates S) f) ≤ 1 * gn f := by
      rw [← gaussNorm_rescale_polydiscRadii, Z0_left, one_mul]
    have := isBoundedExpSum_expCharacter_mul (zero_mem (smallNormSubgroup S)) h1 h2
    rwa [expCharacter_zero, one_mul (subst (normalizedCoordinates S) f)] at this⟩
  inn := fun a ha f hf => by
    have he : expCharacter S a ∈ S.PolydiscTateAlgebra ⊤ := expCharacter_mem_OP S ha
    refine ⟨rescale (polydiscRadii S) (expCharacter S a * f), (Rs_rescale_polydiscRadii_iff_mem_OP S _).2 (mul_mem he hf), ?_,
      (Z0_right S _).symm⟩
    rw [gaussNorm_rescale_polydiscRadii]
    exact (gauss_mul_le₂ S he hf).trans
      (mul_le_of_le_one_left (gauss_nonneg₂ S f) (e_gauss S ha))

end

end AbsoluteGrothendieck.UltrametricPolydiscs
