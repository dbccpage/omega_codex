import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.EigenvectorAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.Flow
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open AbsoluteGrothendieck.GaussFields.HyodoTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem x2_adj (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (K : Subfield CC) (hKc : IsClosed (K : Set CC))
    (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (S : Set CC) [Finite S]
    (hS : ∀ x ∈ S, IsIntegral K x) (z : CC)
    (hz : ∀ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) → (∀ a ∈ K, σ a = a) → (∀ a ∈ S, σ a = a) → σ z = z) :
    z ∈ Algebra.adjoin K S := by
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := ⟨(p : K)⁻¹, by
        change 1 < ‖(((p : K)⁻¹ : K) : CC)‖
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hc : ((p : K) : CC) = p := by simp
        rw [Subfield.coe_inv, hc, norm_inv, hp, inv_inv]
        exact hp1⟩ }
  have : CompleteSpace K := hKc.completeSpace_coe
  have := IntermediateField.finiteDimensional_adjoin hS
  have hc : IsClosed ((IntermediateField.adjoin K S).toSubfield : Set CC) :=
    Submodule.closed_of_finiteDimensional (𝕜 := K) (E := CC)
      (IntermediateField.adjoin K S).toSubalgebra.toSubmodule
  have hle : ∀ a ∈ K, a ∈ (IntermediateField.adjoin K S).toSubfield := fun a ha =>
    (IntermediateField.adjoin K S).algebraMap_mem ⟨a, ha⟩
  have hd : Dense {s : CC | IsAlgebraic (IntermediateField.adjoin K S).toSubfield s} := by
    refine Dense.mono ?_ (dense_iff_closure_eq.2 hdK)
    rintro s ⟨q, h0, h1, h2⟩
    exact (isAlgebraicOverSubfield_iff_isIntegral.1 ⟨q, h0, fun n => hle _ (h1 n), h2⟩).isAlgebraic
  obtain ⟨y, hy, hn⟩ := ax_lemma_of_dense_algebraic (p := p) _ hc hp hd z 0 fun σ h1 h2 => by
    rw [hz σ h1 (fun a ha => h2 a (hle a ha))
      (fun a ha => h2 a (IntermediateField.subset_adjoin K S ha)), sub_self, norm_zero]
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hn
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (hS x hx).isAlgebraic, hn]
  exact hy

theorem x2_root_ext (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (K L : Subfield CC) (hKL : K ≤ L)
    (hKc : IsClosed (K : Set CC)) (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (D : CC → CC)
    (hDL : ∀ a ∈ L, D a ∈ L) (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) (hDK : ∀ a ∈ K, D a ∈ K) (la : ℝ)
    (hla : 0 < la) (hK : ∀ a ∈ K, ‖D a‖ ≤ la * ‖a‖) (k : ℕ) (S : Set CC) [Finite S]
    (hS : ∀ r ∈ S, r ∈ L ∧ r ≠ 0 ∧ r ^ p ^ k ∈ K)
    (hfix : ∀ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) → (∀ a ∈ K, σ a = a) → (∀ a ∈ S, σ a = a) →
      ∀ z ∈ L, σ z = z) : ∀ z ∈ L, ‖D z‖ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ k * la) * ‖z‖ := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hpp.one_lt.le)
  have hq : ((p ^ k : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hpp.ne_zero)
  have hΛ : 0 < (p : ℝ) ^ k * la := by positivity
  have hI : ∀ r ∈ S, IsIntegral K r := fun r hr =>
    IsIntegral.of_pow (pow_pos hpp.pos k) (isAlgebraicOverSubfield_iff_isIntegral.1 (isAlgebraicOverSubfield_of_mem (hS r hr).2.2))
  have hA : ∀ z ∈ L, z ∈ Algebra.adjoin K S := fun z hz =>
    x2_adj hp K hKc hdK S hI z fun σ h1 h2 h3 => hfix σ h1 h2 h3 z hz
  have hK' : ∀ a ∈ K, ‖D a‖ ≤ (p : ℝ) ^ k * la * ‖a‖ := fun a ha =>
    (hK a ha).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hla.le hp1) (norm_nonneg _))
  have hE : ∀ r ∈ S, r ∈ L ∧ ∃ α ∈ K, ‖α‖ ≤ (p : ℝ) ^ k * la ∧ D r = α * r := fun r hr => by
    obtain ⟨hrL, hr0, hrK⟩ := hS r hr
    have hf0 : r ^ p ^ k ≠ 0 := pow_ne_zero _ hr0
    have hv : D r = D r / r * r := by field_simp
    have h := x2_D_pow hmul hrL hv (p ^ k)
    have hα : D r / r = D (r ^ p ^ k) / (((p ^ k : ℕ) : CC) * r ^ p ^ k) := by
      rw [h]; field_simp
    refine ⟨hrL, D r / r, ?_, ?_, hv⟩
    · rw [hα]; exact K.div_mem (hDK _ hrK) (K.mul_mem (natCast_mem K _) hrK)
    · have hn : 0 < ‖r ^ p ^ k‖ := norm_pos_iff.2 hf0
      rw [hα, norm_div, norm_mul, Nat.cast_pow, norm_pow (p : CC), hp, inv_pow,
        div_le_iff₀ (by positivity)]
      refine (hK _ hrK).trans (le_of_eq ?_)
      field_simp
  refine x2_flow p CC K L D _ hp hKL hKc hdK (fun z hz => isAlgebraicOverSubfield_iff_isIntegral.2 ?_) hDL hadd hmul hΛ ?_
    fun z hz => x2_span K L hKL D hDL hadd hmul hDK _ hΛ.le hK' S hE z (hA z hz)
  · exact (Algebra.adjoin_le (S := integralClosure K CC) hI) (hA z hz)
  · intro a ha n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hK' _ (x2_iter_mem K D hDK n a ha)).trans (mul_le_mul_of_nonneg_left ih hΛ.le)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
