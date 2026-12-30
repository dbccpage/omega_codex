import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.InducedEndomorphism
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.UnitLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.MonomialDecomposition
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.CoefficientTwist
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.IndependentColumns
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.NormalFormUniqueness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.SpanRankBound

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} (S : Sv P r)
def periodLinearForm (p : PolarIndex r) : S.Z →ₗ[ℚ_[l]] ℂ_[l] where
  toFun z := P.θ (S.V.lg p z)
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [((S.V.pe p).1 x).2.1 c, map_mul, (P.cs _).1, Algebra.smul_def]
    rfl
theorem periodLinearForm_apply (p : PolarIndex r) (z : S.Z) : periodLinearForm S p z = po (S.C.co (lg0 S z)) p := ((S.V.pe p).2 z).2.1
theorem exists_representative_near_one (z : S.Z) : ∃ w, S.C.h w = w ∧ ‖w‖ < 1 ∧ U1 (1 + w) ∧ S.at z 0 = S.C.toCe.cl (1 + w) ∧ lg0 S z = S.C.h (lo l (1 + w)) := by
  obtain ⟨w0, a, b, -, e⟩ := (mem_filtration_iff_normalForm S.C.toCe 1 zero_le_one _).1 (z.1 0).2
  have u : U1 (1 + w0) := by simpa [U1] using b
  have e' : S.at z 0 = S.C.toCe.cl (1 + w0) := e
  exact ⟨w0, a, b, u, e', by rw [lg0, e']; exact S.V.md.2.2.1 _ u⟩
theorem torsion_exists_pow_smul_level_zero_of_log_eq_zero (z : S.Z) (hz : ∀ p, P.θ (S.V.lg p z) = 0) : ∃ c : ℕ, S.at (l ^ c • z) 0 = 0 := by
  obtain ⟨w0, hh, h1, hU, e, eL⟩ := exists_representative_near_one S z
  have hLw : lg0 S z = 0 := by
    apply laurent_ext_coeff S.C.toLr
    intro j i
    simp only [map_zero, Pi.zero_apply]
    rcases le_or_gt 0 i with hi | hi
    · rw [eL]; exact ((S.C.ft _).2.2.2.mp (splitting_h_h S.C _)).1 j i hi
    · have h5 := hz (j, (-i - 1).toNat)
      rw [((S.V.pe _).2 z).2.1] at h5
      simp only [po] at h5
      have e : (-(((-i - 1).toNat : ℕ) + 1 : ℤ)) = i := by rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [e] at h5
      exact h5
  obtain ⟨-, -, L3', hLo3, hb⟩ := hN3 l S.K S.C.toCe (bundledCover_splitting_padic_condition hL3 S)
  obtain ⟨c, M, hc⟩ := hb ‖w0‖ h1
  have hg : S.at z 0 ∈ S.C.toCe.G ‖w0‖ := by
    rw [e]; exact (mem_filtration_iff_normalForm S.C.toCe _ (norm_nonneg _) _).2 ⟨w0, hh, h1, le_rfl, rfl⟩
  exact ⟨c, (bundledCover_at_nsmul_zero S _ z).trans ((hc _ hg).2 (by rw [e, hLo3 _ hU, ← eL, hLw]))⟩
def hSubOneCoordinate (ζ : S.K ≃+* S.K) (p : PolarIndex r) (x : S.K) : ℂ_[l] := po (S.C.co (S.C.h (ζ x - x))) p
variable {S} {ζ : S.K ≃+* S.K} {s : Module.End ℚ_[l] S.Z}
theorem single_eq_hSubOneCoordinate (p : PolarIndex r) (x : S.K) : PolarCombination S ζ (fun _ : Fin 1 => p) (fun _ => 1) x = hSubOneCoordinate S ζ p x := by simp [PolarCombination, hSubOneCoordinate]
theorem hSubOneCoordinate_add (p : PolarIndex r) (x y : S.K) : hSubOneCoordinate S ζ p (x + y) = hSubOneCoordinate S ζ p x + hSubOneCoordinate S ζ p y := by
  simp only [← single_eq_hSubOneCoordinate]; exact polarCombination_add S ζ _ _ x y
theorem hSubOneCoordinate_const_mul (h : AutomorphismActsOnCover S ζ s) (p : PolarIndex r) (d : ℂ_[l]) (x : S.K) : hSubOneCoordinate S ζ p (S.C.c d * x) = d * hSubOneCoordinate S ζ p x := by
  simp only [← single_eq_hSubOneCoordinate]; exact psi_const_mul S ζ _ _ h.2.2.1 d x
theorem hSubOneCoordinate_projection (h : AutomorphismActsOnCover S ζ s) (p : PolarIndex r) (x : S.K) : hSubOneCoordinate S ζ p x = hSubOneCoordinate S ζ p (S.C.h x) := by
  simp only [← single_eq_hSubOneCoordinate]; exact polarCombination_eq_projection S ζ _ _ (fun y hy => (h.1 y).2.1 hy) (fun y hy => (h.1 y).2.2 hy) x
theorem periodLinearForm_sub_self (hZt : AutomorphismActsOnCover S ζ s) (p : PolarIndex r) (z : S.Z) : periodLinearForm S p (s z - z) = hSubOneCoordinate S ζ p (lg0 S z) := by
  obtain ⟨w0, -, -, hu, hzu, eL⟩ := exists_representative_near_one S z
  have hQl := bundledCover_splitting_padic_condition hL3 S
  have hζn : ∀ x, ‖ζ x‖ ≤ ‖x‖ := fun x => (hZt.1 x).1
  have hU1ζ : U1 (ζ (1 + w0)) := by
    unfold U1 at *
    rw [show ζ (1 + w0) - 1 = ζ (1 + w0 - 1) by rw [map_sub, map_one]]
    exact lt_of_le_of_lt (hζn _) hu
  have hs0 : S.at (s z) 0 = S.C.toCe.cl (ζ (1 + w0)) := hZt.2.2.2.2 z 0 _ hu hzu
  have hG : ∀ v : S.K, U1 v → S.C.toCe.cl v ∈ S.C.toCe.G 1 := fun v hv => AddSubgroup.subset_closure ⟨v, ⟨hv, hv.le⟩, rfl⟩
  have hL := S.V.md.2.2.1
  have hlo : lo l (ζ (1 + w0)) = ζ (lo l (1 + w0)) := log_map_eq_map_log hN3 S hQl ζ.toRingHom hζn _ hu hU1ζ
  have hLd : lg0 S (s z - z) = S.C.h (ζ (lo l (1 + w0)) - lo l (1 + w0)) := by
    show S.V.L (S.at (s z) 0 - S.at z 0) = _
    rw [hs0, hzu, sub_eq_add_neg, classLog_add S.C.toCe hN1 hN3 hQl _ hL _ _ (hG _ hU1ζ) (neg_mem (hG _ hu)),
      classLog_neg S.C.toCe hN1 hN3 hQl _ hL _ (hG _ hu), hL _ hU1ζ, hL _ hu, hlo, map_sub, sub_eq_add_neg]
  rw [periodLinearForm_apply, hLd, eL, ← hSubOneCoordinate_projection hZt]
  rfl
end
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}
theorem frobenius_commute_galois_action (X : ModelInDiscsAtInfinity M τ S.C) {σ : Au l} (hσ : IsIsometryFixingField k σ) (x : S.Z) : S.V.π (S.V.g σ x) = S.V.g σ (S.V.π x) := by
  have d := (hD2 l Ω κ F b M k r S.D S.K τ S.C X).1
  refine sub_eq_zero.1 ((hC2 l f r k ρ R S.K P S.D S.C S.V _).2 (fun n => (d n).imp fun δ hδ => ⟨hδ.1, fun y hy hn => (hδ.2 y hy hn).1⟩) fun p => ?_)
  rw [map_sub, ((S.V.pe p).2 _).1, ((S.V.pe p).1 _).2.2 σ hσ, ((S.V.pe p).1 _).2.2 σ hσ, ((S.V.pe p).2 _).1, ((P.ga σ hσ).2.2.2.2 _).2.2, sub_self]
end
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} {M : GaussModel b F} (c : AbsoluteGenusZero.N.Lc τ T Λ M)
theorem mem_range_of_log_eq_zero (z : c.S.Z) (hz : ∀ p, Λ.P.θ (c.S.V.lg p z) = 0) : z ∈ LinearMap.range c.ι := by
  obtain ⟨N, hN⟩ := torsion_exists_pow_smul_level_zero_of_log_eq_zero c.S z hz
  obtain ⟨u, hu⟩ := exists_torsionBasis_of_level_zero hD2 c.X T _ hN
  obtain ⟨m, e⟩ := q3_in c hu
  have l0 : ((l : ℚ_[l]) ^ N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  refine ⟨((l : ℚ_[l]) ^ N)⁻¹ • ⟨u, m⟩, ?_⟩
  rw [map_smul, e, ← Nat.cast_smul_eq_nsmul ℚ_[l], Nat.cast_pow, smul_smul, inv_mul_cancel₀ l0, one_smul]
end
theorem exists_solution_of_rows_independent {𝕜 I : Type} [Field 𝕜] [Fintype I] (n : ℕ) (a : Fin n → I → 𝕜) (h : ∀ c : Fin n → 𝕜, (∀ i, ∑ t, c t * a t i = 0) → c = 0) (y : Fin n → 𝕜) :
    ∃ d : I → 𝕜, ∀ t, ∑ i, d i * a t i = y t := by
  have li : LinearIndependent 𝕜 a := Fintype.linearIndependent_iff.2 fun c e t => congrFun (h c fun i => by simpa using congrFun e i) t
  have r : (Matrix.of a).rank = n := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card li).trans (Fintype.card_fin n)
  have top : LinearMap.range (Matrix.of a).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; exact r)
  obtain ⟨d, e⟩ := top.ge (Submodule.mem_top (x := y))
  exact ⟨d, fun t => by rw [← e]; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
end ProPGrothendieck.ProPGrothendieckLemmas
