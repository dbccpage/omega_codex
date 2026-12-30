import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.CoordinateBoundsKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.ValueGroup

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

open Polynomial

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [IsAlgClosed L] [CharZero L]

theorem exists_finiteDimensional_intermediateField_mem_iff (Ph0 H' : Subfield L) (Hgen : Finset L) (hHgen : ∀ x ∈ Hgen, IsAlgebraic Ph0 x)
    (hH' : H' = Subfield.closure ((Ph0 : Set L) ∪ (Hgen : Set L))) :
    ∃ H'I : IntermediateField Ph0 L, FiniteDimensional Ph0 H'I ∧ ∀ z, z ∈ H'I ↔ z ∈ H' := by
  refine ⟨IntermediateField.adjoin Ph0 (Hgen : Set L), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun x hx => (hHgen x hx).isIntegral)
  · intro z
    have h1 := IntermediateField.adjoin_toSubfield Ph0 (Hgen : Set L)
    have h2 : Set.range (algebraMap Ph0 L) = (Ph0 : Set L) := by
      ext w; constructor
      · rintro ⟨u, rfl⟩; exact u.2
      · intro hw; exact ⟨⟨w, hw⟩, rfl⟩
    rw [h2, ← hH'] at h1
    rw [← h1]
    rfl

theorem norm_functional_sum_le (p : ℕ) (K' Ph0 H' : Subfield L) (r : ℕ) (y : Fin r → L) (Hgen : Finset L)
    (hp : p.Prime) (hnp : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (hdisc : ∃ π ∈ K', 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ K', x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (htot : ∀ E : IntermediateField K' L, FiniteDimensional K' E →
      ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ K', ‖π‖ = ‖vp‖ ^ Module.finrank K' E) ∧
        (∀ x ∈ K', x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank K' E : ℤ) * k)) ∧
        (∀ z ∈ E, ∃ a : Fin (Module.finrank K' E) → L, (∀ i, a i ∈ K') ∧
          z = ∑ i, a i * vp ^ (i : ℕ)))
    (hy0 : ∀ i, y i ≠ 0)
    (hyi : ∀ n : Fin r → ℤ, (∀ i, ‖y i‖ = 1 → n i = 0) →
      (∃ q : ℚ, ∏ i, ‖y i‖ ^ n i = (p : ℝ) ^ (q : ℝ)) → n = 0)
    (hmono : ∀ P : MvPolynomial (Fin r) L, (∀ I, P.coeff I ∈ K') →
      ‖MvPolynomial.eval y P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i))
    (hPc : IsClosed (Ph0 : Set L))
    (hPgen : Subfield.closure ((K' : Set L) ∪ Set.range y) ≤ Ph0)
    (hPd : ∀ x ∈ Ph0, ∀ ε : ℝ, 0 < ε →
      ∃ z ∈ Subfield.closure ((K' : Set L) ∪ Set.range y), ‖x - z‖ < ε)
    (hHgen : ∀ x ∈ Hgen, IsAlgebraic Ph0 x)
    (hH' : H' = Subfield.closure ((Ph0 : Set L) ∪ (Hgen : Set L)))
    (hreg : ∀ x ∈ H', IsAlgebraic K' x → x ∈ K') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ι : Type) [Fintype ι] (h κ : ι → L), (∀ k, h k ∈ H') →
      (∀ k, IsAlgebraic K' (κ k)) → ∀ (l : L → L) (M : ℝ), 0 ≤ M →
      (∀ z w, l (z + w) = l z + l w) → (∀ c ∈ K', ∀ z, l (c * z) = c * l z) →
      (∀ z, ‖l z‖ ≤ M * ‖z‖) →
      ‖∑ k, l (h k) * κ k‖ ≤ M * B * ‖∑ k, h k * κ k‖ := by
  classical
  obtain ⟨π, hπK, hπ0, hπ1, hπv⟩ := hdisc
  have hKP : K' ≤ Ph0 := fun z hz => hPgen (Subfield.subset_closure (Or.inl hz))
  have hnt : ∃ x ∈ Ph0, 1 < ‖x‖ := ⟨π⁻¹, hKP (K'.inv_mem hπK), by
    rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨hπ0, hπ1⟩⟩
  obtain ⟨H'I, hfin, hmem⟩ := exists_finiteDimensional_intermediateField_mem_iff Ph0 H' Hgen hHgen hH'
  haveI := hfin
  have hreg' : ∀ x ∈ H'I, IsAlgebraic K' x → x ∈ K' := fun x hx => hreg x ((hmem x).mp hx)
  obtain ⟨B, hB0, hB⟩ := norm_coord_mul_le_uniform_key K' Ph0 hKP hPc hnt H'I hreg'
  have hval := val_ph0 (K' := K') (Ph0 := Ph0) hy0 hmono hPd
  refine ⟨B, hB0, ?_⟩
  intro ι _ h κ hh hκ l M hM hadd hsm hlb
  set E := IntermediateField.adjoin K' (Set.range κ) with hE
  haveI hEfin : FiniteDimensional K' E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨k, rfl⟩; exact (hκ k).isIntegral)
  obtain ⟨vp, hvpE, hvp0, hvp1, -, hKv, hspan⟩ := htot E hEfin
  set e := Module.finrank K' E with he
  have hint : IsIntegral K' vp := (IsIntegral.of_finite K' (⟨vp, hvpE⟩ : E)).map E.val
  have hindK : ∀ a : Fin e → L, (∀ i, a i ∈ K') → ∑ i, a i * vp ^ (i : ℕ) = 0 → ∀ i, a i = 0 := by
    intro a ha hsum
    set v : Fin e → E := fun i => ⟨vp ^ (i : ℕ), pow_mem hvpE _⟩ with hv
    have hsp : ⊤ ≤ Submodule.span K' (Set.range v) := by
      rintro z -
      obtain ⟨b, hb, hzb⟩ := hspan z z.2
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => ⟨b i, hb i⟩, Subtype.ext ?_⟩
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, hv]
      rw [hzb]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Algebra.smul_def]; rfl
    have hli : LinearIndependent K' v :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hsp (by simp [he])
    rw [Fintype.linearIndependent_iff] at hli
    intro i
    have := hli (fun i => ⟨a i, ha i⟩) (by
      apply Subtype.ext
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, IntermediateField.coe_zero, hv]
      rw [← hsum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Algebra.smul_def]; rfl) i
    exact congrArg Subtype.val this
  have hrel : ∃ a : Fin e → L, (∀ i, a i ∈ K') ∧ vp ^ e = ∑ i, a i * vp ^ (i : ℕ) :=
    hspan _ (pow_mem hvpE _)
  have hdist := normsDistinctModValueGroup_pow p hp hnp hyi hval e vp hvp0 hvp1 hKv
  have hκE : ∀ k, κ k ∈ E := fun k => IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩
  choose a ha hκa using fun k => hspan (κ k) (hκE k)
  set Hf : Fin e → L := fun i => ∑ k, a k i * h k with hHf
  have hPH : Ph0 ≤ H' := fun z hz => by rw [hH']; exact Subfield.subset_closure (Or.inl hz)
  have hKH : K' ≤ H' := hKP.trans hPH
  have hHfH : ∀ i, Hf i ∈ H'I := fun i =>
    (hmem _).mpr (H'.sum_mem (fun k _ => H'.mul_mem (hKH (ha k i)) (hh k)))
  have hf : ∑ k, h k * κ k = ∑ i, Hf i * vp ^ (i : ℕ) := by
    simp_rw [hκa, Finset.mul_sum, hHf, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))
  set lA : L →+ L := AddMonoidHom.mk' l hadd with hlA
  have hlsum : ∀ (g : ι → L), l (∑ x, g x) = ∑ x, l (g x) := fun g => map_sum lA g Finset.univ
  have hlf : ∑ k, l (h k) * κ k = ∑ i, l (Hf i) * vp ^ (i : ℕ) := by
    simp_rw [hκa, Finset.mul_sum, hHf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hlsum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsm _ (ha k i)]
    ring
  rw [hlf]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg hM hB0) (norm_nonneg _))
  intro i _
  rw [norm_mul]
  calc ‖l (Hf i)‖ * ‖vp ^ (i : ℕ)‖ ≤ M * ‖Hf i‖ * ‖vp ^ (i : ℕ)‖ :=
        mul_le_mul_of_nonneg_right (hlb _) (norm_nonneg _)
    _ = M * (‖Hf i‖ * ‖vp ^ (i : ℕ)‖) := by ring
    _ ≤ M * (B * ‖∑ j, Hf j * vp ^ (j : ℕ)‖) :=
        mul_le_mul_of_nonneg_left (hB e vp hint hindK hrel hdist Hf hHfH i) hM
    _ = M * B * ‖∑ k, h k * κ k‖ := by rw [hf]; ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
