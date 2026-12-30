import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.FiniteGaloisExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.KrasnerLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.SimpleExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem genOver_self_zero : GaussFieldAbelConverse.GenOver G.FF G.FF 0 X := by
  refine ⟨monic_X, fun n => ?_, by simp, fun q hq _ h0 => ?_, ?_⟩
  · rw [coeff_X]
    split_ifs
    · exact ⟨G.FF.one_mem, by rw [norm_one]⟩
    · exact ⟨G.FF.zero_mem, by rw [norm_zero]; exact zero_le_one⟩
  · rw [natDegree_X]
    by_contra hlt
    have hd : q.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd, eval_C] at h0
    exact hq (by rw [eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · refine le_antisymm (fun a ha => Subfield.subset_closure (s := (G.FF : Set G.CC) ∪ {0}) (Or.inl ha))
      (Subfield.closure_le.mpr ?_)
    rintro a (ha | ha)
    · exact ha
    · rw [Set.mem_singleton_iff.mp ha]; exact zero_mem _

variable {G} {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
include hL

theorem FF_le_extension : G.FF ≤ L := fun a ha => by
  rw [hL.2.2.2.2]
  exact Subfield.subset_closure (Or.inl ha)

theorem int_tower {t : G.CC} (ht : isAlgebraicOverSubfield L t) : isAlgebraicOverSubfield G.FF t := by
  have hx0 : IsIntegral G.FF x0 := isIntegral_of_genOver hL
  set E := IntermediateField.adjoin G.FF {x0}
  have hE : E.toSubfield = L := by rw [adjoin_simple_toSubfield_eq_closure, hL.2.2.2.2]
  haveI : FiniteDimensional G.FF E := IntermediateField.adjoin.finiteDimensional hx0
  obtain ⟨q, hq0, hqL, hqt⟩ := ht
  have hlift : q ∈ Polynomial.lifts (algebraMap E G.CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have : q.coeff n ∈ E := by
      have h := hqL n
      rw [← hE] at h
      exact h
    exact ⟨⟨q.coeff n, this⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hlift
  have hq'0 : q' ≠ 0 := by
    rintro rfl
    exact hq0 (by rw [← hq', Polynomial.map_zero])
  have halg : IsAlgebraic E t := ⟨q', hq'0, by rw [aeval_def, eval₂_eq_eval_map, hq', hqt]⟩
  have hint : IsIntegral G.FF t := isIntegral_trans (R := G.FF) (A := E) t halg.isIntegral
  exact isAlgebraicOverSubfield_iff_isIntegral.mpr hint

theorem exists_finite_galois_containing (T : Finset G.CC) (hT : finsetAlgebraicOver L T) :
    ∃ N : IntermediateField G.FF G.CC, FiniteDimensional G.FF N ∧ IsGalois G.FF N ∧
      L ≤ N.toSubfield ∧ ∀ s ∈ T, s ∈ N := by
  classical
  have hT' : finsetAlgebraicOver G.FF (insert x0 T) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact isAlgebraicOverSubfield_iff_isIntegral.mpr (isIntegral_of_genOver hL)
    · exact int_tower hL (hT s hs)
  obtain ⟨N, hfin, hgal, hN⟩ := exists_finite_galois_containing_finset₂ G.FF (insert x0 T) hT'
  refine ⟨N, hfin, hgal, ?_, fun s hs => hN s (Finset.mem_insert_of_mem hs)⟩
  rw [hL.2.2.2.2]
  refine Subfield.closure_le.mpr ?_
  rintro a (ha | ha)
  · exact N.algebraMap_mem ⟨a, ha⟩
  · rw [Set.mem_singleton_iff.mp ha]; exact hN x0 (Finset.mem_insert_self _ _)

theorem mem_of_fixed_by_isometricAutFixing₂ (N : IntermediateField G.FF G.CC) [FiniteDimensional G.FF N] (hLN : L ≤ N.toSubfield)
    (z : G.CC) (hz : ∀ σ : isometricAutFixing L, (∀ y ∈ N, σ.1 y = y) → σ.1 z = z) : z ∈ N := by
  let N0 : IntermediateField (G.ext hL).FF0 G.CC := N
  have hfd : FiniteDimensional (G.ext hL).FF0 N0 := ‹FiniteDimensional G.FF N›
  have hc : IsClosed (N : Set G.CC) := fd_closed (G.ext hL) N0
  have hd : Dense {s : G.CC | IsAlgebraic N.toSubfield s} := dense_isAlgebraic_of_gaussField_le (G.ext hL) N.toSubfield hLN
  refine mem_of_fixed_by_isometric_aut N.toSubfield hc G.norm_p hd z fun σ hσ hfix => ?_
  exact hz ⟨σ, hσ, fun a ha => hfix a (hLN ha)⟩ fun y hy => hfix y hy

theorem exists_isometricAutFixing_extending₂ (hE : GaussFieldAbelConverse.ExtensionStatement) (N : IntermediateField G.FF G.CC) [FiniteDimensional G.FF N]
    (hLN : L ≤ N.toSubfield) (τ : N ≃ₐ[G.FF] N) (hτ : ∀ (a : G.CC) (ha : a ∈ L), ((τ ⟨a, hLN ha⟩ : N) : G.CC) = a) :
    ∃ σ : isometricAutFixing L, ∀ z : N, σ.1 z = τ z := by
  let N0 : IntermediateField (G.ext (genOver_self_zero G)).FF G.CC := N
  have hfd : FiniteDimensional (G.ext (genOver_self_zero G)).FF N0 := ‹FiniteDimensional G.FF N›
  let τ0 : N0 ≃ₐ[(G.ext (genOver_self_zero G)).FF] N0 := τ
  obtain ⟨σ0, h0⟩ := exists_isometricAutFixing_extending hE (G.ext (genOver_self_zero G)) N0 τ0
  refine ⟨⟨σ0.1, σ0.2.1, fun a ha => ?_⟩, h0⟩
  exact (h0 ⟨a, hLN ha⟩).trans (hτ a ha)

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
