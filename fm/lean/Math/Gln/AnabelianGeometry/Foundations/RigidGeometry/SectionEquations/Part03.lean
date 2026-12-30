import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.PoleOrders
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Decomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.TopologicalNakayama
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem seriesCombinationSurjective_holds : SeriesCombinationSurjective := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq s hsk hSg
  obtain ⟨hsA0, hsB⟩ := hSg
  have hsA : s ∈ W.C.A := by simpa [hL.1] using hsA0 0
  obtain ⟨-, v, y, hvh, -, huv, -⟩ := hL
  have hbB := ((W.C.ft _).2.1).1 hsB
  have hvco := ((W.C.ft _).2.2.2).1 hvh
  have hpole : ∀ j (m : ℕ), q ≤ m → W.C.co s j (-((m : ℤ) + 1)) = 0 := by
    intro j m hm
    have hmo : ∀ (x : W.K) (e : Fin (r' + 1) → ℤ) (i : ℤ), W.C.co (x * mo W.C e) j i = W.C.co x j (i - e j) :=
      fun x e i => coeff_mul_discMonomial W.C.toLr x e j i
    set bb := s * u * mo W.C (fun _ => (n : ℤ))
    have e1 : bb * v = s * mo W.C ν * mo W.C (fun _ => (n : ℤ)) := by
      simp only [bb]; rw [← huv]; ring
    set i0 : ℤ := -((m : ℤ) + 1) + n + ν j
    have hi0 : i0 < -(G0 : ℤ) := by have := hq j; simp only [i0]; omega
    have hb0 : ∀ i < (0 : ℤ), W.C.co bb j i = 0 := by
      intro i hi
      have := congrFun hbB (j, (-i - 1).toNat)
      simp only [po, Pi.zero_apply] at this
      have e : i = -(((-i - 1).toNat : ℤ) + 1) := by omega
      rw [e]; exact this
    have hv0 : ∀ i < -(G0 : ℤ), W.C.co (v - 1) j i = 0 := by
      intro i hi
      have hp : (j, (-i - 1).toNat) ∉ S'.D.Γ := fun h => by have := hG _ h; simp only at this; omega
      have := hvco.2 _ hp
      simp only [po] at this
      have e : i = -(((-i - 1).toNat : ℤ) + 1) := by omega
      rw [e]; exact this
    have hbv : W.C.co (bb * (v - 1)) j i0 = 0 := by
      have hs := W.C.mu bb (v - 1) j i0
      have hz : (fun k => W.C.co bb j k * W.C.co (v - 1) j (i0 - k)) = fun _ => 0 := by
        funext k
        by_cases hk : k < 0
        · rw [hb0 k hk, zero_mul]
        · rw [hv0 (i0 - k) (by omega), mul_zero]
      rw [hz] at hs
      exact hs.unique hasSum_zero
    have e2 : W.C.co (bb * v) j i0 = W.C.co bb j i0 + W.C.co (bb * (v - 1)) j i0 := by
      rw [show bb * v = bb + bb * (v - 1) by ring, map_add, Pi.add_apply, Pi.add_apply]
    rw [hbv, add_zero, hb0 i0 (by omega), e1, hmo, hmo] at e2
    have e3 : i0 - (n : ℤ) - ν j = -((m : ℤ) + 1) := by simp only [i0]; ring
    rw [e3] at e2
    exact e2
  refine ⟨fun o => o.elim (W.C.co s 0 0) (fun e => W.C.co s e.1.1 (-(((e.1.2 : ℕ) : ℤ) + 1))), fun o => ?_, ?_⟩
  · cases o with
    | none => exact fun j' n' => hsk 0 0 j' n'
    | some e => exact fun j' n' => hsk _ _ j' n'
  apply laurent_ext_coeff W.C.toLr
  intro j n'
  unfold SeriesGeneratorCombination
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, Fintype.sum_option]
  dsimp only [Option.elim]
  rw [coeff_const_mul_section W.C.toLr, Finset.sum_congr rfl fun i _ => coeff_const_mul_section W.C.toLr _ _ j n']
  rw [W.ok.2 _ j n', Finset.sum_congr rfl fun i _ => by rw [W.ok.2 _ j n'], coeff_expansion_poleGenerator_none]
  simp only [coeff_expansion_poleGenerator_some]
  have hs := ((W.C.ft s).1.mp hsA) j n'
  rw [W.ok.1] at hs
  have h2 : HasSum (fun p => po (W.C.co s) p * (S.C.c.comp (IntegerSubring₃ k).subtype) (S'.D.a p j n'))
      (∑ p ∈ Finset.univ.image (NonGapIndexEmbedding (S' := S') q), po (W.C.co s) p * (S.C.c.comp (IntegerSubring₃ k).subtype) (S'.D.a p j n')) := by
    apply hasSum_sum_of_ne_finset_zero
    intro p hp
    by_cases hΓ : p ∈ S'.D.Γ
    · simp [(S'.D.ec p).1 hΓ]
    · have hq' : q ≤ p.2 := by
        by_contra hlt
        apply hp
        exact Finset.mem_image.mpr ⟨⟨(p.1, ⟨p.2, by omega⟩), hΓ⟩, Finset.mem_univ _, rfl⟩
      simp only [po, hpole p.1 p.2 hq', zero_mul]
  rw [Finset.sum_image (fun e _ e' _ h => nonGapIndexEmbedding_inj q h)] at h2
  have h3 := hs.unique h2
  simp only [NonGapIndexEmbedding, po, RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype] at h3
  rw [sub_eq_iff_eq_add] at h3
  rw [h3]
  split_ifs with hn
  · subst hn; simp only [map_one, mul_one]; ring
  · simp only [map_zero, mul_zero, zero_add, add_zero]

theorem combinationCoeffsLinearForms_holds (hL1 : L1) (hL3 : L3) : CombinationCoeffsLinearForms := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq j' i
  have hcS := fun s => (hL3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C).2.1 s 1
  obtain ⟨-, v, y, -, -, -, -, -, hco⟩ := hL
  have huT : ∀ j n, W.C.co u j n ∈ T := fun j n => (hco j n).1
  have hPk : ∀ s ∈ k.1, S.C.c s ∈ RationalSeriesSubring₂ S := fun s hs j n => by
    rw [S.C.cs]; split_ifs
    · exact hs
    · exact (CoeffFieldSubring k).zero_mem
  have hPc : IsClosed (RationalSeriesSubring₂ S : Set S.K) := isClosed_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)
  have hUc : IsClosed (U : Set S.K) := by
    rcases hU' with rfl | rfl
    · rw [RationalOffDiscSubring, Subring.coe_inf]; exact (isClosed_subring_A₂ S.C.toCe).inter hPc
    · rw [RationalOnDiscSubring, Subring.coe_inf]; exact S.C.um.2.2.2.inter hPc
  have hcU : ∀ s ∈ k.1, S.C.c s ∈ U := by
    intro s hs
    rcases hU' with rfl | rfl
    · exact Subring.mem_inf.2 ⟨(hcS s).1, hPk s hs⟩
    · exact Subring.mem_inf.2 ⟨(hcS s).2.1, hPk s hs⟩
  have hψU : ∀ o m, W.C.co (W.ψ (X'.ex (PoleGenerator X' q o))) j' m ∈ U := fun o m => by
    rw [W.ok.2]; exact hcU _ (coeff_expansion_poleGenerator_mem_field X' q o j' m)
  refine ⟨fun o => W.C.co (W.ψ (X'.ex (PoleGenerator X' q o)) * u) j' i,
    fun o => mem_closedSubring_of_hasSum U hUc (W.C.mu _ _ j' i) fun m => U.mul_mem (hψU o m) (hT (huT j' (i - m))), fun vv _ => ?_,
    fun hU2 j z hz vv => ?_⟩
  · unfold SeriesGeneratorCombination
    rw [Finset.sum_mul, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [mul_assoc, coeff_const_mul_section W.C.toLr, mul_comm]
  · have huB : ∀ j n, W.C.co u j n ∈ S.C.B := fun j n => by
      have := hT (huT j n); rw [hU2, RationalOnDiscSubring] at this; exact (Subring.mem_inf.1 this).1
    have hψB : ∀ o j n, W.C.co (W.ψ (X'.ex (PoleGenerator X' q o))) j n ∈ S.C.B := fun o j n => by
      rw [W.ok.2]; exact (hcS _).2.1
    unfold GeneratorCombination
    rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [expansion_smul X', mul_assoc, coeff_const_mul_section S'.C.toLr, ← partialEval_psi W (X'.ex (PoleGenerator X' q o)) j hz,
      ← partialEval_mul_of_coeff_mem_B W hL1 (hψB o) huB j hz, co_partialEval W _ j hz, mul_comm]
end PadicSections.G.LocalCurveModels.Q
