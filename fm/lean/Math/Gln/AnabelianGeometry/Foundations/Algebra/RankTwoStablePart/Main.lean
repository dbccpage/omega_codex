import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.TopWordsCube

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem linearIndependent_X_X_sq_cubic {R : Type} [CommRing R] (α β : R) :
    LinearIndependent R ![(X : R[X]), X ^ 2, X ^ 3 + C α * X + C β * X ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have c3 := congrArg (fun P => P.coeff 3) hg
  have c1 := congrArg (fun P => P.coeff 1) hg
  have c2 := congrArg (fun P => P.coeff 2) hg
  simp [coeff_X, coeff_X_pow, coeff_C_mul] at c1 c2 c3
  have g2 : g 2 = 0 := c3
  rw [g2] at c1 c2
  simp at c1 c2
  intro i; fin_cases i
  · exact c1
  · exact c2
  · exact g2

theorem idempotentGapWordStablePart_holds : IdempotentGapWordStablePart := by
  intro p _ K _ X hX om hA u hu hGB hE hrk
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  haveI := nontrivial_Wv_one X hX om
  have hq := h.q3
  have hLe := spanXXSq_le_lattice_one X hX om
  have hfix : ∀ y ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 u y = y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := polyWordOperator_surjOn_spanXXSq X hX om u hGB y hy
    exact hE z (hLe hz)
  have hMp : ∀ x, x ∈ WordImageLattice X om 0 u ↔ ∃ y ∈ (TargetPolynomialModel X om).L 1, PolyWordOperator X om 1 u y = x :=
    fun x => Submodule.mem_map
  have hLrM : SpanXXSq (BaseWittLevelRing X om 1) ≤ WordImageLattice X om 0 u := by
    intro y hy
    exact (hMp y).2 ⟨y, hLe hy, hfix y hy⟩
  have hMLr : WordImageLattice X om 0 u ≤ SpanXXSq (BaseWittLevelRing X om 1) := by
    by_cases hall : ∀ d ∈ u, (d 0).val = qq X - 1 ∧ (d 1).val = qq X - 1 ∧ (d 2).val = qq X - 1
    · exfalso
      have hy := polyWordOperator_X_cube_sub_mem_spanXXSq X hX om u hall
      obtain ⟨α, β, hab⟩ := mem_spanXXSq_iff.1 hy
      have hyM : PolyWordOperator X om 1 u (Polynomial.X ^ 3) ∈ WordImageLattice X om 0 u :=
        (hMp _).2 ⟨_, mem_lattice_one_of_natDegree_le_three X om _ (natDegree_X_pow_le 3), rfl⟩
      have h1M : (Polynomial.X : (BaseWittLevelRing X om 1)[X]) ∈ WordImageLattice X om 0 u :=
        hLrM (mem_spanXXSq_iff.2 ⟨1, 0, by simp⟩)
      have h2M : (Polynomial.X ^ 2 : (BaseWittLevelRing X om 1)[X]) ∈ WordImageLattice X om 0 u :=
        hLrM (mem_spanXXSq_iff.2 ⟨0, 1, by simp⟩)
      have hyv : PolyWordOperator X om 1 u (Polynomial.X ^ 3) =
          Polynomial.X ^ 3 + C α * Polynomial.X + C β * Polynomial.X ^ 2 := by
        rw [sub_eq_iff_eq_add] at hab; rw [hab]; ring
      have hfg : ((TargetPolynomialModel X om).L 1).FG := by
        classical
        rw [lattice_one_eq_degreeLT_four, degreeLT_eq_span_X_pow]
        exact ⟨_, rfl⟩
      haveI : Module.Finite (BaseWittLevelRing X om 1) (WordImageLattice X om 0 u) := by
        rw [Module.Finite.iff_fg]
        exact hfg.map _
      let f : Fin 3 → WordImageLattice X om 0 u := ![⟨_, h1M⟩, ⟨_, h2M⟩, ⟨_, hyM⟩]
      have hf : LinearIndependent (BaseWittLevelRing X om 1) f := by
        apply LinearIndependent.of_comp (WordImageLattice X om 0 u).subtype
        have : (WordImageLattice X om 0 u).subtype ∘ f =
            ![(Polynomial.X : (BaseWittLevelRing X om 1)[X]), Polynomial.X ^ 2,
              Polynomial.X ^ 3 + C α * Polynomial.X + C β * Polynomial.X ^ 2] := by
          funext i; fin_cases i
          · rfl
          · rfl
          · exact hyv
        rw [this]; exact linearIndependent_X_X_sq_cubic α β
      have := hf.fintype_card_le_finrank
      rw [hrk] at this
      simp at this
    · push Not at hall
      obtain ⟨d, hd, hnd⟩ := hall
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hd
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (hMp x).1 hx
      have e : s ++ d :: t = (s ++ [d]) ++ t := by simp
      rw [e, polyWordOperator_append, polyWordOperator_append, polyWordOperator_single]
      show PolyWordOperator X om 1 t (TVk X om 1 d (PolyWordOperator X om 1 s (y : (BaseWittLevelRing X om 1)[X]))) ∈ _
      apply polyWordOperator_mem_spanXXSq X hX om t
      rw [letterOperator_levelOne_eq_contract X hX om]
      have hs := polyWordOperator_L X om hA 1 s y hy
      rw [lattice_one_eq_degreeLT_four] at hs
      have hs3 := natDegree_le_three_of_mem_degreeLT_four hs
      have hdg := hGB d hd
      rcases hdg with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · rw [h0, h1, h2]; exact contractLetter_mem_spanXXSq_of_natDegree_le_three _ (by omega) (by omega) (by omega) hs3
      · rw [h0, h1, h2]; exact contractLetter_mem_spanXXSq_of_natDegree_le_three _ (by omega) (by omega) (by omega) hs3
      · rw [h0, h1, h2]; exact contractLetter_mem_spanXXSq_of_natDegree_le_three _ (by omega) (by omega) (by omega) hs3
      · exact absurd h2 (hnd h0 h1)
  have hst : TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = WordImageLattice X om 0 u :=
    stabOn_eq_wordImageLattice X om hA 0 u hE
  exact ⟨hst.trans (le_antisymm hMLr hLrM), hfix⟩

theorem HzkTwoKs_holds : IdempotentGapWordStablePart := idempotentGapWordStablePart_holds

end Hzk
end G
end PadicSections
