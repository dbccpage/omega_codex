import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscSeriesRing.UnitCriterion
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section O
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  (S : Sv P r) (j : Fin (r + 1))

def DiscVanishingIdeal : Ideal (RationalSeriesSubring₂ S) where
  carrier := {x | ∀ n, S.C.co x.1 j n = 0}
  add_mem' {x y} hx hy n := by
    have hx' : ∀ n, S.C.co x.1 j n = 0 := hx
    have hy' : ∀ n, S.C.co y.1 j n = 0 := hy
    show S.C.co (x.1 + y.1) j n = 0
    rw [map_add, Pi.add_apply, Pi.add_apply, hx' n, hy' n, add_zero]
  zero_mem' n := by show S.C.co (0 : S.K) j n = 0; simp
  smul_mem' c x hx n := by
    have hx' : ∀ n, S.C.co x.1 j n = 0 := hx
    show S.C.co (c.1 * x.1) j n = 0
    refine (S.C.mu c.1 x.1 j n).unique ?_
    simp only [hx', mul_zero]; exact hasSum_zero

theorem mem_discVanishingIdeal (x : RationalSeriesSubring₂ S) : x ∈ DiscVanishingIdeal S j ↔ ∀ n, S.C.co x.1 j n = 0 := Iff.rfl

theorem isMaximal_discVanishingIdeal : (DiscVanishingIdeal S j).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hIJ hx hxJ => ?_⟩
  · have h0 : S.C.co (1 : S.K) j 0 = 0 := h 0
    rw [co_one_apply_eq_ite] at h0; simp at h0
  · have hx' : ∃ n, S.C.co x.1 j n ≠ 0 := by
      by_contra hc; push_neg at hc; exact hx hc
    let fx : LaurentCoefficientFamily r ℂ_[l] := fun j' i => if j' = j then S.C.co x.1 j i else if i = 0 then 1 else 0
    have hb : ∃ M : ℝ, ∀ j' i, ‖fx j' i‖ ≤ M := ⟨‖x.1‖ + 1, fun j' i => by
      simp only [fx]; split_ifs
      · linarith [norm_co_le_norm S.C.toLr x.1 j i]
      · simp only [norm_one, norm_zero]; linarith [norm_nonneg x.1]
      · simp only [norm_one, norm_zero]; linarith [norm_nonneg x.1]⟩
    have ht : ∀ j', Tendsto (fx j') atBot (𝓝 0) := by
      intro j'
      by_cases h : j' = j
      · subst h; simp only [fx, if_pos rfl]; exact ((S.C.rg _).1 ⟨x.1, rfl⟩).2 j'
      · simp only [fx, if_neg h]; exact tendsto_atBot_zero_of_eq_zero_below _ 0 fun i hi => if_neg (by omega)
    have hco := co_of_eq_of_bounded_of_tendsto S.C.toLr hb ht
    have hmem : S.C.of fx ∈ RationalSeriesSubring₂ S := (mem_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)).2 fun j' n => by
      rw [hco]; simp only [fx]; split_ifs
      · exact (mem_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)).1 x.2 j n
      · exact (CoeffFieldSubring k).one_mem
      · exact (CoeffFieldSubring k).zero_mem
    obtain ⟨y, hy, hxy⟩ := unit_of_ne_zero_on_every_disc l f r k ρ R P S (S.C.of fx) hmem fun j' => by
      by_cases h : j' = j
      · subst h; obtain ⟨n, hn⟩ := hx'; exact ⟨n, by rw [hco]; simp only [fx, if_pos rfl]; exact hn⟩
      · exact ⟨0, by rw [hco]; simp [fx, h]⟩
    have hrel : x * ⟨y, hy⟩ - 1 ∈ DiscVanishingIdeal S j := by
      intro n
      show S.C.co (x.1 * y - 1) j n = 0
      have e1 : S.C.co (x.1 * y) j n = S.C.co (S.C.of fx * y) j n := by
        refine (S.C.mu x.1 y j n).unique ?_
        have e : (fun i => S.C.co x.1 j i * S.C.co y j (n - i)) =
            fun i => S.C.co (S.C.of fx) j i * S.C.co y j (n - i) := by
          funext i; rw [hco]; simp [fx]
        rw [e]; exact S.C.mu _ y j n
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, e1, hxy, sub_self]
    have h2 := J.sub_mem (J.mul_mem_right ⟨y, hy⟩ hxJ) (hIJ hrel)
    simpa using h2

theorem isAlgebraic_eval_disc_series (x : S.K) (hx : x ∈ RationalSeriesSubring₂ S) {w : ℂ_[l]} (hw : IsAlgebraic ℚ_[l] w) (hw1 : ‖w‖ < 1) :
    IsAlgebraic ℚ_[l] (S.C.ev x j w) := by
  haveI := k.2
  haveI : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {w}) :=
    IntermediateField.adjoin.finiteDimensional hw.isIntegral
  let E : IntermediateField ℚ_[l] ℂ_[l] := k.1 ⊔ IntermediateField.adjoin ℚ_[l] {w}
  haveI : FiniteDimensional ℚ_[l] E := IntermediateField.finiteDimensional_sup _ _
  have hE : IsClosed (E : Set ℂ_[l]) := Submodule.closed_of_finiteDimensional E.toSubalgebra.toSubmodule
  have hwE : w ∈ E := (le_sup_right : IntermediateField.adjoin ℚ_[l] {w} ≤ E)
    (IntermediateField.subset_adjoin ℚ_[l] {w} (Set.mem_singleton w))
  have hv : S.C.ev x j w ∈ E := by
    refine hE.mem_of_tendsto (hasSum_co_mul_pow_ev S.C.toLr x j hw1).tendsto_sum_nat (Eventually.of_forall fun s => ?_)
    exact E.sum_mem fun n _ => E.mul_mem ((le_sup_left : k.1 ≤ E)
      ((mem_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k)).1 hx j n)) (E.pow_mem hwE n)
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hv⟩ : E))
end O
end PadicSections.G.LocalCurveModels.Q
