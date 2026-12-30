import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Statements
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Reduction
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.FrobeniusLiftPower
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.TransitionSurjective
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxGl2

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfAxPl Classical

theorem geoOfAx_of_residueMap (h4 : RedFilt) (h5 : FreeSummandFiltration) (h6 : MulShiftsFiltration) (h7 : PsiContractsFiltration) (hW : TeichmullerLiftProperties.WRes)
    (hD : TeichmullerLiftProperties.DerUnit) (h9 : ReductionCommutesFrobeniusLift) : GeoOfAx := by
  intro p _ k K _ _ _ _ _ hK y Fs th Fb hMD om ha q _ hq I _ hP hf
  have hMD' := hMD
  obtain ⟨_, h0, _, ⟨hmon, _⟩⟩ := hMD'
  have hq2 : 2 ≤ q := by
    haveI := Fintype.ofFinite k
    rw [hq, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  obtain ⟨π, hπ, hπk⟩ := hW p k om ha q hq
  have het : ∀ κ, IsUnit (aeval (levelAdjoinedRoot om q κ Fs Fb) (derivative (LevelPolynomialLift om q κ Fs Fb))) :=
    hD p k K hK y Fs th Fb hMD om q hq π hπ hπk
  have hF := h5 p k om q hq Fs Fb hmon
  have hmono : ∀ κ, Monotone (LevelAlgebraFiltration om q κ Fs Fb) := fun κ => monotone_nat_of_le_succ (hF κ).1
  have hR := fun κ => h4 p k om q hq Fs Fb hmon κ (Classical.choose (hf.2 κ))
    (Classical.choose_spec (hf.2 κ))
  have hex : ∀ κ, ∃ N, (∀ d, ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb N,
        PsiMultiplicationOperator om hf κ (LevelMonomial₂ om hP κ d) a ∈ LevelAlgebraFiltration om q κ Fs Fb N) ∧
      ∀ d m, N ≤ m → ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + 1),
        PsiMultiplicationOperator om hf κ (LevelMonomial₂ om hP κ d) a ∈ LevelAlgebraFiltration om q κ Fs Fb m := by
    intro κ
    obtain ⟨C, hC⟩ := h7 p k om q hq Fs Fb hmon h0 hf κ
    choose c hc using fun d : I → Fin q => h6 p k om q hq Fs Fb hmon κ (LevelMonomial₂ om hP κ d)
    set c0 := Finset.univ.sup c with hc0
    have hcd : ∀ d, c d ≤ c0 := fun d => Finset.le_sup (Finset.mem_univ d)
    have key : ∀ d m, c0 + 2 * C + 1 ≤ m → ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + 1),
        PsiMultiplicationOperator om hf κ (LevelMonomial₂ om hP κ d) a ∈ LevelAlgebraFiltration om q κ Fs Fb m := by
      intro d m hm a ha'
      have hx : LevelMonomial₂ om hP κ d * a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + 1 + c0) :=
        hmono κ (by have := hcd d; omega) (hc d (m + 1) a ha')
      have hy := hC _ _ hx
      refine hmono κ ?_ hy
      have hdiv : (m + 1 + c0) / q ≤ (m + 1 + c0) / 2 := Nat.div_le_div_left hq2 (by norm_num)
      omega
    refine ⟨c0 + 2 * C + 1, fun d a ha' => key d _ le_rfl a (hmono κ (Nat.le_succ _) ha'), key⟩
  have hNk : ∀ κ, LeastStableFiltrationLevel om hP hf κ = Nat.find (hex κ) := fun κ => dif_pos (hex κ)
  unfold HzMdG.Geo.IsGeometricModel
  refine ⟨fun κ c => Dk_si_algebraMap om hf κ c, fun κ i => GeoOfAxSiHb.frobeniusLiftPower_holds p k om q hq Fs Fb hf κ (hP i),
    fun κ => GeoOfAxRedC.transition_surjective_of_redSpec om q Fs Fb κ _ π hπ (Classical.choose_spec (hf.2 κ)),
    fun κ => (hR κ).1, fun κ c => (Classical.choose_spec (hf.2 κ)).1 c,
    fun κ a => h9 p k om q hq Fs Fb hmon het hf κ _ (Classical.choose_spec (hf.2 κ)) a,
    fun κ => (Classical.choose_spec (hf.2 κ)).2.1, ?_, fun d κ a => rfl, fun κ a => rfl,
    fun κ => (hF κ).1, fun κ => (hF κ).2.1, fun κ => (hF κ).2.2,
    fun κ => (hR κ).2.1, fun κ => (hR κ).2.2, ?_, ?_, ?_, ?_⟩
  · intro κ i
    show Classical.choose (hf.2 κ) (hk om q (κ + 1) Fs Fb (hP i) ^ (q ^ (κ + 1 - 1))) =
      (hk om q κ Fs Fb (hP i) ^ (q ^ (κ - 1))) ^ q
    rw [map_pow, GeoOfAxRedC.r_hk2 om q Fs Fb κ _ π hπ (Classical.choose_spec (hf.2 κ))]
    rcases Nat.eq_zero_or_pos κ with h | h
    · subst h
      have := GeoOfAxGl.sub_zero_ring om q Fs Fb
      exact Subsingleton.elim _ _
    · rw [← pow_mul, ← pow_succ]
      congr 2
      omega
  · intro κ i
    exact h6 p k om q hq Fs Fb hmon κ _
  · intro κ
    exact h7 p k om q hq Fs Fb hmon h0 hf κ
  · intro κ d
    show ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb (LeastStableFiltrationLevel om hP hf κ), PsiMultiplicationOperator om hf κ (LevelMonomial₂ om hP κ d) a ∈ LevelAlgebraFiltration om q κ Fs Fb (LeastStableFiltrationLevel om hP hf κ)
    rw [hNk]
    exact (Nat.find_spec (hex κ)).1 d
  · intro κ d m hm
    show ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + 1), PsiMultiplicationOperator om hf κ (LevelMonomial₂ om hP κ d) a ∈ LevelAlgebraFiltration om q κ Fs Fb m
    have hm' : Nat.find (hex κ) ≤ m := by rw [← hNk]; exact hm
    exact (Nat.find_spec (hex κ)).2 d m hm'

end GeoOfAxGl2
end G
end PadicSections
