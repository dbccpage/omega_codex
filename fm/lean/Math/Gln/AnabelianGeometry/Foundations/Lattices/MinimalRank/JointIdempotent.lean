import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.FactorialPower

noncomputable section

namespace PadicSections
namespace G
namespace JointIdempotent

open TruncatedWittModel KummerReductionSourceData WordOperatorStatements IdempotentPowerFamily

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem rep_ne {α : Type} (u : List α) (hu : u ≠ []) (n : ℕ) (hn : n ≠ 0) :
    (List.replicate n u).flatten ≠ [] := by
  intro h
  exact hu (List.flatten_eq_nil_iff.1 h u (List.mem_replicate.2 ⟨hn, rfl⟩))

theorem rep_mem {α : Type} (u : List α) (S : Set α) (hu : ∀ d ∈ u, d ∈ S) (n : ℕ) :
    ∀ d ∈ (List.replicate n u).flatten, d ∈ S := by
  intro d hd
  obtain ⟨l, hl, hdl⟩ := List.mem_flatten.1 hd
  rw [List.eq_of_mem_replicate hl] at hdl
  exact hu d hdl

theorem joint_idem (Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
    (hAs : Md.IsNonemptyWordModel) (hAv : Mv.IsNonemptyWordModel) (hfs : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ))
    (hfv : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ)) (u : List (LetterTuple X)) (hu : u ≠ [])
    (Sl : Set (LetterTuple X)) (huS : ∀ d ∈ u, d ∈ Sl) :
    ∃ (e : SourceLatticeEndFamily Md) (ev : TargetLatticeEndFamily X Mv), FFm Md Mv Sl e ev ∧
      (∀ κ, e κ * e κ = e κ ∧
        (LinearMap.range (e κ)).map (Md.L κ).subtype = StabOn (Md.ModelWordOperator κ u) (Md.L κ)) ∧
      (∀ j κ, ev j κ * ev j κ = ev j κ ∧
        (LinearMap.range (ev j κ)).map (Mv.L κ).subtype = StabOn (Mv.ModelWordOperator κ (u.map (prj X j))) (Mv.L κ)) := by
  have huj : ∀ j, u.map (prj X j) ≠ [] := fun j => by simpa using hu
  choose NS hNS using fun κ => s0s_bound Md hAs hfs u hu κ
  choose NV hNV using fun j κ => s0s_bound Mv hAv hfv (u.map (prj X j)) (huj j) κ
  let N : ℕ → ℕ := fun κ => max (NS κ) (Finset.univ.sup fun j => NV j κ)
  have hNs : ∀ κ, NS κ ≤ N κ := fun κ => le_max_left _ _
  have hNj : ∀ j κ, NV j κ ≤ N κ := fun j κ =>
    le_max_of_le_right (Finset.le_sup (f := fun j => NV j κ) (Finset.mem_univ j))
  refine ⟨fun κ => WordRotation.RestrictedWordOperator₂ Md hAs.2.1 κ u ^ (N κ).factorial,
    fun j κ => WordRotation.RestrictedWordOperator₂ Mv hAv.2.1 κ (u.map (prj X j)) ^ (N κ).factorial, ?_, ?_, ?_⟩
  · intro κ₀
    let M := (Finset.range (κ₀ + 1)).sup N
    have hM : ∀ κ, κ ≤ κ₀ → N κ ≤ M := fun κ hκ =>
      Finset.le_sup (f := N) (Finset.mem_range.2 (by omega))
    refine ⟨(List.replicate M.factorial u).flatten, rep_ne u hu _ (Nat.factorial_ne_zero _),
      rep_mem u Sl huS _, fun κ hκ => ⟨fun x => ?_, fun j x => ?_⟩⟩
    · show (((WordRotation.RestrictedWordOperator₂ Md hAs.2.1 κ u ^ (N κ).factorial) x : Md.L κ) : Md.A κ) = _
      rw [← fact_pow_eq _ (N κ) M (hM κ hκ) (hNS κ (N κ) (hNs κ)).1, rw_pow_coe Md hAs]
    · show (((WordRotation.RestrictedWordOperator₂ Mv hAv.2.1 κ (u.map (prj X j)) ^ (N κ).factorial) x : Mv.L κ) : Mv.A κ) = _
      rw [← fact_pow_eq _ (N κ) M (hM κ hκ) (hNV j κ (N κ) (hNj j κ)).1, rw_pow_coe Mv hAv,
        List.map_flatten, List.map_replicate]
  · intro κ
    exact hNS κ (N κ) (hNs κ)
  · intro j κ
    exact hNV j κ (N κ) (hNj j κ)

end JointIdempotent
end G
end PadicSections
