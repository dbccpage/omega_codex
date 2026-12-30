import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SmoothProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top Base
open RamanujanBound.Cusp.Spectrum (principal mem_principal)
open scoped Matrix.Norms.Operator
namespace Total
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {S : Finset (Pl k)} {M : (Ad k)ˣ} {R : Set (G k m →₀ ℂ)}

theorem archComponent_eq_one_of_near_zero {y : G k m} (h : Near Set.univ 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem near_weak {y : G k m} (h : Near Set.univ 0 M y) : Near Set.univ 0 1 y := near_one.2 ⟨h.1, fun v => (h.2.2 v).1⟩

theorem setup [NeZero m] (hM : IsModulus₂ S M) (hR : Rels S R) : ∃ N, Setup N {y | Near Set.univ 0 M y} (off S) R := by
  have C := adelicAnalysis_aux_three_holds k m
  have h1 : ∀ᶠ y : G k m in 𝓝 1, ∀ v ∈ S, (gv v y).val 0 0 ≠ -1 := (eventually_all_finset S).2 fun v _ =>
    ((Units.continuous_val.comp (C.cont.2.2 v)).matrix_elem 0 0).continuousAt.eventually_ne (by
      have : CharZero (v.adicCompletion k) := charZero_of_injective_algebraMap (algebraMap k _).injective
      norm_num)
  obtain ⟨N, hN, h⟩ := RamanujanBound.Cusp.Spectrum.exists_principal_subset (h1.and (C.opn 1 M one_pos))
  refine ⟨N, hN, cont_off S, fun y hy => ⟨?_, (h hy).2.2⟩, fun y hy => mem_principal.2 ⟨archComponent_eq_one_of_near_zero hy, fun v => ?_⟩, fun y hy => ⟨?_,
    comm_off S subset_rfl (on_part S y).1⟩, fun x hx => ?_, fun g hg => off_eq S fun v hv => hg v fun e => ?_,
    fun μ hμ y hy => ⟨by rw [detPos_eq, (hR μ hμ y hy).1, neg_zero], (hR μ hμ y hy).2⟩⟩
  · rw [show glInfiniteComponent y = 1 from (mem_principal.1 hy).1]; simp
  · exact ⟨Arcs.CuspClassStability.near_one (hy.2.2 v).1, Arcs.CuspClassStability.near_one (inv_mem (hy.2.2 v).1)⟩
  · obtain ⟨a, b⟩ := on_part S y
    refine ⟨by rw [a.1]; simp, fun _ c => (c trivial).elim, fun v => ?_⟩
    by_cases e : v ∈ S
    · rw [b v e]; exact hy.2.2 v
    · rw [a.2 v e]; exact ⟨one_mem _, by simp⟩
  · have h2 : Near Set.univ 0 1 x := near_one.2 ⟨by rw [show glInfiniteComponent x = 1 from (mem_principal.1 hx).1]; simp, RamanujanBound.Cusp.Spectrum.comp_mem hx⟩
    refine ⟨infiniteComponent_off S x ▸ h2.1, fun _ c => (c trivial).elim, fun v => ?_⟩
    rw [localComponent_off]
    split_ifs with e
    · exact ⟨one_mem _, by simp⟩
    · rw [hM.2.2 v e]; simpa using h2.2.2 v
  · exact (h (RamanujanBound.Cusp.Spectrum.matrixAt_mem_of_norm e (h := -1) ⟨-1, 
      Units.ext (Matrix.ext fun a b => by by_cases c : a = b <;> simp [one_apply, c])⟩)).1 v hv
      ((congrArg (fun x : AdicGeneralLinear v m => x.val 0 0) (C.jF v (-1)).2.1).trans (by simp))

theorem iff_levelRelationCondition_near {α : Pl k → Fin m → ℂ} {φ : G k m → ℂ} : InF M R α φ ↔ LevelRelationCondition {y | Near Set.univ 0 M y} R α φ :=
  ⟨fun h => ⟨h.1, fun y hy g => h.2.1 y g hy, h.2.2⟩, fun h => ⟨h.1, fun y g hy => h.2.1 y hy g, h.2.2⟩⟩

end Total
open Total

theorem s_total (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_total k := fun m hm S M R w hM hR hw => by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨N, H⟩ := setup hM hR
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_) (total H hw)
  rintro y ⟨η, α, φ, h1, h2, h3, h4⟩
  exact ⟨fun t => η (-t), α, φ, h1.comp contDiff_neg, h2.comp_homeomorph (.neg ℝ), iff_levelRelationCondition_near.2 h3, h4.congr fun g => by rw [detPos_eq]⟩

end GeneralLinearForms.Steinberg
