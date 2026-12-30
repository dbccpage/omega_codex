import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.Statements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_nhds_fixedRootCount_eq {p : ℕ} [Fact p.Prime] (F : Polynomial (HE.RatFuncZModClosure p)) (hF : F ≠ 0)
    (x : HE.RatFuncZModGaloisGroup p) : ∃ O : Set (HE.RatFuncZModGaloisGroup p), IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, rc1Cnt F y = rc1Cnt F x := by
  classical
  let s : Set (HE.RatFuncZModClosure p) := (F.roots.toFinset : Set (HE.RatFuncZModClosure p))
  haveI : Finite s := Finset.finite_toSet _
  let E := IntermediateField.adjoin (RatFunc (ZMod p)) s
  haveI : FiniteDimensional (RatFunc (ZMod p)) E :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (E.fixingSubgroup : Set (HE.RatFuncZModGaloisGroup p)),
    (IntermediateField.fixingSubgroup_isOpen E).preimage (continuous_const.mul continuous_id),
    by simp [Subgroup.one_mem], ?_⟩
  intro y hy
  have key : ∀ α, F.eval α = 0 → y α = x α := by
    intro α hα
    have hs : α ∈ E := IntermediateField.subset_adjoin _ _ (by
      simp [s, Polynomial.mem_roots hF, hα])
    have h1 : (x⁻¹ * y) α = α := (IntermediateField.mem_fixingSubgroup_iff E _).1 hy α hs
    have h2 := congrArg x h1
    simpa [AlgEquiv.aut_inv] using h2
  unfold rc1Cnt
  congr 1
  ext α
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← key α h1, h2]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [key α h1, h2]⟩

theorem fixedRootCount_of_transfer_and_local_count (hC : DatumFieldHasCharP₂) (hS : SeparableSpecializationTransfer) (hL : LevelsContainConstantsAndParameter) (hN : RootCountSummedOverFactors)
    (hLo : LocalFixedRootCount) : RootC1 := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hko m t ht htk e1 he1 H k0 hlev P₀ hmon hco hsep
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hOm : CharP D.Om p := hC p l K D hR
  obtain ⟨m', b, rfl, hk0L, htL, hk0k⟩ := hL p l K D hR hOm m H k0 hlev t ht
  have hsep' := hS p K D hOm e1 he1 t htk P₀ hmon (fun n i => hk0k (hco n i)) hsep
  obtain ⟨i0, hi0, S1, hS1, hAA⟩ := hLo p l K D hR hOm e1 he1 t htk k0 hk0k P₀ hmon hco hsep hsep'
  have hmon' : (evalCoeffsAt P₀ t).Monic := hmon.map _
  have hcoL : ∀ n, (evalCoeffsAt P₀ t).coeff n ∈ HE.LevelCompositumField l D m' b := by
    intro n
    rw [evalCoeffsAt, Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
    exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hk0L (hco n i)) (Subfield.pow_mem _ htL _)
  obtain ⟨N, hN', f, hf, S2, hS2, hAA2⟩ := hN p l K D hR hOm m' b _ hmon' hcoL hsep' i0 hi0
  have hF : bivariateTransport e1 P₀ ≠ 0 := hsep.ne_zero
  have main : ∀ g x, g ∈ HE.GLa l D m' b → (g, x) ∈ HE.PartnerPairLimitSet p D e1 t (HE.GLa l D m' b) k0 →
      rc1Cnt (bivariateTransport e1 P₀) x = f g := by
    intro g x hg hgx
    have hcl := Set.mem_iInter₂.1 hgx (S1 ∪ S2) (hS1.union hS2)
    obtain ⟨O, hO, hxO, hOc⟩ := exists_nhds_fixedRootCount_eq (bivariateTransport e1 P₀) hF x
    let U : Set (HE.GK K × HE.RatFuncZModGaloisGroup p) := {q | g⁻¹ * q.1 ∈ N} ∩ {q | q.2 ∈ O}
    have hU : IsOpen U :=
      (hN'.2.1.preimage (continuous_const.mul continuous_fst)).inter (hO.preimage continuous_snd)
    have hgU : (g, x) ∈ U := ⟨by simpa using N.one_mem, hxO⟩
    obtain ⟨q, ⟨hq1, hq2⟩, hqH, hqF, u, hu, hbu, n, hpart⟩ := mem_closure_iff.1 hcl U hU hgU
    have hbu' : HE.below u ∉ S1 ∧ HE.below u ∉ S2 := by
      simpa [not_or] using hbu
    have e1' := hAA u hu hbu'.1 q.1 q.2 n hpart hqF
    have e2' := hAA2 u hu hbu'.2 q.1 hqH n hpart.1
    rw [← hOc q.2 hq2, e1', ← e2']
    exact (hf g hg q.1 hqH hq1).symm
  refine ⟨N, hN', ?_⟩
  intro g g' x x' hg hgg hx hx'
  have hg' : g' ∈ HE.GLa l D m' b := by
    have := (HE.GLa l D m' b).mul_mem hg (hN'.1 hgg)
    simpa using this
  show rc1Cnt (bivariateTransport e1 P₀) x = rc1Cnt (bivariateTransport e1 P₀) x'
  rw [main g x hg hx, main g' x' hg' hx']
  exact hf g hg g' hg' hgg

end G
end PadicSections

end
