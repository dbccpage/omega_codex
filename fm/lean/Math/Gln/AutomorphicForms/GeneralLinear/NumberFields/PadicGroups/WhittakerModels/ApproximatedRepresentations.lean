import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.LimitModels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.UniformBound

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {n m : ℕ} {ι : Type}

namespace Lim
theorem fits_of_kill {π : Irr v n} {A : Space L n} (hA : A.Regular) {x : π.V} (hx : x ≠ 0) {W} (hW : W ∈ A.W) (ne : W ≠ 0) (h : ∀ ν, comb π.ρ ν x = 0 → act ν W = 0) : π.Fits A := by
  have := π.irr
  let a := Finsupp.linearCombination ℂ fun y => π.ρ y x
  let b := Finsupp.linearCombination ℂ fun y g => W (g * y)
  have ea ν : a ν = comb π.ρ ν x := by simp [a, comb, Finsupp.linearCombination_apply, Finsupp.sum]
  have eb ν : b ν = act ν W := funext fun g => by simp [b, act, Finsupp.linearCombination_apply, Finsupp.sum]
  have mv y ν : a (ν.mapDomain (y * ·)) = π.ρ y (a ν) := by simp [a, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination, Function.comp_def]
  have one : a (Finsupp.single 1 1) = x := by simp [a]
  let P : Subrepresentation π.ρ := ⟨LinearMap.range a, by rintro y _ ⟨ν, rfl⟩; exact ⟨_, mv y ν⟩⟩
  have s : LinearMap.range a = ⊤ := congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top P).resolve_left fun e =>
    hx (by rw [← one, LinearMap.range_eq_bot.1 (congrArg Subrepresentation.toSubmodule e)]; rfl))
  obtain ⟨r, hr⟩ := a.exists_rightInverse_of_surjective s
  have k ν : (b ∘ₗ r) (a ν) = act ν W := by
    rw [← eb, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, eb]
    exact h _ (by rw [← ea, map_sub, sub_eq_zero]; exact LinearMap.congr_fun hr _)
  refine fits_of_map hA (b ∘ₗ r) (fun e => ne (funext fun g => ?_)) (fun z => ?_) fun z y g => ?_
  · simpa [e, Pairs.act_single] using (congrFun (k (Finsupp.single 1 1)) g).symm
  · obtain ⟨ν, rfl⟩ := LinearMap.range_eq_top.1 s z
    exact k ν ▸ A.move W hW ν
  · obtain ⟨ν, rfl⟩ := LinearMap.range_eq_top.1 s z
    rw [← mv, k, k, Pairs.act_mapDomain]
    simp only [act, mul_assoc]
end Lim

theorem s_closed {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} (L : Pairs.Place v) (hp : PlaceOf t v) : St_closed t L := by
  intro S n ι U M w e π x hS hx h k
  have ex g : ∃ z, Tendsto (w · g) U (𝓝 z) := by
    obtain ⟨C, hC⟩ := (s_uniform L).value n e g
    refine ((isCompact_closedBall 0 √C).ultrafilter_le_nhds (U.map (w · g)) (tendsto_principal.2 (.of_forall fun i => ?_))).imp fun _ a => a.2
    simpa [(h i).2.2.2] using Real.le_sqrt_of_sq_le (hC _ _ (h i).2.1 (h i).2.2.1)
  choose W hW using ex
  have mem : W ∈ limits U fun i => (M i).toSpace := ⟨e, w, fun i => ⟨(h i).2.1, (h i).2.2.1⟩, tendsto_pi_nhds.2 hW⟩
  have ne : W ≠ 0 := by
    rintro rfl
    obtain ⟨T, hT⟩ := (s_uniform L).bound n e
    obtain ⟨C, hC⟩ := hT 1 one_pos
    have := ge_of_tendsto' ((tendsto_finsetSum T fun g _ => (hW g).norm.pow 2).const_mul C) fun i => (h i).2.2.2.ge.trans (hC _ (Lim.regular hS (h i).1) _ (h i).2.1 (h i).2.2.1).1
    norm_num at this
  obtain ⟨M', a, b⟩ := Lim.exists_limit hp hS (fun i => (h i).1) ⟨W, mem, ne⟩
  refine ⟨M', a, Lim.fits_of_kill (Lim.regular (Lim.coherent_derived hS) ⟨ι, U, M, fun i => (h i).1, a⟩) hx (b.ge mem) ne fun ν hν => funext fun g => ?_⟩
  obtain ⟨s, s0, hs⟩ := Pairs.exists_smoothOfLevel_act ν e.2.1
  obtain ⟨s', c, d, f, -⟩ := Pairs.exists_small s0 s0
  obtain ⟨C, hC⟩ := (s_uniform L).value n ⟨s', c, d⟩ g
  have l : Tendsto (fun i => act ν (w i) g) U (𝓝 (act ν W g)) := tendsto_finsetSum _ fun y _ => (hW _).const_mul _
  simpa using le_of_tendsto_of_tendsto' (l.norm.pow 2) ((k ν hν).const_mul C) fun i => hC _ _ ((M i).move _ (h i).2.1 ν) (Pairs.smoothOfLevel_mono (hs _ (h i).2.2.1) f)

end GeneralLinearForms.LocalBijection
