import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.CliffordTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open Automorphic (IsChar)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Cuspidal
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)
open GeneralLinearForms.Deligne (Weil normPow)
open BoundedParameterInverseRoots

namespace LocalConstantContinuity
variable {K : Type} [Field K] {p : Nat.Primes} {t : K →+* PadicAlgCl p}
def down : CompletionLanglandsSubgroup t →* Weil t := .mk' toWeil fun _ _ => rfl
def up : Weil t →* CompletionLanglandsSubgroup t := .mk' (fun w => ⟨(w.1, 1), w.2⟩) fun _ _ => Subtype.ext (Prod.ext rfl (mul_one _).symm)
theorem continuous_down : Continuous (down (t := t)) := (continuous_fst.comp continuous_subtype_val).subtype_mk _
theorem continuous_up : Continuous (up (t := t)) := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
theorem nu_up (y : ℝ) (w : Weil t) : nu (y * I) (up w) = normPow t y w := congrArg exp <| by
  rw [ofReal_mul, ofReal_mul, ofReal_intCast]
  change _ * (WeilGroup.deg w.1 : ℂ) * _ = _
  ring
theorem exists_mem_Icc (y : ℝ) : ∃ x ∈ Set.Icc 0 (2 * Real.pi / Real.log (p : ℕ)), nu (t := t) (y * I) = nu (x * I) := by
  have l := log_pos (p := p)
  have h : 0 < 2 * Real.pi / Real.log (p : ℕ) := by positivity
  refine ⟨_, Set.Ico_subset_Icc_self (toIcoMod_mem_Ico' h y), funext fun g => exp_eq_exp_iff_exists_int.2 ⟨-(toIcoDiv h 0 y * WeilGroup.deg g.1.1), ?_⟩⟩
  have := ofReal_ne_zero.2 l.ne'
  rw [toIcoMod, zsmul_eq_mul]
  generalize toIcoDiv h 0 y = k
  generalize Real.log (p : ℕ) = L at *
  push_cast
  field_simp
  ring
theorem map_sum {A M ι : Type} [AddCommMonoid A] [CommMonoid M] (e : AddChar A M) (s : Finset ι) (f : ι → A) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  induction s using Finset.cons_induction <;> simp [e.map_add_eq_mul, -Finset.cons_eq_insert, *]

variable {κ : Type} [Fintype κ] (δ : κ → CompletionLanglandsSubgroup t → ℂ)
def twists (y : κ → ℝ) : Weil t → ℂ := ∑ j, δ j ∘ up * normPow t (y j)
theorem continuous_twists : Continuous (twists δ) := continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pi fun w => by unfold normPow; fun_prop)

variable [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (hp : PlaceOf t v) (irr : ∀ j, Irred (δ j))
include hp irr
theorem continuous_eps [Footing] {ε : Deligne.Constants} (hε : Deligne.IsDeligneLanglands ε) : Continuous fun y => ε t (twists δ y) := by
  obtain ⟨ε₀, -, R⟩ := Deligne.endConstantsOf
  replace R := fun d σ => (R K).1 p t v d σ hp
  simp only [twists, map_sum]
  refine continuous_finsetProd _ fun j _ => continuous_induced_rng.2 ?_
  obtain ⟨n, c⟩ := (irr j).1
  obtain ⟨k, a⟩ := (R n _ (c.comp up continuous_up)).2
  have q0 : (q v : ℂ) ≠ 0 := ofReal_ne_zero.2 (zero_lt_one.trans (one_lt_q v)).ne'
  refine Continuous.congr (f := fun y : κ → ℝ => qs v (y j * I) ^ k * ε₀ t (δ j ∘ up)) ?_ fun y => ?_
  · exact ((Continuous.const_cpow (by fun_prop) (.inl q0)).zpow₀ k fun y => .inl (cpow_ne_zero_iff.2 (.inl q0))).mul continuous_const
  · rw [← a, ← (R n (δ j ∘ up * normPow t (y j)) (((isChar_twist (y j) c).comp up continuous_up).of_eq rfl fun w => (mul_comm _ _).trans (congrArg _ (nu_up _ w)))).1 ε hε]
    rfl
theorem exists_twists_eq {d : ℕ} {σ : Weil t → ℂ} (h : IsChar d σ) (e : (degreeZero t).EqOn (σ ∘ down) (∑ j, δ j)) :
    ∃ y ∈ Set.univ.pi fun _ => Set.Icc 0 (2 * Real.pi / Real.log (p : ℕ)), twists δ y = σ := by
  obtain ⟨y, k⟩ := exists_twists hp Finset.univ δ (fun j _ => irr j) ⟨d, h.comp down continuous_down⟩ e
  choose x m b using exists_mem_Icc (t := t)
  refine ⟨x ∘ y, fun j _ => m _, funext fun w => .trans ?_ (congrFun k (up w)).symm⟩
  rw [twists, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [b, Pi.mul_apply, Pi.mul_apply, nu_up, mul_comm]; rfl
end LocalConstantContinuity
open LocalConstantContinuity

theorem s_constants [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} (hp : PlaceOf t v) {ε : Deligne.Constants} (hε : Deligne.IsDeligneLanglands ε) : St_constants t ε := by
  intro d ι U σ σ' h h' lim eq
  obtain ⟨s, irr, e⟩ := UnitaryCharacterTheory.split ⟨d, h'.comp down continuous_down⟩
  obtain ⟨δ, irr, e⟩ : ∃ δ : s → CompletionLanglandsSubgroup t → ℂ, (∀ j, Irred (δ j)) ∧ ∑ j, δ j = σ' ∘ down := ⟨fun j => j.1, fun j => irr _ Multiset.coe_mem, (Multiset.sum_eq_sum_coe s).symm.trans e⟩
  obtain ⟨y, hy⟩ := (eq.mono fun i hi => exists_twists_eq δ hp irr (h i) fun g hg => (hi (down g) hg).trans (congrFun e g).symm).choice
  obtain ⟨x, -, l⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).ultrafilter_le_nhds' (U.map y) (hy.mono fun i a => a.1)
  replace l : Tendsto y U (𝓝 x) := l
  obtain rfl : twists δ x = σ' := tendsto_nhds_unique ((((continuous_twists δ).tendsto x).comp l).congr' (hy.mono fun i a => a.2)) lim
  exact (((continuous_eps δ hp irr hε).tendsto x).comp l).congr' (hy.mono fun i a => congrArg (ε t) a.2)

end GeneralLinearForms.LocalBijection
