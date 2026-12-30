import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr)

namespace TorusAnnihilator
variable {X : Type} [Fintype X]

def mon (k : X → ℤ) : C(X → Circle, ℂ) := ⟨fun c => (∏ b, c b ^ k b : Circle), by fun_prop⟩

theorem mon_mul (k : X → ℤ) (c h : X → Circle) : mon k (c * h) = mon k c * mon k h := by simp [mon, mul_zpow, Finset.prod_mul_distrib]

theorem dense : Dense (Submodule.span ℂ (Set.range (mon (X := X))) : Set C(X → Circle, ℂ)) := by
  let S : Submonoid C(X → Circle, ℂ) := ⟨⟨Set.range mon, by
    rintro - - ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, ContinuousMap.ext fun c => by simp only [mon, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib]; rfl⟩⟩, 0, ContinuousMap.ext fun c => by simp [mon]⟩
  have st (k : X → ℤ) : star (mon k) = mon (-k) := ContinuousMap.ext fun c => by
    simp only [mon, Pi.neg_apply, _root_.zpow_neg, Finset.prod_inv_distrib]; exact (Circle.coe_inv_eq_conj _).symm
  have e : (StarAlgebra.adjoin ℂ (S : Set C(X → Circle, ℂ)) : Set C(X → Circle, ℂ)) = Submodule.span ℂ (S : Set C(X → Circle, ℂ)) := by
    have : (S : Set C(X → Circle, ℂ)) ∪ star (S : Set C(X → Circle, ℂ)) = S := Set.union_eq_left.2 fun f ⟨k, h⟩ => ⟨-k, by rw [← st, h, star_star]⟩
    have k := StarAlgebra.adjoin_eq_span (R := ℂ) (S : Set C(X → Circle, ℂ))
    rw [this, Submonoid.closure_eq] at k
    exact congrArg SetLike.coe k
  have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (StarAlgebra.adjoin ℂ (S : Set C(X → Circle, ℂ))) fun x y ne => by
    obtain ⟨b, h⟩ := Function.ne_iff.1 ne
    refine ⟨_, ⟨mon (Pi.single b 1), StarAlgebra.subset_adjoin _ _ ⟨_, rfl⟩, rfl⟩, ?_⟩
    simpa [mon, Pi.single_apply] using Subtype.coe_ne_coe.2 h
  exact e ▸ dense_iff_closure_eq.2 (congrArg SetLike.coe this)
end TorusAnnihilator
open TorusAnnihilator

theorem s_ann : St_ann := by
  refine fun X _ H cl => Set.Subset.antisymm (fun c hc => ?_) fun c h k hk => hk c h
  have : CompactSpace H := isCompact_iff_compactSpace.1 cl.isCompact
  borelize ↥H
  obtain ⟨ν, _, _⟩ := ST.exists_haar H
  have ct (c : X → Circle) : Continuous fun F : C(X → Circle, ℂ) => ∫ h : H, F (c * h) ∂ν :=
    continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ (Continuous.continuousOn (by fun_prop)) (by simp))
  have it (c : X → Circle) (F : C(X → Circle, ℂ)) : Integrable (fun h : H => F (c * h)) ν := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have := congrFun ((ct c).ext_on dense (ct 1) fun F hF => by
    induction hF using Submodule.span_induction with
    | mem F m =>
      obtain ⟨k, rfl⟩ := m
      simp only [one_mul, mon_mul, integral_const_mul]
      by_cases z : ∫ h : H, mon k h ∂ν = 0
      · simp [z]
      refine (mul_eq_right₀ z).2 (congrArg Subtype.val (hc k fun h m => Subtype.ext ((mul_eq_right₀ (a := mon k h) z).1 ?_)))
      simpa only [Subgroup.coe_mul, mon_mul, integral_const_mul] using integral_mul_left_eq_self (μ := ν) (fun h : H => mon k h) ⟨h, m⟩
    | zero => simp
    | add F G _ _ a b => simp only [ContinuousMap.add_apply, integral_add (it ..) (it ..)]; exact congrArg₂ _ a b
    | smul r F _ a => simp only [ContinuousMap.smul_apply, integral_smul]; exact congrArg _ a) ⟨fun x => Metric.infDist x (H : Set _), by fun_prop⟩
  simp only [ContinuousMap.coe_mk, one_mul, integral_complex_ofReal, Complex.ofReal_inj, Metric.infDist_zero_of_mem (Subtype.prop _), integral_zero] at this
  simpa using (cl.mem_iff_infDist_zero ⟨1, H.one_mem⟩).2 (ST.eq_zero_of_integral ν (by fun_prop) (fun _ => Metric.infDist_nonneg) this 1)

end GeneralLinearForms.Link.SatoTateComponents
