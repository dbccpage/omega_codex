import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.Descent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top Pair Uniq
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

theorem degreeOnePlaceSum_projection_formula {K : Type} [Field K] [NumberField K] {T : Pl ℚ → Finset (Pl K)} (hT : ∀ w v, v ∈ T w ↔ v.under (𝓞 ℚ) = w) (φ : Pl K → ℂ) (γ : Sys ℚ) :
    degreeOnePlaceSum T (fun v => φ v * conj (tr (res K γ) v)) = fun w => degreeOnePlaceSum T φ w * conj (tr γ w) := by
  funext w
  simp only [degreeOnePlaceSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  split_ifs with h
  · have e : v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := h
    simp only [tr, res, e, pow_one, Multiset.map_id', (hT w v).1 hv]
  · rw [zero_mul]

theorem s_rec : St_rec := by
  intro mn dg wa wp K _ _ α ha hγ h
  choose T hN hT using (dg K).fib
  have tm : Tm (res K (inductionToRat α)) := by
    obtain ⟨n, hn⟩ := (wa ℚ).tm _ hγ
    refine ⟨n, ((dg K).up _ hn).mono fun v hv => ⟨by rw [res, Multiset.card_map, hv.1], fun z hz => ?_⟩⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, hv.2 y hy, one_pow]
  have m := (hasDirichletMean_degreeOnePlaceSum_iff hT (dg K) (bounded_mul_conj ((mn K).tm _ ha) ((mn K).tm _ tm)) 0).2 h
  rw [degreeOnePlaceSum_projection_formula hT, ← trace_inductionToRat hT] at m
  have w0 : IsWeaklyAutomorphic (0 : Sys ℚ) := ⟨∅, 0, by simp, by simp⟩
  have t0 : tr (0 : Sys ℚ) = 0 := rfl
  have z := (wp ℚ _ _ hγ w0).2.1 (by rw [Close, t0, sub_zero]; exact m)
  filter_upwards [(dg K).up _ z] with v hv
  rw [inductionToRat_eq_sum_nthRoots hT, Pi.zero_apply, Finset.sum_eq_zero_iff] at hv
  have h0 := hv v ((hT _ v).2 rfl)
  have f0 := ((numberFieldPlaces_aux_holds ℚ K).2.2 v).1
  refine Multiset.eq_zero_of_forall_notMem fun y hy => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y f0
  have : x ∈ (α v).bind (Polynomial.nthRoots (v.asIdeal.inertiaDeg (𝓞 ℚ))) := Multiset.mem_bind.2 ⟨y, hy, (Polynomial.mem_nthRoots f0).2 hx⟩
  rw [h0] at this
  exact Multiset.notMem_zero _ this

end GeneralLinearForms.LanglandsGroupStatements
