import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EulerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftFibres
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have := HeightOneSpectrum.one_lt_absNorm v
  simp only [q]; exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem ev_shift {k : Type} [Field k] [NumberField k] (m : Multiset (ℝ × Sys k)) (y : ℝ) (v : Pl k) :
    ev (m.map fun t => (t.1 + y, t.2)) v = (ev m v).map (· * ((q v ^ y : ℝ) : ℂ)) := by
  unfold ev
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr ?_
  intro t _
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro z _
  simp only [Function.comp]
  rw [Real.rpow_add (q_pos v)]
  push_cast
  ring

theorem res_shift (hpt : RecurrencesAndSeparation.St_pt) {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (y : ℝ) (e : Sys k) (w : Pl K) :
    res K (ev {(y, e)}) w = (res K e w).map (· * ((q w ^ y : ℝ) : ℂ)) := by
  have hq : q w = q (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k) := by
    have := ((hpt k K).2.1 w).1
    simp only [q]; rw [this]; push_cast; rfl
  unfold res ev
  rw [Multiset.singleton_bind, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro z _
  simp only [Function.comp]
  rw [mul_pow, hq, ← Real.rpow_natCast, ← Real.rpow_mul (q_pos _).le, mul_comm (_ : ℝ) y,
    Real.rpow_mul (q_pos _).le, Real.rpow_natCast]
  push_cast
  rfl

theorem main : RankinSelbergIntegrals.St_ok0 → IsobaricUniqueness.St_uniq → RecurrencesAndSeparation.St_pt → AutomorphicSumClosureProperties → LiftsOfSumsAreSums → InductionsOfSumsAreSums → CuspidalLiftHasNoShift → St_adj → St_fib := by
  intro hok hu hpt ha0 haR haI hls hadj k K _ _ _ _ _ T T' b hSt hOv hb
  have hb2 := hb b (Multiset.mem_singleton_self b)
  obtain ⟨m', hm', hev'⟩ := haI k K T T' b.2 hSt hOv ((ha0 K T').2.2.1 b.2 hb2.1)
  refine ((m'.map fun x' => (b.1, x'.2)).toFinset.finite_toSet.preimage
    (Subtype.val_injective.injOn)).subset ?_
  rintro ⟨⟨y, e⟩, hx⟩ ⟨m, hm, hev, hbm⟩
  have he := hx (y, e) (Multiset.mem_singleton_self _)
  obtain ⟨m0, hm0, hev0⟩ := haR k K T T' e hSt hOv ((ha0 k T).2.2.1 e he.1)
  have hm1 : IsSum satakeSystemTheory T' (m0.map fun t => (t.1 + y, t.2)) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
    exact hm0 s hs
  have hmm : m = m0.map fun t => (t.1 + y, t.2) := by
    refine hu satakeSystemTheory hok K T' _ _ hm hm1 ?_
    have : ∀ᶠ w in cofinite, w ∉ (T' : Set (Pl K)) := T'.finite_toSet.compl_mem_cofinite
    filter_upwards [this] with w hw
    have hw' : w ∉ T' := by simpa using hw
    rw [hev w hw', ev_shift, hev0 w hw', res_shift hpt]
  rw [hmm] at hbm
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hbm
  have ht0 : t.1 = 0 := hls k K T T' e m0 hOv he.1 hm0 hev0 t ht
  obtain ⟨-, x', hx', hxe⟩ := hadj k K T T' e m0 t m' hOv he.1 hm0 hev0 ht hm' hev'
  have hee : x'.2 = e := by
    funext v
    by_cases hv : v ∈ T
    · rw [(hm' x' hx').2 v hv]; exact (he.2 v hv).symm
    · exact hxe v hv
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨x', hx', by simp [hee, ht0]⟩

end GeneralLinearForms.Proofs₂.LiftFibres
