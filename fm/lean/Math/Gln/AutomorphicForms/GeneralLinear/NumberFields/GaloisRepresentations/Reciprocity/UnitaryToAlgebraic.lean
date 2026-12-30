import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs

open Filter RamanujanSelberg
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem s_join (K : Type) [Field K] [NumberField K] : St_join K := by
  intro s α n a m h
  choose Y u _ hs hi using h
  choose l hi w using hi
  let e := (finSigmaFinEquiv (n := fun i => (Y i).r)).symm
  refine ⟨⟨_, fun k => (Y (e k).1).f (e k).2, fun k => -(a (e k).1 / 2 + m)⟩, (eventually_all.2 hs).mono fun v hv => ?_, fun τ => ?_⟩
  · choose b hb eb using hv
    refine ⟨fun k => b (e k).1 (e k).2, fun k => hb _ _, ?_⟩
    have q0 : 0 < q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
    refine .trans ?_ (e.sum_comp fun p => (b p.1 p.2).map fun z => z * ((q v ^ (-(-((a p.1 : ℝ) / 2 + m))) : ℝ) : ℂ)).symm
    rw [Fintype.sum_sigma, shift, Finset.sum_apply, ← Multiset.coe_mapAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scale, eb i, ← Multiset.coe_mapAddMonoidHom, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    have : q v ^ (-(-((a i : ℝ) / 2 + m))) = √(q v) ^ a i * q v ^ m := by
      rw [neg_neg, Real.rpow_add q0, Real.rpow_intCast, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]
      congr 2
      ring
    rw [this, u i k]
    simp only [Function.comp, neg_zero, Real.rpow_zero]
    push_cast
    ring
  · choose b hb eb using fun i => hi i τ
    refine ⟨_, ⟨fun k => b (e k).1 (e k).2, fun k => hb _ _, rfl⟩, fun z hz => ?_⟩
    obtain ⟨k, -, hz⟩ := Multiset.mem_sum.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨h, -, rfl⟩ := w (e k).1 τ y (by
      rw [eb]
      exact Multiset.mem_sum.2 ⟨_, Finset.mem_univ _, Multiset.mem_map.2 ⟨y, hy, by simp [u _ _]⟩⟩)
    exact ⟨h - a (e k).1 - m, by push_cast; ring⟩

end GeneralLinearForms.Reciprocity
