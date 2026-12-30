import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerProducts.Shift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergShiftIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.RankinSelbergIntegrals

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoles.St_eul → EulerProductPoles.AllFieldsEulerProductRules → CuspSystemsEqOffCharacterKernel := by
  intro hq _ hE Θ ok k _ _ S A B α u hA hB hα ⟨w, hwS, hw⟩ hor
  have api := ok.api k
  have E := hE k
  obtain ⟨n, hn, hcard⟩ := api.card S A hA
  have hp : ∀ v ∉ S, (A v).prod ≠ 0 := fun v hv h => by
    have := (api.nrm S A hA v hv).1
    rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨H1, u1, m1, d1, z1, e1, c1⟩ := ok.g3 k S A A hA hA
  obtain ⟨H2, u2, m2, d2, z2, e2, -⟩ := ok.g3 k S (tw B α) A (api.tw S B α hB hα) hA
  obtain ⟨H3, u3, m3, d3, z3, e3, c3⟩ := ok.g3 k S B A hB hA
  obtain ⟨H4, u4, m4, d4, z4, e4, c4⟩ := ok.g3 k S (tw A α) A (api.tw S A α hA hα) hA
  obtain ⟨rfl, c1'⟩ : m1 = 1 ∧ EqOff S A (tw A fun v => qs v (u1 * I)) := by
    rcases c1 with c | c
    · exact c
    · exact absurd (fun _ _ => rfl) c.2
  obtain rfl : u1 = 0 := by
    have : (n * u1 : ℝ) = 0 := (hq k).2.2 S _ fun v hv => by
      rw [← normPower_imaginary_pow, ← hcard v hv]
      exact pow_one_of _ _ (hp v hv) (c1' v hv)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (Nat.cast_eq_zero.1 h) hn.ne'
    · exact h
  have eL := E.mul S _ _ _ _ e1 (shift S _ _ u e2)
  have eR := E.mul S _ _ _ _ (shift S _ _ u e3) e4
  have hm : ∀ v ∉ S, ten (A v) (cj A v) + (ten (tw B α v) (cj A v)).map (· * qs v (u * I)) =
      (ten (B v) (cj A v)).map (· * qs v (u * I)) + ten (tw A α v) (cj A v) := by
    intro v hv
    rcases hor v hv with h | h
    · simp only [tw, h, mul_one, Multiset.map_id']
      exact add_comm _ _
    · have h' : A v = (B v).map (· * qs v (u * I)) := h
      rw [← multisetTensor_map_mul_left₂, ← multisetTensor_map_mul_left₂, ← h']
      congr 2
      simp only [tw, h', Multiset.map_map, Function.comp_def, mul_right_comm]
  have he : ∀ s : ℂ, 2 < s.re → H1 s / (s - 1 - (0 : ℝ) * I) ^ 1 * (H2 (s + u * I) / (s + u * I - 1 - u2 * I) ^ m2) =
      H3 (s + u * I) / (s + u * I - 1 - u3 * I) ^ m3 * (H4 s / (s - 1 - u4 * I) ^ m4) := by
    intro s hs
    refine HasProd.unique (eL s hs) ?_
    have := eR s hs
    convert this using 4 with v
    exact congrArg (fun x => eulerFactorPolynomial x (qs v.1 s)) (hm v.1 v.2)
  rcases pure H1 H2 H3 H4 u u2 u3 u4 m2 m3 m4 d1 d2 d3 d4 (z1 1 (by simp)) (z2 _ (by simp)) he with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rcases c3 with c | c
    · exact c.2
    · exact absurd c.1 a
  · rcases c4 with c | c
    · exfalso
      apply hw
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨n, hn, ?_⟩
      rw [← hcard w hwS]
      apply pow_one_of _ _ (hp w hwS)
      have := c.2 w hwS
      simpa [tw, qs, Multiset.map_map, Function.comp_def] using this
    · exact absurd c.1 a

end GeneralLinearForms.Proofs₂.RankinSelbergShiftIdentities
