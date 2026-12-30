import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InducedPowerSums
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
namespace UnramifiedParameterInduction
theorem loc {x y : Pt} {s : CharactersWithLocalConditions.G} (h : Ov x y s) {f : ℕ} (hf : y.q = x.q ^ f)
    (h4 : (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k y.P) = 1) (φ : Par y) (u : Unr φ) :
    Unr (AutomorphicRepresentationsGL.indP x y s φ) ∧ SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.indP x y s φ) = (SymmetricPowerDeduction.Loc.sat φ).bind (nthRoots f) := by
  obtain ⟨f', f0, h1, h2, h3⟩ := h.exf weil
  obtain rfl : f' = f := Nat.pow_right_injective (weil.phi x).2.2.1 (h1.symm.trans hf)
  have key := fun a ha => induceIndecomposable_unramified weil h f0 h2 h3 h4 a ha
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨a, ha, hc⟩ := Multiset.mem_bind.1 hc
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hc
    exact (key a.1 (u a ha)).1 b hb
  · rw [SymmetricPowerDeduction.Loc.sat, SymmetricPowerDeduction.Loc.sat, AutomorphicRepresentationsGL.indP, Multiset.map_bind, Multiset.bind_map]
    refine Multiset.bind_congr fun a ha => AutomorphicRepresentationsGL.psum_inj fun k => ?_
    have n1 : (locOf y).ev a.1 ≠ 0 := norm_ne_zero_iff.1 (((u a ha).2.norm weil y).trans_ne one_ne_zero)
    have e : (((locOf y).q : ℝ) : ℂ) ^ (-(a.2 : ℂ)) = ((((locOf x).q : ℝ) : ℂ) ^ (-(a.2 : ℂ))) ^ f' := by
      show ((y.q : ℝ) : ℂ) ^ _ = (((x.q : ℝ) : ℂ) ^ _) ^ f'
      rw [Complex.ofReal_natCast, Complex.ofReal_natCast, h1, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
        Complex.cpow_nat_mul]
    have n2 : (((locOf x).q : ℝ) : ℂ) ^ (-(a.2 : ℂ)) ≠ 0 := fun e => q_ne weil x (by
      simpa [locOf] using ((Complex.cpow_eq_zero_iff _ _).1 e).1)
    rw [e]
    refine Eq.trans ?_ (CMBaseChange.pw_nthRoots f0 (mul_ne_zero n1 (pow_ne_zero _ n2)) k).symm
    have k2 := (key a.1 (u a ha)).2 k
    simp only [DirichletSeriesPositivity.trPow, Multiset.map_map, Function.comp_def, mul_pow] at k2 ⊢
    rw [Multiset.sum_map_mul_right, k2]
    split_ifs with d
    · rw [← pow_mul, Nat.mul_div_cancel' d, mul_assoc]
    · exact zero_mul _
end UnramifiedParameterInduction

theorem unramifiedParameterInduction_holds : UnramifiedParameterInduction₂ := by
  intro F K _ _ _ h inc φ v H
  have : IsScalarTower F K Qb := IsScalarTower.of_algebraMap_eq fun a => (inc a).symm
  have ov : ∀ w : Pl K, AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w ↔ w.under (𝓞 F) = v := fun w => by
    rw [AutomorphicRepresentationsGL.CM.over_iff h v w (ptV K w).ov, IsDedekindDomain.HeightOneSpectrum.ext_iff]
    change _ ↔ w.asIdeal.under (𝓞 F) = _
    rw [← show (ptV K w).P.under (𝓞 K) = w.asIdeal from (ptV K w).ov, Ideal.under_under]
  have key : ∀ w ∈ (AutomorphicRepresentationsGL.finite_placeLiesOver h v).toFinset,
      Unr (AutomorphicRepresentationsGL.indP (ptV F v) (ptV K w) (mv (ptV F v) (ptV K w)) (φ w)) ∧
      SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.indP (ptV F v) (ptV K w) (mv (ptV F v) (ptV K w)) (φ w)) =
        (SymmetricPowerDeduction.Loc.sat (φ w)).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) := fun w hw => by
    have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w := (AutomorphicRepresentationsGL.finite_placeLiesOver h v).mem_toFinset.1 hw
    obtain ⟨r, u⟩ := H w ((ov w).1 o)
    refine UnramifiedParameterInduction.loc (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o) ?_ ?_ (φ w) u
    · have : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← (ov w).1 o]; rfl⟩
      have := w.isPrime
      rw [(weil.phi _).2.2.2, (weil.phi _).2.2.2]
      exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
    · have := (ptV K w).max
      rw [← show (ptV K w).P.under (𝓞 K) = w.asIdeal from (ptV K w).ov, ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal,
        ← Subgroup.inf_relIndex_right (Gal K), inf_left_comm, inf_eq_left.2 (Gal_anti h)] at r
      exact r
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨w, hw, hc⟩ := Multiset.mem_sum.1 hc
    exact (key w hw).1 c hc
  · have e : {w : Pl K | w.under (𝓞 F) = v} = ((AutomorphicRepresentationsGL.finite_placeLiesOver h v).toFinset : Set _) := by
      ext w; simp [ov]
    rw [e, finsum_mem_coe_finset, ← Finset.sum_congr rfl fun w hw => (key w hw).2]
    exact map_sum (Multiset.mapAddMonoidHom _) _ _
end RamanujanSelberg
