import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.TorsionPointValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.DualCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.TorsionTranslation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.DivisionByVariable

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free AbsoluteGrothendieck.ConstantClassPlane.Line Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem eventually_le_r_atEveryPrime (D : PBAtEveryPrime p h) (r0 : ℝ) : ∃ n0 : ℕ, ∀ n, n0 ≤ n → r0 ≤ D.r n := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hκ : 0 < ‖D.cr‖ := norm_pos_iff.2 D.planeConstantNeZero
  obtain ⟨n0, h0⟩ := pow_unbounded_of_one_lt (r0 / ‖D.cr‖) hp
  exact ⟨n0, fun n hn => ((div_lt_iff₀ hκ).1 h0).le.trans (D.lp_r_mono hn)⟩

theorem hol_res0_of_A_atEveryPrime (D : PBAtEveryPrime p h) {f : IteratedPowerSeries D.K} (hf : ∀ n, D.A n D.F f) : Hol D.β (restrictYZero f) := fun r hr => by
  obtain ⟨n, hn⟩ := eventually_le_r_atEveryPrime D r
  have h1 := D.holomorphic_restrictYZero_of_levelRing (D.levelRing_mono_subfield n le_top (hf n))
  exact ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 _ (D.r_pos n) _ _ h1 h1).2.2.2 r hr (hn n le_rfl)

theorem hol_derivative_atEveryPrime (D : PBAtEveryPrime p h) {f : PowerSeries D.K} (hf : Hol D.β f) :
    Hol D.β (PowerSeries.derivative (R := D.K) f) := fun r hr =>
  ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 r hr _ _ (hf r hr) (hf r hr)).2.2.1

theorem hol_es_beta_atEveryPrime (D : PBAtEveryPrime p h) (a : Fin h → ℤ_[p]) : Hol D.β (es (D.β a)) := fun _ _ =>
  ⟨{a}, fun _ => 1, by simp, fun _ _ => W72.conv_one⟩

theorem val_res0_eq_co_torsionTranslation_atEveryPrime (D : PBAtEveryPrime p h) {ψ : AddChar (Fin h → ℤ_[p]) D.K} (hT : Tors D.β ψ) : ∃ n0 : ℕ, ∀ n, n0 ≤ n →
    (∀ a, D.InLevelSublattice n a → ψ a = 1) ∧ ∀ f, D.A n ⊤ f → Hol D.β (restrictYZero f) →
      val D.β ψ (restrictYZero f) = co (torsionTranslateAtEveryPrime D n ψ f) 0 0 ∧
      val D.β ψ (PowerSeries.derivative (R := D.K) (restrictYZero f)) = co (torsionTranslateAtEveryPrime D n ψ f) 1 0 := by
  obtain ⟨-, h2, -, h4, -⟩ := D.hFun D.K D.io h D.β D.io_norm D.β_lin
  obtain ⟨⟨r0, hz⟩, hv, -, -, -, he⟩ := h2 ψ hT
  obtain ⟨n0, h0⟩ := eventually_le_r_atEveryPrime D r0
  refine ⟨n0, fun n hn => ?_⟩
  have hr := D.r_pos n
  have hval := fun F (hF : Hol D.β F) T g (hR : Rep D.β (D.r n) F T g) =>
    W72.TorsionTranslation.val_eq_sum_of_rep hz hF (hv F hF) (h0 n hn) hr hR
  have hψ : ∀ a, D.InLevelSublattice n a → ψ a = 1 := fun a ha => by
    rw [← he a, hval _ (hol_es_beta_atEveryPrime D a) {0} (fun _ => es (D.β a))
      ⟨by simp [D.lp_β0.1, expSeries_zero₅], fun _ _ => h4 _ _ hr ha⟩]
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, D.coeff_scaledExp_eq_pow_div_factorial]
  refine ⟨hψ, fun f ⟨T, g, hg⟩ hf => ?_⟩
  have hc := fun a ha => converges_restrictYZero_of_twoVarTate hr (D.ρ_pos n) (hg.2 a ha).1
  have e : restrictYZero f = ∑ a ∈ T, es (D.β a) * restrictYZero (g a) := by
    rw [hg.1, map_sum]
    simp only [map_mul, restrictYZero_planeExp]
  obtain ⟨c0, c1, -⟩ := co_torsionTranslation_eq_sum_atEveryPrime D hψ hg
  constructor
  · rw [c0, hval _ hf T _ ⟨e, hc⟩]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_restrictYZero]
  · rw [c1, hval _ (hol_derivative_atEveryPrime D hf) T
      (fun a => PowerSeries.derivative (R := D.K) (restrictYZero (g a)) + PowerSeries.C (D.β a) * restrictYZero (g a))
      ⟨by
        rw [e, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Derivation.leibniz, derivative_expSeries₂, smul_eq_mul, smul_eq_mul]
        ring,
      fun a ha => W72.conv_add hr.le (W72.conv_deriv hr (hc a ha)) (W72.conv_mul hr.le (W72.conv_C _) (hc a ha))⟩]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, PowerSeries.coeff_C_mul, coeff_restrictYZero,
      PowerSeries.coeff_derivative, zero_add, Nat.cast_zero, mul_one]

theorem exists_torsion_char_val_cusp_ne_zero_atEveryPrime (D : PDcAtEveryPrime p h R) : ∃ ψ : AddChar (Fin h → ℤ_[p]) D.K, Tors D.β ψ ∧
    ∃ k, val D.β ψ (restrictYZero (D.cu k)) ≠ 0 := by
  classical
  obtain ⟨ha, ⟨la, h1, h2⟩, -⟩ := exists_dual_cycles_atEveryPrime D
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨n, hn⟩ : ∃ n, PadicInt.toZModPow n (D.ca i) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hi (PadicInt.ext_of_toZModPow.1 fun n => by rw [h0 n, Pi.zero_apply, map_zero])
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot D.K (p ^ n)
  obtain ⟨e, e1, e2, -⟩ := PointsSpecialisationsForms.Hv.exists_addChar_padicInt_of_pow_eq_one (p := p) hζ.pow_eq_one
  let ψ : AddChar (Fin h → ℤ_[p]) D.K := e.compAddMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin h => ℤ_[p]) i)
  have hT : Tors D.β ψ := ⟨⟨n, fun a => e1 _⟩, fun a h0 => by
    rw [D.β_inj (h0.trans D.lp_β0.1.symm), AddChar.map_zero_eq_one]⟩
  refine ⟨ψ, hT, ?_⟩
  by_contra h0
  push Not at h0
  obtain ⟨hR, h3, -⟩ := D.hFun D.K D.io h D.β D.io_norm D.β_lin
  obtain ⟨-, -, hv, hC, -, he⟩ := h3 ψ hT
  have hH : ∀ r, Hol D.β (restrictYZero (la r * D.cu r)) := fun r =>
    hol_res0_of_A_atEveryPrime D.toPBAtEveryPrime fun n => D.lp_A_mul le_rfl (h1 n r) (D.cuspVectorBounded n r).1
  have hs : ∀ s : Finset (Fin R), Hol D.β (∑ r ∈ s, restrictYZero (la r * D.cu r) + 1) ∧
      val D.β ψ (∑ r ∈ s, restrictYZero (la r * D.cu r) + 1) = 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa [D.lp_β0.1, expSeries_zero₅] using hol_es_beta_atEveryPrime D.toPBAtEveryPrime 0, by simpa using hC 1⟩
    | insert r s hr ih =>
      rw [Finset.sum_insert hr, add_assoc]
      refine ⟨fun t ht => (hR t ht _ _ (hH r t ht) (ih.1 t ht)).1, ?_⟩
      rw [(hv _ _ (hH r) ih.1).1, ih.2, map_mul, (hv _ _ (hol_res0_of_A_atEveryPrime D.toPBAtEveryPrime fun n => h1 n r)
        (hol_res0_of_A_atEveryPrime D.toPBAtEveryPrime fun n => (D.cuspVectorBounded n r).1)).2, h0, mul_zero, zero_add]
  have h4 := (hs Finset.univ).2
  rw [← map_sum, h2, map_sub, map_one, sub_add_cancel, PBAtEveryPrime.br, restrictYZero_planeExp, he] at h4
  have h5 : ζ ^ (PadicInt.toZModPow n (D.ca i)).val = 1 := (e2 _).symm.trans h4
  exact hn ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).1 h5) (ZMod.val_lt _)))

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
