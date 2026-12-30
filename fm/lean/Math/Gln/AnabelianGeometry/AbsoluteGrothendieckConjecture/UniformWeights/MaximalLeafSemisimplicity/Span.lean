import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.FiltrationGeneration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.JetFunctionals.GroupLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.SemisimpleLeafModule

namespace AbsoluteGrothendieck.UniformWeights.LA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries
  Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem th_nsmul_eq_pow₂ (n : ℕ) (a : Fin h → ℤ_[p]) : th p (n • a) = th p a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, OpenGroupFoxCalculus.binomialMonomial_zero]
  | succ n ih => rw [succ_nsmul, OpenGroupFoxCalculus.binomialMonomial_add, ih, pow_succ]

theorem shift_th_eq_of_constantCoeff_eq_zero {ζ : Fin h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {a : Fin h → ℤ_[p]}
    (ha : constantCoeff (iwasawaShiftRingHom hζ (th p a - 1)) = 0) : iwasawaShiftRingHom hζ (th p a) = zA p (th p a) := by
  obtain ⟨k, c, hc⟩ := exists_rootOfUnity_shift_groupElement hζ
  rw [shZ_apply, (hc a).2.2, map_sub, map_mul, constantCoeff_C, constantCoeff_map, constantCoeff_groupElement, map_one, mul_one,
    map_one, sub_eq_zero] at ha
  rw [shZ_apply, (hc a).2.1, ha, map_one, one_mul]

theorem functional_eq_zero_of_vanish_on_pow_dvd {ζ : Fin h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {n : ℕ}
    (hn : ∀ a : Fin h → ℤ_[p], (∀ i, (p : ℤ_[p]) ^ n ∣ a i) → constantCoeff (iwasawaShiftRingHom hζ (th p a - 1)) = 0)
    (ν : padicComplexPowerSeries p h →ₗ[ℂ_[p]] ℂ_[p]) (j : ℕ) (hj : ∀ f : padicComplexPowerSeries p h, (j : ℕ∞) ≤ order f → ν f = 0)
    (hν : ∀ a : Fin h → ℤ_[p], (∀ i, (p : ℤ_[p]) ^ n ∣ a i) → ν (iwasawaShiftRingHom hζ (th p a)) = 0) (f : padicComplexPowerSeries p h) :
    ν f = 0 := by
  classical
  let S := Submodule.span ℂ_[p] {g | ∃ a : Fin h → ℤ_[p], (∀ i, (p : ℤ_[p]) ^ n ∣ a i) ∧ g = iwasawaShiftRingHom hζ (th p a)}
  have h1 : (1 : padicComplexPowerSeries p h) ∈ S := Submodule.subset_span ⟨0, fun i => dvd_zero _, by
    simp only [OpenGroupFoxCalculus.binomialMonomial_zero, map_one]⟩
  have hb : ∀ (x : padicComplexPowerSeries p h) (N : ℕ), ∃ g, (1 + x) ^ N = 1 + (N : padicComplexPowerSeries p h) * x + x * x * g := fun x N => by
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨g + N + x * g, by rw [pow_succ, hg]; push_cast; ring⟩
  obtain ⟨s, hs, es⟩ := exists_mem_le_order_sub (fun _ => S) h1 (fun _ _ x hx y hy => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨b, hb, rfl⟩ := hy
          exact Submodule.subset_span ⟨a + b, fun i => dvd_add (ha i) (hb i), by rw [OpenGroupFoxCalculus.binomialMonomial_add, map_mul]⟩
        | zero => rw [mul_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
        | smul c x _ hx => rw [mul_smul_comm]; exact S.smul_mem _ hx
      | zero => rw [zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul c x _ hx => rw [smul_mul_assoc]; exact S.smul_mem _ hx)
    (fun _ _ _ => le_rfl) (fun i => by
      have hd : ∀ l, (p : ℤ_[p]) ^ n ∣ ((p ^ n : ℕ) • (Pi.single i 1 : Fin h → ℤ_[p])) l := fun l => by
        rw [Pi.smul_apply, nsmul_eq_mul]; push_cast; exact dvd_mul_right _ _
      have hN : ((p ^ n : ℕ) : ℂ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      obtain ⟨g, hg⟩ := hb (X i) (p ^ n)
      refine ⟨((p ^ n : ℕ) : ℂ_[p])⁻¹ • (iwasawaShiftRingHom hζ (th p ((p ^ n : ℕ) • Pi.single i 1)) - 1),
        S.smul_mem _ (sub_mem (Submodule.subset_span ⟨_, hd, rfl⟩) h1), ?_⟩
      rw [shift_th_eq_of_constantCoeff_eq_zero hζ (hn _ hd), th_nsmul_eq_pow₂, map_pow, zA_th_single_eq_one_add_X, hg, smul_eq_C_mul]
      have e1 : (C ((p ^ n : ℕ) : ℂ_[p])⁻¹ : padicComplexPowerSeries p h) * ((p ^ n : ℕ) : padicComplexPowerSeries p h) = 1 := by
        rw [← map_natCast (C : ℂ_[p] →+* padicComplexPowerSeries p h), ← map_mul, inv_mul_cancel₀ hN, map_one]
      have e2 : (X i : padicComplexPowerSeries p h) - C ((p ^ n : ℕ) : ℂ_[p])⁻¹ * (1 + ((p ^ n : ℕ) : padicComplexPowerSeries p h) * X i + X i * X i * g - 1) =
          X i * X i * (-(C ((p ^ n : ℕ) : ℂ_[p])⁻¹ * g)) := by linear_combination (-(X i : padicComplexPowerSeries p h)) * e1
      have o1 : (1 : ℕ∞) ≤ order (X i : padicComplexPowerSeries p h) := one_le_order_iff_constCoeff_eq_zero.2 (by simp)
      rw [e2]
      refine le_trans ?_ (le_self_add.trans le_order_mul)
      exact le_trans (by norm_num) ((add_le_add o1 o1).trans le_order_mul)) 0 f (by simp) j
  have h0 : ν s = 0 := by
    have : S ≤ LinearMap.ker ν := Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact hν a ha)
    exact this hs
  have := hj _ es
  rwa [map_sub, h0, sub_zero] at this

theorem form_single_one₅ (c : Fin h → ℂ_[p]) (l : Fin h) : form c (Pi.single l 1) = c l := by
  simp [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)]

theorem exists_le_order_sub_onL_mem {m : ℕ} {b : Fin (m + 1) → Fin h → ℂ_[p]} (hb : LinearIndependent ℂ_[p] b) (k : ℕ) (f : PS m ℂ_[p])
    (hf : f ∈ KoszulLine.k1_J m ℂ_[p] k) (j : ℕ) : ∃ y : padicComplexPowerSeries p h, (k : ℕ∞) ≤ order y ∧
      f - onL (RingHom.id _) (fun i a => form (b i) a) y ∈ KoszulLine.k1_J m ℂ_[p] j := by
  classical
  let S : ℕ → Submodule ℂ_[p] (PS m ℂ_[p]) := fun k =>
    { carrier := {g | ∃ y : padicComplexPowerSeries p h, (k : ℕ∞) ≤ order y ∧ g = onL (RingHom.id _) (fun i a => form (b i) a) y}
      add_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨y + z, (le_min hy hz).trans min_order_le_add, (onL_add _ _ _ _).symm⟩
      zero_mem' := ⟨0, by simp, (onL_zero _ _).symm⟩
      smul_mem' := by
        rintro c _ ⟨y, hy, rfl⟩
        exact ⟨C c * y, (hy.trans le_add_self).trans le_order_mul, by
          rw [onL_mul, onL_C, smul_eq_C_mul]; rfl⟩ }
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℂ_[p] b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c hc => funext (Fintype.linearIndependent_iff.1 hb c hc))
  have hgb : ∀ i, g (b i) = Pi.single i 1 := fun i => by
    have := LinearMap.congr_fun hg (Pi.single i 1)
    simpa using this
  obtain ⟨_, ⟨y, hy, rfl⟩, es⟩ := exists_mem_le_order_sub S ⟨1, by simp, (onL_one _ _).symm⟩ (by
      rintro a c _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact ⟨y * z, le_trans (by push_cast; exact add_le_add hy hz) le_order_mul, (onL_mul _ _ _ _).symm⟩)
    (by
      rintro a c hac _ ⟨y, hy, rfl⟩
      exact ⟨y, le_trans (by exact_mod_cast hac) hy, rfl⟩)
    (fun i => ⟨X i, ⟨∑ l, C (g (Pi.single l 1) i) * logOneAddX₂ p l, by
      rw [Nat.cast_one, one_le_order_iff_constCoeff_eq_zero]
      simp [AbsoluteGrothendieck.W71.Sn.constantCoeff_log_coordinate], by
      rw [leafRestriction_sum_log]
      have e : ∀ i', ∑ l, (RingHom.id ℂ_[p]) (g (Pi.single l 1) i) * form (b i') (Pi.single l 1) =
          if i = i' then 1 else 0 := fun i' => by
        have h1 : b i' = ∑ l, b i' l • (Pi.single l 1 : Fin h → ℂ_[p]) := by
          funext s; simp [Finset.sum_apply, Pi.single_apply]
        have h2 := congrFun (hgb i') i
        rw [h1, map_sum] at h2
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply i'] at h2
        simp only [form_single_one₅, RingHom.id_apply, mul_comm (g _ _)]
        exact h2
      simp only [e]
      simp [apply_ite (C : ℂ_[p] →+* PS m ℂ_[p])]⟩, by simp⟩) k f ((KoszulLine.k1_ord_iff k f).2 hf) j
  exact ⟨y, hy, (KoszulLine.k1_ord_iff j _).1 es⟩

end
end AbsoluteGrothendieck.UniformWeights.LA
