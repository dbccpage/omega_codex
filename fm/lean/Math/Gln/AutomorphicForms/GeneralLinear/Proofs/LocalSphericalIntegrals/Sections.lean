import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSphericalSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool} {θ : ℤ}

theorem od_integer_unit_eq_zero (u : (v.adicCompletionIntegers k)ˣ) : od ((u.val : kv v)) = 0 := by
  have h1 : Valued.v (u.val : kv v) ≤ 1 := u.val.2
  have h2 : Valued.v ((u⁻¹).val : kv v) ≤ 1 := (u⁻¹).val.2
  have h3 : Valued.v (u.val : kv v) * Valued.v ((u⁻¹).val : kv v) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have h4 : Valued.v (u.val : kv v) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : _) = Valued.v (u.val : kv v) * Valued.v ((u⁻¹).val : kv v) := h3.symm
      _ ≤ Valued.v (u.val : kv v) * 1 := by gcongr
      _ = _ := mul_one _
  simp [od, h4]

theorem order_det_eq_zero_of_mem_integralGL (x : GL (Fin n) (kv v)) (hx : x ∈ KO v n) : od (GeneralLinearGroup.det x).val = 0 := by
  obtain ⟨y, rfl⟩ := hx
  have : (GeneralLinearGroup.det (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype y)).val
      = (((GeneralLinearGroup.det y)).val : kv v) := by
    simp only [GeneralLinearGroup.map, GeneralLinearGroup.val_det_apply, Units.coe_map, MonoidHom.coe_coe, RingHom.mapMatrix_apply]
    exact ((v.adicCompletionIntegers k).subtype.map_det y.val).symm
  rw [this]; exact od_integer_unit_eq_zero _

theorem wd (hP : SpinorGroup.ParabolicSubgroupProperties (kv v) n d) (hK : KvApi v n d θ)
    (hm : ∀ c c' : (kv v)ˣ, od (c * c').val = od c.val + od c'.val) (ε Y : ℂ)
    {ω : GL (Fin n) (kv v) → ℂ} (hω : ∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g) (a a' : ParabolicCoordinates d n (kv v))
    (κ κ' : SpinorGL (kv v) n) (r r' : ℤ) (h1 : Kv θ r κ) (h2 : Kv θ r' κ') (e : pp a * κ = pp a' * κ') :
    ε ^ (2 * od a.2.1.val + r) * Y ^ od (GeneralLinearGroup.det a.2.2).val * ω a.2.2 =
      ε ^ (2 * od a'.2.1.val + r') * Y ^ od (GeneralLinearGroup.det a'.2.2).val * ω a'.2.2 := by
  have e1 : pp (parabolicCoordinatesMul ((-act a'.2.2⁻¹ a'.1, a'.2.1⁻¹, a'.2.2⁻¹) : ParabolicCoordinates d n (kv v)) a) = κ' * κ⁻¹ := by
    rw [hP.mul.2, ← hP.inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_assoc, mul_inv_cancel, mul_one]
  have k1 : Kv θ (r' + -r) (κ' * κ⁻¹) := (hK.mul r' (-r) κ' κ⁻¹ h2).1 (hK.mul r r κ κ h1).2.1
  rw [← e1] at k1
  obtain ⟨p1, p2, -⟩ := hK.par _ _ k1
  simp only [parabolicCoordinatesMul] at p1 p2
  have o1 : od ((1 : (kv v)ˣ)).val = 0 := by have := hm 1 1; rw [mul_one] at this; linarith
  have o2 : od (a'.2.1⁻¹).val + od a'.2.1.val = 0 := by rw [← hm, inv_mul_cancel, o1]
  rw [hm] at p1
  have q1 : a.2.2 = a'.2.2 * (a'.2.2⁻¹ * a.2.2) := by group
  have q2 : ω a.2.2 = ω a'.2.2 := by rw [q1]; exact hω _ p2 _
  have q3 : od (GeneralLinearGroup.det a.2.2).val = od (GeneralLinearGroup.det a'.2.2).val := by
    conv_lhs => rw [q1, map_mul, hm, order_det_eq_zero_of_mem_integralGL _ p2, add_zero]
  have q4 : 2 * od a.2.1.val + r = 2 * od a'.2.1.val + r' := by linarith
  rw [q2, q3, q4]

theorem loc (hK : KvApi v n d θ) (F : SpinorGL (kv v) n → ℂ)
    (hF : ∀ g ∈ SpinorNormaliser _ n d, ∀ κ ∈ SpinorNormaliser _ n d, Kv θ 0 κ → F (g * κ) = F g) : ContinuousOn F (SpinorNormaliser (kv v) n d) := by
  intro g hg
  have hU : {g' : SpinorGL (kv v) n | Kv θ 0 (g⁻¹ * g')} ∈ 𝓝 g := by
    refine IsOpen.mem_nhds ((hK.top 0).1.preimage (continuous_const_mul g⁻¹)) ?_
    simpa using hK.one
  refine (continuousWithinAt_const (b := F g)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with g' h1 h2
  have := hF g hg (g⁻¹ * g') ((SpinorNormaliser _ n d).mul_mem ((SpinorNormaliser _ n d).inv_mem hg) h2) h1
  rwa [mul_inv_cancel_left] at this

theorem main : AdelicAnalysis.St_cmp → SpinorGroup.AllParabolicSubgroupProperties → LocalHaarMeasureProperties → LocalSphericalDataStatement → St_sec := by
  intro _ hpp hmu hkv k _ _ v n d θ ε Y _ _
  refine ⟨fun ω hω => ?_, fun F hF => loc (hkv k v n d θ) F hF⟩
  refine ⟨fun g => if h : ∃ (a : ParabolicCoordinates d n (kv v)) (κ : SpinorGL (kv v) n) (r : ℤ), Kv θ r κ ∧ g = pp a * κ then
    ε ^ (2 * od h.choose.2.1.val + h.choose_spec.choose_spec.choose) *
      Y ^ od (GeneralLinearGroup.det h.choose.2.2).val * ω h.choose.2.2 else 0, ?_⟩
  intro a κ r _ hκ
  have h : ∃ (a' : ParabolicCoordinates d n (kv v)) (κ' : SpinorGL (kv v) n) (r' : ℤ), Kv θ r' κ' ∧ pp a * κ = pp a' * κ' := ⟨a, κ, r, hκ, rfl⟩
  simp only [dif_pos h]
  have hs := h.choose_spec.choose_spec.choose_spec
  exact (wd (hpp (kv v) n d) (hkv k v n d θ) (fun c c' => ((hmu k v).2.2.2.1 c).2.2.2.2 c') ε Y hω a _ κ _ r _ hκ hs.1 hs.2).symm

end GeneralLinearForms.Proofs₂.LocalSphericalSections
