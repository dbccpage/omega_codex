import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.CliffordTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PositiveDegreeCharacters
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Casimir
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Quaternions

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open Automorphic (IsChar)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Cuspidal
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)
open GaussianFoundations.Lie (S3)
open scoped Kronecker

namespace BoundedParameterInverseRoots
theorem exists_conjugation {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} (ρ : Param Γ n) : ∃ R : Γ →* Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, Continuous R ∧ (∀ g, R g⁻¹ = (R g)ᴴ) ∧
    (∀ g, (R g).trace = (trc ρ * star (trc ρ)) g) ∧ ∀ g k, R g *ᵥ (ρ k).val.vec = (ρ (g * k * g⁻¹)).val.vec := by
  have c := continuous_subtype_val.comp ρ.continuous
  refine ⟨⟨⟨fun g => (ρ g).valᴴᵀ ⊗ₖ (ρ g).val, by simp⟩, fun g k => by simp [mul_kronecker_mul]⟩, continuous_matrix fun i j => (c.matrix_elem _ _).star.mul (c.matrix_elem _ _),
    fun g => ?_, fun g => ?_, fun g k => ?_⟩ <;> simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  · rw [UnitaryCharacterTheory.inv, conjTranspose_kronecker]; rfl
  · rw [trace_kronecker, trace_transpose, trace_conjTranspose, mul_comm]; rfl
  · rw [kronecker_mulVec_vec, transpose_transpose, ← UnitaryCharacterTheory.inv, map_mul, map_mul]; rfl

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {φ : CompletionLanglandsSubgroup t → ℂ} {β : Multiset ℂ} {d : ℕ}

variable (t) in
def Inertia : Subgroup (WeilGroup.inertia p) := (CompletionLanglandsSubgroup t).comap ((MonoidHom.inl _ _).comp (Subgroup.subtype _))
def inl : Inertia t →* CompletionLanglandsSubgroup t := .mk' (fun τ => ⟨(τ.1.1, 1), τ.2⟩) fun _ _ => Subtype.ext (Prod.ext rfl (mul_one _).symm)
omit [NumberField K] in
theorem continuous_inl : Continuous (inl (t := t)) := ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _
omit [NumberField K] in
theorem spin_comm (c : S3) (τ : Inertia t) : spin c * inl τ = inl τ * spin c := Subtype.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) ((mul_one _).trans (one_mul _).symm))

variable (t) in
theorem exists_measure : CompactSpace (Inertia t) ∧ ∃ ν : Measure (Inertia t), IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant ∧ ∀ (φ : CompletionLanglandsSubgroup t → ℂ) (g : CompletionLanglandsSubgroup t),
    ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, Function.extend Subtype.val φ 0 (g.1 * (τ.1, 1)) ∂Measure.haar = ∫ τ, φ (g * inl τ) ∂ν := by
  have o : IsOpen (Inertia t : Set (WeilGroup.inertia p)) := (Uniq.isOpen_embeddingStabilizer t).preimage (continuous_subtype_val.prodMk continuous_const)
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) Measure.haar (f := (Inertia t).subtype) o.isOpenEmbedding_subtypeVal
  refine ⟨isCompact_iff_compactSpace.1 ((Inertia t).isClosed_of_isOpen o).isCompact, (Measure.haar (Inertia t : Set (WeilGroup.inertia p)))⁻¹ • Measure.haar.comap (Inertia t).subtype,
    ⟨?_⟩, inferInstance, fun φ g => ?_⟩
  · refine (congrArg (_ * ·) (((MeasurableEmbedding.subtype_coe o.measurableSet).comap_apply _ _).trans (congrArg _ (Subtype.coe_image_univ _)))).trans ?_
    exact ENNReal.inv_mul_cancel (o.measure_ne_zero _ ⟨1, one_mem _⟩) (measure_ne_top _ _)
  · rw [setAverage_eq, integral_smul_measure, ENNReal.toReal_inv]
    refine congrArg _ ((integral_subtype_comap o.measurableSet _).symm.trans ?_)
    exact congrArg _ (funext fun τ => Subtype.val_injective.extend_apply φ 0 (g * inl τ))

def wt (v : Pl K) (z : ℂ) : ℕ := ⌊-2 * Real.logb (q v) ‖z‖⌋₊
theorem norm_eq (h : HasHalfIntegralWeights (q v) β) {z : ℂ} (hz : z ∈ β) : ‖z‖ = q v ^ (-(wt v z : ℝ) / 2) := by
  obtain ⟨n, e⟩ := h z hz
  have := one_lt_q v
  rw [wt, e, Real.logb_rpow (by positivity) this.ne', show -2 * (-(n : ℝ) / 2) = n by ring, Nat.floor_natCast]
theorem wt_eq_zero (h : HasHalfIntegralWeights (q v) β) {z : ℂ} (hz : z ∈ β) : wt v z = 0 ↔ ‖z‖ = 1 := ⟨fun e => by simp [norm_eq h hz, e], fun e => by simp [wt, e]⟩
theorem sum_spinChar_at_zero (c : S3) : (β.map (sp (q v) 0 c)).sum = ((β.map fun z => spinChar (wt v z) c).sum : ℝ) := by
  rw [← ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp [sp, wt])
theorem spin_one : (β.map fun z => spinChar (wt v z) 1).sum = ((β.map (wt v)).sum + β.card : ℕ) := by
  simp [QuaternionForms.spinChar_at_one, Nat.cast_multiset_sum]

variable [RankinSelbergDefinitions.AdeleTopologyProperties K] [CompactSpace (Inertia t)] {ν : Measure (Inertia t)} [IsProbabilityMeasure ν] (hp : PlaceOf t v)
  (m : ∀ (g : CompletionLanglandsSubgroup t) (j : ℕ+), WeilGroup.deg g.1.1 = primeDegreeK v * j → ∫ τ, φ (g * inl τ) ∂ν = (β.map (sp (q v) j g.1.2)).sum)
include hp m

theorem mean_zero (hφ : Eff φ) (h : HasHalfIntegralWeights (q v) β) (c : S3) : ∫ τ, φ (spin c * inl τ) ∂ν = (β.map (sp (q v) 0 c)).sum := by
  obtain ⟨_, ρ, rfl⟩ := hφ.rep
  obtain ⟨F, f, d, -⟩ := exists_frobenius hp
  obtain ⟨P, e⟩ := exists_mean_matrix ν (R := fun τ => (ρ (spin c * inl τ)).val) (continuous_subtype_val.comp (ρ.continuous.comp (continuous_const.mul continuous_inl)))
  refine (show _ = P.trace by simpa [trc] using e 1).trans (Pos.back_sum (ρ F) P β (fun z => z / ‖z‖) _ (fun z hz => ?_) fun j => ?_)
  · have : ‖z‖ ≠ 0 := by rw [norm_eq h hz]; have := one_lt_q v; positivity
    simp [div_self this]
  · have := m (F ^ (j : ℕ) * spin c) j (by rw [deg_mul, deg_pow, d, deg_spin, add_zero, mul_comm])
    have k : (F ^ (j : ℕ) * spin c : CompletionLanglandsSubgroup t).1.2 = c := (congrArg (· ^ (j : ℕ) * c) f).trans (by simp)
    rw [k] at this
    rw [← e]
    unfold sp at this ⊢
    simpa [trc, mul_assoc] using this

theorem count_one (hφ : Eff φ) (h : HasHalfIntegralWeights (q v) β) : β.count 1 = ip φ 1 := by
  obtain ⟨ι, s, a, g, one, b⟩ := UnitaryCharacterTheory.mean_mul_star_ip hφ eff_one
  rw [star_one, mul_one] at b
  obtain ⟨F, -, d, -⟩ := exists_frobenius hp
  have dp := primeDegreeK_pos v
  have ex i (hi : i ∈ s) := Well.exists_mul (Pairs.s_degrees K p t v hp) (F ^ (∑ i ∈ s, (WeilGroup.deg (g i).1.1).natAbs + 1) * g i) <| by
    have := Finset.single_le_sum (f := fun i => (WeilGroup.deg (g i).1.1).natAbs) (fun _ _ => Nat.zero_le _) hi
    rw [deg_mul, deg_pow, d, ← Nat.cast_mul]
    have := Nat.le_mul_of_pos_right (∑ i ∈ s, (WeilGroup.deg (g i).1.1).natAbs + 1) dp
    omega
  generalize F ^ (_ + 1) = x at ex
  choose! e he using ex
  have S (f : ℂ → ℂ) : (β.map f).sum = ∑ z : β, f z := by rw [← Multiset.map_univ]; rfl
  have cl := QuaternionForms.Spin.isClosed_top
  have cs := QuaternionForms.continuous_spinChar
  have cφ := hφ.choose_spec.continuous
  have ci := continuous_inl (t := t)
  have key (k : ℕ) : ∑ z : β, ((∑ i ∈ s, a i * ((z : ℂ) / ‖(z : ℂ)‖) ^ (e i : ℕ)) * if wt v z = 0 then 1 else 0) * ((z : ℂ) / ‖(z : ℂ)‖) ^ k = ip φ 1 := by
    have A (c : S3) : ∑ i ∈ s, ∑ z : β, a i * ((z : ℂ) / ‖(z : ℂ)‖) ^ (k + e i) * spinChar (wt v z) (c * (F ^ k * (x * g i)).1.2) = ip φ 1 := by
      have : ∫ τ, ∑ i ∈ s, a i * φ (spin c * (F ^ k * x) * g i * inl τ) ∂ν = ip φ 1 := by simp [b]
      rw [← this, integral_finsetSum _ fun i _ => QuaternionForms.Factors.integrable ν (by fun_prop)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_const_mul, mul_assoc (spin c), mul_assoc (F ^ k), m _ ⟨k + e i, by simp⟩ (by rw [deg_mul, deg_mul, deg_spin, deg_pow, d, he i hi]; simp; ring), S, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => mul_assoc ..
    have B := congrArg (integral (QuaternionForms.haarOn ⊤)) (funext A)
    rw [integral_finsetSum _ fun i _ => QuaternionForms.integrable_haarOn (by fun_prop),
      Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun z _ => QuaternionForms.integrable_haarOn (by fun_prop)] at B
    simp only [integral_const_mul, integral_complex_ofReal, QuaternionForms.integral_haarOn_mul_right (Subgroup.mem_top _), QuaternionForms.integral_spinChar, integral_const, probReal_univ, one_smul] at B
    rw [← B, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp; ring
  have := interp _ _ _ _ key fun z => if z = 1 then 1 else 0
  rw [ite_eq_left rfl, mul_one] at this
  apply Nat.cast_injective (R := ℂ)
  have ct (β : Multiset ℂ) : (β.count 1 : ℂ) = (β.map fun z => if 1 = z then 1 else 0).sum := by
    induction β using Multiset.induction_on <;> simp [Multiset.count_cons, add_comm, *]
  rw [← this, ct, S]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [wt_eq_zero h Multiset.coe_mem]
  by_cases z1 : (z : ℂ) = 1
  · simp [z1, one]
  · by_cases n : ‖(z : ℂ)‖ = 1 <;> simp [n, z1, Ne.symm z1]

omit hp m [RankinSelbergDefinitions.AdeleTopologyProperties K] [NumberField K] in
theorem noMonodromy [ν.IsMulLeftInvariant] (hφ : Eff φ) (h : ∀ c, ∫ τ, (φ * star φ) (spin c * inl τ) ∂ν = ∫ τ, (φ * star φ) (inl τ) ∂ν) : NoMonodromy φ := by
  obtain ⟨_, ρ, rfl⟩ := hφ.rep
  obtain ⟨R, cR, u, tr, act⟩ := exists_conjugation ρ
  have comm (c c' : S3) : ρ (spin c * spin c' * (spin c)⁻¹) = ρ (spin c') := Subtype.ext <| vec_inj.1 <| (act _ _).symm.trans <|
    fix_of_mean ν (R.comp inl) (cR.comp continuous_inl) (fun τ => by simp [u]) (by rw [← u, ← map_mul, inv_mul_cancel, map_one])
      (by simpa only [MonoidHom.comp_apply, ← map_mul, tr] using h c) fun τ => by rw [MonoidHom.comp_apply, act, ← spin_comm, mul_inv_cancel_right]
  have le : commutator S3 ≤ (ρ.toMonoidHom.comp spin).ker := Subgroup.commutator_le.2 fun c _ c' _ => by
    simpa [commutatorElement_def, mul_inv_eq_one] using comm c c'
  intro g g' e
  have : ρ (spin (g.1.2 * g'.1.2⁻¹)) = 1 := le (GaussianFoundations.Lie.S3.perfect ▸ trivial)
  rw [show g = spin (g.1.2 * g'.1.2⁻¹) * g' from Subtype.ext (Prod.ext (e.trans (one_mul _).symm) (inv_mul_cancel_right _ _).symm), trc, map_mul, this, one_mul, trc]
end BoundedParameterInverseRoots
open BoundedParameterInverseRoots

theorem s_roots {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} (hp : PlaceOf t v) : St_roots v t := by
  obtain ⟨_, ν, _, _, e⟩ := exists_measure t
  have m {φ : CompletionLanglandsSubgroup t → ℂ} {β} (h : Roots v φ β) (g : CompletionLanglandsSubgroup t) j hj := (e φ g).symm.trans (h.2 g g.2 j hj)
  refine ⟨fun d φ β hφ h => ?_, fun φ β hφ h => ?_, fun φ δ μ _ => clifford hp μ⟩
  · have z := mean_zero hp (m h) ⟨d, hφ⟩ h.1
    have le : (β.map (sp (q v) 0 1)).sum.re ≤ d := by
      rw [← z]
      exact (re_le_norm _).trans ((norm_integral_le_of_norm_le_const (.of_forall fun τ => hφ.norm_le _)).trans_eq (by simp))
    refine ⟨?_, le, count_one hp (m h) ⟨d, hφ⟩ h.1, fun c => ?_⟩
    · rw [sum_spinChar_at_zero, ofReal_re, spin_one, Nat.cast_le] at le
      refine ⟨by omega, fun x hx => ⟨_, ?_, norm_eq h.1 hx⟩⟩
      have := Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩
      have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (wt v) hx)
      omega
    · rw [← z, ← e]
      simp [spin]
  · have z := mean_zero hp (m h) (hφ.mul hφ.star) h.1
    refine ⟨fun n x hx => ?_, fun n => noMonodromy (ν := ν) hφ fun c => ?_⟩
    · have a := z S3.I
      simp only [Pi.mul_apply, Pi.star_apply, fun τ => n (spin S3.I * inl τ) (spin 1 * inl τ) rfl] at a
      have b := (z 1).symm.trans a
      rw [sum_spinChar_at_zero, sum_spinChar_at_zero, ofReal_inj, spin_one] at b
      have c := Multiset.sum_map_le_sum_map (s := β) (fun z => spinChar (wt v z) S3.I) (fun _ => (1 : ℝ)) fun z _ => by
        rw [QuaternionForms.spinChar_of_re_eq_zero rfl]
        split_ifs
        exacts [(le_abs_self _).trans (abs_neg_one_pow _).le, zero_le_one]
      rw [← b, Multiset.map_const', Multiset.sum_replicate, nsmul_one, Nat.cast_le] at c
      have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (wt v) hx)
      exact (wt_eq_zero h.1 hx).1 (by omega)
    · have k c : (β.map (sp (q v) 0 c)).sum = (β.map 1).sum := congrArg _ (Multiset.map_congr rfl fun x hx => by simp [sp, n x hx, QuaternionForms.spinChar_zero])
      simpa only [map_one, one_mul] using (z c).trans ((k c).trans ((z 1).trans (k 1)).symm)

end GeneralLinearForms.LocalBijection
