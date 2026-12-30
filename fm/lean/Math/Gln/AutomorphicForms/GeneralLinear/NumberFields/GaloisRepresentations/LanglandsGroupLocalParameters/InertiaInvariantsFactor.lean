import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Steps
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Char

open NumberField Filter Complex RamanujanSelberg Matrix Topology MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open GaussianFoundations.Lie (S3)
open scoped ComplexConjugate

namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace Factor
theorem mean_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (S : Subgroup G) (o : IsOpen (S : Set G)) {n : ℕ} (ρ : G → LocalLanglandsTheory.Mat n) (mul : ∀ g ∈ S, ∀ h ∈ S, ρ (g * h) = ρ g * ρ h)
    (un : ∀ g ∈ S, (ρ g)ᴴ * ρ g = 1) (c : ContinuousOn ρ S) (E : LocalLanglandsTheory.Mat n) (h1 : Eᴴ = E) (h2 : E * E = E)
    (h3 : ∀ X : LocalLanglandsTheory.Mat n, E * X = X ↔ ∀ τ ∈ S, ρ τ * X = X) (A : LocalLanglandsTheory.Mat n) : ⨍ τ in (S : Set G), (A * ρ τ).trace ∂μ = (A * E).trace := by
  have k : IsCompact (S : Set G) := (S.isClosed_of_isOpen o).isCompact
  have ms : MeasurableSet (S : Set G) := o.measurableSet
  have int (f : G → ℂ) (hf : ContinuousOn f S) : IntegrableOn f S μ := hf.integrableOn_compact' k ms
  have ent (B : LocalLanglandsTheory.Mat n) (i j) : ContinuousOn (fun τ => (B * ρ τ) i j) S :=
    (show Continuous fun X : LocalLanglandsTheory.Mat n => (B * X) i j by fun_prop).comp_continuousOn c
  have ent' (i j) : ContinuousOn (fun τ => ρ τ i j) S := by simpa using ent 1 i j
  let Q : LocalLanglandsTheory.Mat n := of fun i j => ⨍ τ in (S : Set G), ρ τ i j ∂μ
  have L (B : LocalLanglandsTheory.Mat n) (i j) : (B * Q) i j = ⨍ τ in (S : Set G), (B * ρ τ) i j ∂μ := by
    simp only [Matrix.mul_apply, Q, of_apply, setAverage_eq]
    rw [integral_finsetSum _ fun l _ => (int _ (ent' l j)).const_mul _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, mul_smul_comm]
  have inv : ∀ σ ∈ S, ρ σ * Q = Q := fun σ hσ => by
    ext i j
    rw [L]
    simp only [Q, of_apply, setAverage_eq]
    congr 1
    rw [← integral_indicator ms, ← integral_indicator ms, ← integral_mul_left_eq_self (Set.indicator S fun τ => ρ τ i j) σ]
    congr 1
    funext τ
    by_cases h : τ ∈ S
    · rw [Set.indicator_of_mem (show τ ∈ (S : Set G) from h), Set.indicator_of_mem (show σ * τ ∈ (S : Set G) from mul_mem hσ h), mul σ hσ τ h]
    · rw [Set.indicator_of_notMem (show τ ∉ (S : Set G) from h), Set.indicator_of_notMem (show σ * τ ∉ (S : Set G) from fun k => h ((S.mul_mem_cancel_left hσ).1 k))]
  have right : ∀ τ ∈ S, E * ρ τ = E := fun τ hτ => by
    have a : (ρ τ)ᴴ * E = E := by
      conv_lhs => rw [← (h3 E).1 h2 τ hτ, ← Matrix.mul_assoc, un τ hτ, Matrix.one_mul]
    simpa [h1] using congrArg conjTranspose a
  have eq : E = Q := by
    rw [← (h3 Q).2 inv]
    ext i j
    rw [L, setAverage_congr_fun ms (g := fun _ => E i j) (.of_forall fun τ h => by rw [right τ h]),
      setAverage_const (o.measure_pos μ ⟨1, one_mem S⟩).ne' (measure_ne_top _ _)]
  rw [eq]
  simp only [trace, diag_apply, L, setAverage_eq]
  rw [integral_finsetSum _ fun l _ => int _ (ent A l l), Finset.smul_sum]

theorem spin (c : S3) (z : ℂ) (h : (S3.equivSU2 c).val = !![z, 0; 0, conj z]) (n : ℕ) :
    (spinChar n c : ℂ) = ∑ i ∈ Finset.range (n + 1), z ^ i * conj z ^ (n - i) := by
  have re : c.1.re = z.re := congrArg Complex.re (congrFun (congrFun h 0) 0)
  have d : z * conj z = 1 := by
    have := (mem_specialUnitaryGroup_iff.1 (S3.equivSU2 c).2).2
    rw [h] at this
    simpa [det_fin_two] using this
  have nz : ‖conj z‖ = 1 := by
    have := congrArg norm d
    rw [norm_mul, RCLike.norm_conj, norm_one] at this
    rw [RCLike.norm_conj]
    nlinarith [norm_nonneg z]
  have z0 : conj z ≠ 0 := right_ne_zero_of_mul_eq_one d
  have e := QuaternionForms.spinChar_ofCircle n ⟨conj z, by simpa [Submonoid.unitSphere] using nz⟩
  refine Eq.trans (by rw [spinChar, spinChar, re]; rfl) (e.trans (Finset.sum_congr rfl fun i hi => ?_))
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  show conj z ^ ((n : ℤ) - 2 * i) = _
  have zi : z ^ i = conj z ^ (-(i : ℤ)) := by rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, ← eq_inv_of_mul_eq_one_left d]
  rw [zi, ← zpow_natCast, ← zpow_add₀ z0, Nat.cast_sub hi]
  congr 1
  ring

theorem one_lt_q {K : Type} [Field K] [NumberField K] (v : Pl K) : 1 < q v := by
  have a : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  have b : Ideal.absNorm v.asIdeal ≠ 1 := by simpa using v.isPrime.ne_top
  exact Nat.one_lt_cast.2 (by omega)

theorem term {Q : ℝ} (hQ : 1 < Q) {z : ℂ} {n : ℕ} (h : ‖z‖ = Q ^ (-(n : ℝ) / 2)) (s : ℂ) :
    ‖(pair Q z).1‖ = 1 ∧ (pair Q z).1 * (Q : ℂ) ^ (-(s + ((pair Q z).2 : ℂ) / 2)) = z * (Q : ℂ) ^ (-s) := by
  have Q0 : 0 < Q := one_pos.trans hQ
  have z0 : ‖z‖ ≠ 0 := h ▸ (Real.rpow_pos_of_pos Q0 _).ne'
  have e : (pair Q z).2 = n := by
    rw [pair, h, Real.logb_rpow Q0 hQ.ne', show -2 * (-(n : ℝ) / 2) = n by ring]
    exact Nat.floor_natCast n
  refine ⟨by simp [pair, div_self z0], ?_⟩
  have c : (Q : ℂ) ^ (-((n : ℂ) / 2)) = (‖z‖ : ℝ) := by
    rw [h, ofReal_cpow Q0.le]
    congr 1
    push_cast
    ring
  have z1 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 z0
  rw [e, neg_add, cpow_add _ _ (ofReal_ne_zero.2 Q0.ne'), c, pair]
  field_simp
end Factor

theorem s_factor : St_factor := by
  intro K _ _ p t v F β ⟨hf, hm⟩
  have q1 := Factor.one_lt_q v
  refine ⟨fun y hy => ?_, fun s => ?_, fun n π o mul un c hF E h1 h2 h3 g hg m z d hz => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact (hf z hz).elim fun _ h => (Factor.term q1 h 0).1
  · rw [LocalLanglandsTheory.euler, eulerFactorPolynomial, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z hz => (hf z hz).elim fun _ h => congrArg (1 - ·) (Factor.term q1 h s).2)
  let J : WeilGroup.inertia p →* LG p := (MonoidHom.inl _ _).comp (WeilGroup.inertia p).subtype
  have cJ : Continuous J := continuous_subtype_val.prodMk continuous_const
  have key := Factor.mean_eq Measure.haar ((CompletionLanglandsSubgroup t).comap J) (o.preimage cJ) (fun τ => π (J τ)) (fun a ha b hb => by rw [map_mul, mul _ ha _ hb])
    (fun a ha => un _ ha) (c.comp cJ.continuousOn fun _ h => h) E h1 h2
    (fun X => (h3 X).trans ⟨fun h τ hτ => h τ.1 (congrArg Multiplicative.toAdd τ.2) hτ, fun h τ dτ hτ => h ⟨τ, Multiplicative.toAdd.injective dτ⟩ hτ⟩) (π g⁻¹)
  have one : π 1 = 1 := by
    have := mul 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    have b := un 1 (one_mem _)
    exact (Matrix.one_mul _).symm.trans (by rw [← b, Matrix.mul_assoc, ← this])
  have inv : π g⁻¹ = (π g)ᴴ := by
    rw [← Matrix.one_mul (π g⁻¹), ← un g hg, Matrix.mul_assoc, ← mul g hg _ (inv_mem hg), mul_inv_cancel, one, Matrix.mul_one]
  have h := hm g⁻¹ (inv_mem hg) ⟨m + 1, m.succ_pos⟩ (by
    show -WeilGroup.deg g.1 = _
    rw [d, mul_neg, neg_neg]
    rfl)
  have ms : MeasurableSet {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} := (o.preimage cJ).measurableSet
  rw [setAverage_congr_fun ms (g := fun τ => conj (π g⁻¹ * π (J τ)).trace) (.of_forall fun τ hτ => by
    rw [hF _ (mul_mem (inv_mem hg) hτ), mul _ (inv_mem hg) _ hτ]; rfl), average, integral_conj] at h
  have h' : conj (π g⁻¹ * E).trace = _ := (congrArg conj key).symm.trans h
  rw [inv, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, h1, trace_mul_comm] at h'
  rw [h', Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
  rw [sp, Prod.snd_inv, QuaternionForms.spinChar_inv, Factor.spin _ z hz]
  rfl

end GeneralLinearForms.Langlands
