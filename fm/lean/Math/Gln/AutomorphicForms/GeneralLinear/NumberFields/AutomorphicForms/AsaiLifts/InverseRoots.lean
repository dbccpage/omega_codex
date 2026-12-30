import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.SatakeLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open SemidirectProduct (inl inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open AsaiFrobeniusLemmas Well

namespace Fact
theorem mean {X Γ : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (A : Finset Γ) (T : Γ → Set X) (f : X → ℂ) (φ : Γ → ℂ) {c : ℝ} (hc : c ≠ 0)
    (d : Pairwise (Function.onFun Disjoint T)) (h : ∀ σ ∈ A, MeasurableSet (T σ) ∧ μ.real (T σ) = c ∧ ∀ x ∈ T σ, f x = φ σ) :
    A.card * ⨍ x in ⋃ σ ∈ A, T σ, f x ∂μ = ∑ σ ∈ A, φ σ := by
  obtain rfl | n := A.eq_empty_or_nonempty
  · simp
  have n' : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.card_pos.ne'
  have c' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  rw [setAverage_eq, measureReal_biUnion_finset (d.set_pairwise _) (fun σ k => (h σ k).1), integral_biUnion_finset _ (fun σ k => (h σ k).1) (d.set_pairwise _)
    fun σ k => (integrableOn_congr_fun (h σ k).2.2 (h σ k).1).2 (integrable_const _), Finset.sum_congr rfl fun σ k => (h σ k).2.1,
    Finset.sum_congr rfl fun σ k => (setIntegral_congr_fun (h σ k).1 (h σ k).2.2).trans ((setIntegral_const _).trans (congrArg (· • φ σ) (h σ k).2.1)), ← Finset.smul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, real_smul]
  push_cast
  field_simp

theorem norm_one {Q : ℝ} (q1 : 1 < Q) {β : Multiset ℂ} (hf : HasHalfIntegralWeights Q β) (h : ∀ (j : ℕ+) c c', (β.map (sp Q j c)).sum = (β.map (sp Q j c')).sum) : ∀ z ∈ β, ‖z‖ = 1 := by
  choose! n hn using hf
  have fl : ∀ z ∈ β, ⌊-2 * Real.logb Q ‖z‖⌋₊ = n z := fun z hz => by
    rw [hn z hz, Real.logb_rpow (by positivity) q1.ne', show -2 * (-(n z : ℝ) / 2) = n z by ring, Nat.floor_natCast]
  let c : GaussianFoundations.Lie.S3 := ⟨⟨0, 1, 0, 0⟩, mem_sphere_zero_iff_norm.2 (by rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']; simp)⟩
  have := Pos.back_sum (1 : UnitaryMatrixGroup₂ 0) 0 β (fun z => z / ‖z‖) (fun z => (spinChar (n z) 1 - spinChar (n z) c : ℝ)) (fun z hz => by
    have : ‖z‖ ≠ 0 := by rw [hn z hz]; positivity
    simp [div_self this]) fun j => by
    rw [mul_zero, trace_zero, ← sub_eq_zero.2 (h j 1 c), ← Multiset.sum_map_sub]
    exact congrArg _ (Multiset.map_congr rfl fun z hz => by rw [sp, sp, fl z hz, ofReal_sub, mul_sub])
  have e : (β.map fun z => spinChar (n z) 1 - spinChar (n z) c).sum = 0 := by
    apply ofReal_injective
    rw [← ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]
    exact this.symm
  have le : (((β.map n).sum : ℕ) : ℝ) ≤ 0 := by
    rw [← e, Nat.cast_multiset_sum, Multiset.map_map]
    refine Multiset.sum_map_le_sum_map _ _ fun z _ => ?_
    have : spinChar (n z) c ≤ 1 := by
      rw [QuaternionForms.spinChar_of_re_eq_zero rfl]
      split_ifs
      · exact (le_abs_self _).trans (abs_neg_one_pow _).le
      · exact zero_le_one
    rw [QuaternionForms.spinChar_at_one, Function.comp]
    linarith
  intro z hz
  simp [hn z hz, Multiset.sum_eq_zero_iff.1 (Nat.le_zero.1 (by exact_mod_cast le)) _ (Multiset.mem_map_of_mem n hz)]
end Fact

theorem s_fac : St_fac := by
  intro dec M liftingCondition br K N _ _ _ _ _ _ D m r γ wa ex Q a j A G good hj hA hG
  obtain ⟨p, t, ht⟩ := (liftingCondition.named N).1 Q
  obtain ⟨⟨l, hl⟩, ex⟩ := ex p t
  have pl := (dec K N p t Q ht).1
  have hL := liftingCondition.isRec.factor K p _ _ γ wa pl
  replace br := fun j g G => br K N D p t Q a j g G ht good
  obtain ⟨g, hg, d₀⟩ := (((liftingCondition.named K).2 p _).2 _ pl).1.2
  beta_reduce at ex hL
  lift g to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using hg
  have one := Fact.norm_one (one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 _)) hL.1 fun j c c' => by
    obtain ⟨_, ν, _, _, m⟩ := exists_mean (((liftingCondition.rules K).2.2.2 p).1.isOpen (t.comp (algebraMap K N))).1
    let u := fun c => (⟨((g ^ (j : ℕ)).1.1, c), (g ^ (j : ℕ)).2⟩ : CompletionLanglandsSubgroup (t.comp (algebraMap K N)))
    have dj : ∀ c, WeilGroup.deg (u c).1.1 = _ := fun c => Good.deg_pow d₀ j
    rw [← m _ _ _ hL _ j (dj c), ← m _ _ _ hL _ j (dj c')]
    congr 1 with τ
    have v := hl (u c * ι τ)
    rw [ex _ _ v, ex _ _ ((br j (u c' * ι τ).1 _ ((deg_ι _ τ).trans (dj c')) v.1).2 ((br j _ _ ((deg_ι _ τ).trans (dj c)) v.1).1 v))]
  replace d₀ := Good.deg_pow d₀ j
  generalize g ^ j = g at d₀
  have dg : ∀ τ : WeilGroup.inertia p, WeilGroup.deg (g.1 * (τ.1, 1)).1 = primeDegreeK (Q.under (𝓞 K)) * j := fun τ =>
    (congrArg₂ (· + ·) d₀ (QuaternionForms.Local.Fields.mem_inertia.1 τ.2)).trans (add_zero _)
  have o : IsOpen {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} := (((liftingCondition.rules N).2.2.2 p).1.isOpen t).1.preimage (f := fun τ : WeilGroup.inertia p => ((τ.1, 1) : LG p)) (by fun_prop)
  have key := hL.2 g g.2 ⟨j, hj⟩ d₀
  rw [Good.sp_eq one, show {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup (t.comp (algebraMap K N))} = ⋃ σ ∈ A, {τ | ActsAs₂ t (g.1 * (τ.1, 1)) σ} from Set.ext fun τ => by
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun h => have k := (hl ⟨g.1 * (τ.1, 1), mul_mem g.2 h⟩).1; ⟨_, (hA _).2 ((fr_iff dec ht _ j).2 ⟨_, dg τ, k⟩), k⟩,
      fun ⟨σ, _, h⟩ => (Subgroup.mul_mem_cancel_left _ g.2).1 (lies_mem h)⟩] at key
  refine (congrArg _ key.symm).trans (Fact.mean _ A _ _ _ (c := Measure.haar.real {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t})
    (ENNReal.toReal_ne_zero.2 ⟨o.measure_ne_zero _ ⟨1, (CompletionLanglandsSubgroup t).one_mem⟩, measure_ne_top _ _⟩)
    (fun σ σ' n => Set.disjoint_left.2 fun τ h h' => n (lies_eq h h')) fun σ hσ => ?_)
  obtain ⟨g', d', h'⟩ := (fr_iff dec ht σ j).1 ((hA σ).1 hσ)
  let τ₀ : WeilGroup.inertia p := ⟨g'.1⁻¹ * g.1.1, QuaternionForms.Local.Fields.mem_inertia.2 (by simp [d', d₀])⟩
  have e : {τ : WeilGroup.inertia p | ActsAs₂ t (g.1 * (τ.1, 1)) σ} = (τ₀ * ·) ⁻¹' {τ | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} := Set.ext fun τ => by
    refine (forall_congr' fun y => ?_).trans mem_embeddingStabilizer_iff_forall.symm
    rw [h', eq_comm, ← inv_smul_eq_iff, ← mul_smul, Prod.fst_mul, ← mul_assoc]
    rfl
  refine ⟨e ▸ (o.preimage (continuous_const.mul continuous_id)).measurableSet, by rw [e, Measure.real, measure_preimage_mul]; rfl, fun τ h => ?_⟩
  obtain ⟨c, e⟩ := hG σ hσ
  exact ex _ _ ((br j _ _ (dg τ) (e.symm ▸ h)).2 c)

end GeneralLinearForms.Twisted
