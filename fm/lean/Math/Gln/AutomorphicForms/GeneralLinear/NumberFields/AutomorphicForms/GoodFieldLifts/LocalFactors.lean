import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.SatakeClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.InverseRoots

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open SemidirectProduct (inl inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
open GeneralLinearForms.Twisted.AsaiFrobeniusLemmas
open GeneralLinearForms.Local.Well hiding isChar

theorem s_factor {M : Model} (liftingCondition : GoodFieldModelHypotheses M) : Always fun D => ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) γ, IsWeaklyAutomorphic γ → D.Exact M.fam r γ → D.Factor r γ := by
  have dec := Twisted.s_dec
  have br := GoodFieldSatakeClasses.bridge liftingCondition
  intro K N _ _ _ _ _ _ D gK ok m r γ wa ex Q a j A G good hj hA hG
  obtain ⟨p, t, ht⟩ := (liftingCondition.named N).1 Q
  obtain ⟨⟨l, hl⟩, ex⟩ := ex p t
  have pl := (dec K N p t Q ht).1
  have hL := liftingCondition.factor K p _ _ γ wa (.inl gK) pl
  replace br := fun j g G => br K N D gK ok p t Q a j g G ht good
  obtain ⟨g, hg, d₀⟩ := (((liftingCondition.named K).2 p _).2 _ pl).1.2
  beta_reduce at ex hL
  lift g to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using hg
  have one := Twisted.Fact.norm_one (one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 _)) hL.1 fun j c c' => by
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
  refine (congrArg _ key.symm).trans (Twisted.Fact.mean _ A _ _ _ (c := Measure.haar.real {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t})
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

end GeneralLinearForms.GoodFieldModel
