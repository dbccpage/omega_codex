import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.SatakeClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.SatakeLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open SemidirectProduct (inl inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
open GeneralLinearForms.Twisted.AsaiFrobeniusLemmas

theorem s_sat {M : Model} (liftingCondition : GoodFieldModelHypotheses M) : Always fun D => ∀ (m : ℕ) (r : D.L →* UnitaryMatrixGroup₂ m) γ, IsWeaklyAutomorphic γ → D.Exact M.fam r γ → ∃ Y, Has Y γ ∧ D.SatLift r Y := by
  have dec := Twisted.s_dec
  have br := GoodFieldSatakeClasses.bridge liftingCondition
  intro K N _ _ _ _ _ _ D gK ok m r γ wa ex
  obtain ⟨Y, hY, sph⟩ := liftingCondition.sph K gK γ wa
  refine ⟨Y, hY, fun Q a G good cls => ?_⟩
  obtain ⟨p, t, ht⟩ := (liftingCondition.named N).1 Q
  obtain ⟨⟨l, hl⟩, ex⟩ := ex p t
  replace sph := sph p _ _ (dec K N p t Q ht).1
  beta_reduce at ex sph
  have zero : ∀ (g : LG p) τ, WeilGroup.deg g.1 = 0 → ActsAs₂ t g τ → M.fam (t.comp (algebraMap K N)) γ g = (r (inr τ)).val.trace := fun g τ d h => by
    refine ex g _ ((br K N D gK ok p t Q a 0 g (inr τ) ht good (by simpa using d) h).2 ⟨(fr_iff dec ht τ 0).2 ⟨g, by simpa using d, h⟩, fun i x k e _ he => ?_⟩)
    obtain rfl : e = 0 := by simpa [(one_lt _).ne'] using he.symm
    rw [cycleEntryTrace, ← map_pow, SemidirectProduct.left_inr]
    simp [FunctorialLifts₂.ps, card (good i x)]
  have back : (∀ τ : Gal(N/K), IsFr Q 1 τ → r (inr τ) = 1) → Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) (r G).val.charpoly.roots := fun k => (sph _).2 fun g hg j d => by
    obtain ⟨g₁, d₁, h₁⟩ := (fr_iff dec ht _ 1).1 cls.1
    have v := value_pow ((br K N D gK ok p t Q a 1 g₁ G ht good d₁ h₁).2 cls) j
    lift g to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using hg
    lift g₁ to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using lies_mem h₁
    have d₀ : WeilGroup.deg ((g₁ ^ j)⁻¹ * g).1.1 = 0 := by
      have e : WeilGroup.deg (g₁ ^ j).1.1 + WeilGroup.deg ((g₁ ^ j)⁻¹ * g).1.1 = WeilGroup.deg (g₁ ^ j * ((g₁ ^ j)⁻¹ * g)).1.1 := rfl
      rw [mul_inv_cancel_left, d, Good.deg_pow (by simpa using d₁)] at e
      simpa using e
    have o : r (l ((g₁ ^ j)⁻¹ * g)) = 1 := ArtinRepresentations₂.eq_one_of_trace _ (by
      rw [← ex _ _ (hl _), zero _ _ d₀ (hl _).1, k _ (by simpa using (fr_iff dec ht _ 0).2 ⟨_, d₀.trans (by simp), (hl _).1⟩)]
      simp)
    rw [ex _ _ (hl g), ← mul_inv_cancel_left (g₁ ^ j) g, map_mul, map_mul, o, mul_one, ← ex _ _ (hl _), Subgroup.coe_pow, ex _ _ v, map_pow, ← uni_pow]
    rfl
  refine fun b => ⟨fun h => ?_, fun ⟨e, k⟩ => e ▸ back k⟩
  have k : ∀ τ : Gal(N/K), IsFr Q 1 τ → r (inr τ) = 1 := fun τ hτ => by
    obtain ⟨g, d, hg⟩ := (fr_iff dec ht τ 0).1 (by simpa using hτ)
    refine ArtinRepresentations₂.eq_one_of_trace _ ?_
    rw [← zero g τ (by simpa using d) hg, (sph b).1 h g (lies_mem hg) 0 d, ← (sph b).1 h 1 (Subgroup.one_mem _) 0 (by simp),
      zero 1 1 (by simp) fun y => by simp]
    simp
  have A := ((liftingCondition.rules K).1.sat Y γ hY).2
  exact ⟨(A _ _ h).symm.trans (A _ _ (back k)), k⟩

end GeneralLinearForms.GoodFieldModel
