import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.ReciprocitySteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.VarietiesFromTransfers

open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.Fields
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Descent GeneralLinearForms.Main.Top
open GeneralLinearForms.GoodFieldModel (GoodField)

theorem allFields : AllFields :=
  have api := fun (K : Type) [Field K] [NumberField K] => s_lr K (unr K)
  ⟨⟨GeneralLinearForms.main.1, ST.joinTwo⟩, group, Twisted.archimedeanParameterUniqueness_holds Twisted.s_weil Twisted.s_shifts api, Twisted.Pol.main api,
    varietiesAreParameters, varietiesAreAlgebraic, varietiesComplete, hodgeFactors, EpsilonFactors₂.joinSign, ST.joinLawVarieties,
    fun K _ _ => ⟨varietiesCompleteOver K, ST.joinLawAt K⟩⟩

theorem s_start : St_start := ⟨allFields, fun C => by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨X, -⟩ := C.frame L Θ hE
  exact ⟨⟨(rationalFieldConclusion_holds X.toFrame).1, Artin.zeroCharacter C.cover, Artin.leastEigenvalue C.cover⟩,
    ⟨weakInduction_of_hasInduction (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ)), weakBaseChange_of_hasLift (s_SolubleTowerLemmas_weakLiftsDegreeOne ℚ ℚ (Module.finrank_self ℚ))⟩,
    s_gauss eigenformOfFormStatement_holds s_eig degs was (s_ring degs s_chr indM spl (rationalParametersImplication_holds eigenformOfFormStatement_holds (formOfEigenformImplication_holds (s_cen s_den) cuspConstantTermsVanish_holds) was)) X.toFrame2 (fl ℚ)⟩⟩

theorem exists_tensor {K H : Type} [Field K] [NumberField K] [Group H] [TopologicalSpace H] {Fr : Pl K → H → Prop} {d e : ℕ} {ρ : Param H d} {ρ' : Param H e} {a b : Sys K}
    (h : HasEig Fr ρ a) (h' : HasEig Fr ρ' b) : ∃ σ : Param H (d * e), HasEig Fr σ (fun v => ten (a v) (b v)) ∧ ∀ x, (σ x).val.trace = (ρ x).val.trace * (ρ' x).val.trace := by
  obtain ⟨σ, c, t⟩ := Automorphic.isChar_iff.1 ((Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩).mul
    (Automorphic.isChar_iff.2 ⟨ρ'.toMonoidHom, ρ'.continuous, fun _ => rfl⟩))
  refine ⟨⟨σ, c⟩, (Eventually.and h h').mono fun v k u hu => Mod.ps_inj fun j => ?_, t⟩
  refine .trans ?_ (FunctorialLifts₂.powerSum_tensor₅ j (a v) (b v)).symm
  rw [← k.1 u hu, ← k.2 u hu]
  simp only [FunctorialLifts₂.ps, uni_pow, ← map_pow]
  exact t _

theorem s_add : St_add := fun F K _ _ ⟨i, b⟩ => by
  have m := ((endAll F.toFrame3 K).1 i b).1
  have par (f : Form K) (a : Sys K) (h : ∀ᶠ v in cofinite, Sat v f.φ (a v)) : ∃ (d : ℕ) (ρ : Param (F.sub K) d), HasEig (F.Frob K) ρ a :=
    have ⟨_, _, c⟩ := exists_par_cus_of_eventually_sat (h.mono fun v s => ⟨s, unr K f v _ s⟩)
    (F.repIff K a).1 ((m a).2 c.wa)
  refine ⟨fun f g hf hg => ?_, fun f g W τ l l' l'' w hl hl' hl'' => ?_⟩
  · obtain ⟨a, ha⟩ := hf.choice
    obtain ⟨c, hc⟩ := hg.choice
    obtain ⟨_, ρ, h⟩ := par f a ha
    obtain ⟨_, ρ', h'⟩ := par g c hc
    obtain ⟨σ, s, -⟩ := exists_tensor h h'
    obtain ⟨Y, hY⟩ := (was K).toI _ ((m _).1 ((F.repIff K _).2 ⟨_, σ, s⟩))
    exact ⟨Y, by filter_upwards [ha, hc, hY] with v h1 h2 h3 using ⟨_, _, h1, h2, h3⟩⟩
  obtain ⟨a, w⟩ := w.choice
  obtain ⟨c, w⟩ := w.choice
  have ha := w.mono fun _ h => h.1
  have hc := w.mono fun _ h => h.2.1
  obtain ⟨_, ρ, h⟩ := par f a ha
  obtain ⟨_, ρ', h'⟩ := par g c hc
  obtain ⟨σ, s, t⟩ := exists_tensor h h'
  obtain ⟨-, -, sum, one, -⟩ := exact_transfers_aux_one K
  obtain ⟨L, p, e⟩ := one f a ha
  obtain ⟨L', p', e'⟩ := one g c hc
  obtain ⟨L'', p'', e''⟩ := sum W _ (w.mono fun _ h => h.2.2)
  obtain ⟨β, at'⟩ := ((endInf F K).1 i b).1
  obtain ⟨y, rfl⟩ := β.surjective τ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  refine s_ex.auxiliaryMapInjective (funext fun ζ => ?_)
  let u : F.sub K := ⟨x⁻¹ * F.ι (toWeil (expUnit₃ ζ)) * x, by simpa using F.conj_mem K x⁻¹ (expUnit₃ ζ)⟩
  have tr {d} (π : Param (F.sub K) d) {α M} (h : HasEig (F.Frob K) π α) (k : ExactTransfers.HasIsobaricInfinitesimalCharacter₂ α M) : (π u).val.trace = tx (M (β x)) ζ := by
    simpa [at' d π α M h k x ζ u rfl, tx] using (uni_pow (π u) 1).symm
  have := t u
  rw [tr σ s p'', tr ρ h p, tr ρ' h' p', ← e _ _ hl, ← e' _ _ hl', ← e'' _ _ hl''] at this
  rw [this]
  simp only [tx, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp, s_ex.add_l, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

end GeneralLinearForms.Fields
