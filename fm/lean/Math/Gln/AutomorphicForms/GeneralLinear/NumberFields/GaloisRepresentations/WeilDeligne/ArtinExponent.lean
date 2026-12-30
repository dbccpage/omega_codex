import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.ParameterFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace ExponentLc
open BoundedParameterInverseRoots FactorsLc QuaternionForms.Local.Fields EpsilonFactors₂
variable {φ φ' : CompletionLanglandsSubgroup t → ℂ} {β β' : Multiset ℂ} {P P' : ℂ → ℂ} {N : ℝ}
section
omit [AdeleTopologyProperties K]
omit [NumberField K] in
theorem extend_apply (φ : CompletionLanglandsSubgroup t → ℂ) {g : LG p} (h : g ∈ CompletionLanglandsSubgroup t) : Function.extend Subtype.val φ 0 g = φ ⟨g, h⟩ := Subtype.val_injective.extend_apply φ 0 ⟨g, h⟩
theorem inertial : Inertial (inert t) := ⟨isOpen_inertia.inter ((Uniq.isOpen_embeddingStabilizer t).preimage (continuous_id.prodMk (continuous_const (y := 1)))), inf_le_left⟩
theorem continuous_extend (h : Continuous φ) : Continuous (Function.extend Subtype.val φ 0) := by
  have o := Uniq.isOpen_embeddingStabilizer t
  refine continuous_iff_continuousAt.2 fun g => ?_
  by_cases i : g ∈ CompletionLanglandsSubgroup t
  · exact ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 (h.congr fun x => (Subtype.val_injective.extend_apply φ 0 x).symm)) (o.mem_nhds i)
  · refine ContinuousOn.continuousAt ((continuousOn_const (c := 0)).congr fun x j => ?_) (((CompletionLanglandsSubgroup t).isClosed_of_isOpen o).isOpen_compl.mem_nhds i)
    exact Function.extend_apply' φ (0 : LG p → ℂ) x fun ⟨y, e⟩ => j (e ▸ y.2)
theorem codim_add {F G : LG p → ℂ} (c : Continuous F) (c' : Continuous G) : codim (inert t) (F + G) = codim (inert t) F + codim (inert t) G := funext fun s => by
  have k := (inertial (t := t)).filtration.compact s
  simp only [codim, Pi.add_apply]
  rw [integral_add (QuaternionForms.Ram.integrable_prob k (by fun_prop)) (QuaternionForms.Ram.integrable_prob k (by fun_prop)), add_sub_add_comm, add_re]
theorem codim_congr {F G : LG p → ℂ} (h : ∀ τ ∈ inert t, F (τ, 1) = G (τ, 1)) : codim (inert t) F = codim (inert t) G := funext fun s => by
  rw [codim, codim, show F 1 = G 1 from h 1 (one_mem _), Equal.mean_congr inertial fun τ m => h τ (QuaternionForms.Local.up_le m)]

variable (v N) in
def Good (φ : CompletionLanglandsSubgroup t → ℂ) (β : Multiset ℂ) (P : ℂ → ℂ) : Prop := Continuous φ ∧ IntegrableOn (codim (inert t) (Function.extend Subtype.val φ 0)) (Set.Ioi 1) ∧
  ∃ (n c : ℕ) (w : ℂ), φ 1 = n ∧ conductor φ β = c ∧ ∀ s, P s = w * exp ((c * Real.log (q v) + n * N) * (1 / 2 - s))
theorem Good.zero : Good v N (0 : CompletionLanglandsSubgroup t → ℂ) 0 1 := by
  have e : codim (inert t) (Function.extend Subtype.val (0 : CompletionLanglandsSubgroup t → ℂ) 0) = 0 := funext fun s => by simp [codim, Function.extend_zero]
  exact ⟨continuous_const, e ▸ integrable_zero _ _ _, 0, 0, 1, by simp, by simp [conductor, artin, swanIntegral, codim, Function.extend_zero], by simp⟩
theorem Good.add : Good v N φ β P → Good v N φ' β' P' → Good v N (φ + φ') (β + β') (P * P') := by
  rintro ⟨a, b, n, c, w, d, e, f⟩ ⟨a', b', n', c', w', d', e', f'⟩
  have k : Function.extend Subtype.val (φ + φ') (0 : LG p → ℂ) = Function.extend Subtype.val φ 0 + Function.extend Subtype.val φ' 0 := by rw [← Function.extend_add, add_zero]
  have l := codim_add (t := t) (continuous_extend a) (continuous_extend a')
  refine ⟨a.add a', by rw [k, l]; exact b.add b', n + n', c + c', w * w', by simp [d, d'], ?_, fun s => ?_⟩
  · rw [Nat.cast_add, ← e, ← e']
    simp only [conductor, artin, swanIntegral, k, l, Pi.add_apply, integral_add b b', add_re, Multiset.card_add, Nat.cast_add]
    ring
  · rw [Pi.mul_apply, f, f', mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
theorem Good.shift (z : ℂ) : Good v N φ β P → Good v N (nu z * φ) (β.map (· * qs v z)) fun s => P (s + z) := by
  rintro ⟨a, b, n, c, w, d, e, f⟩
  have k : ∀ τ ∈ inert t, Function.extend Subtype.val (nu z * φ) (0 : LG p → ℂ) (τ, 1) = Function.extend Subtype.val φ (0 : LG p → ℂ) (τ, 1) := fun τ i => by
    rw [extend_apply _ (g := (τ, 1)) i.2, extend_apply _ (g := (τ, 1)) i.2, Pi.mul_apply, nu_of_deg (g := ⟨(τ, 1), i.2⟩) z i.1, one_mul]
  refine ⟨(continuous_nu z).mul a, codim_congr k ▸ b, n, c, w * exp (-(c * Real.log (q v) + n * N) * z), by simp [nu_one, d], (Equal.artin_congr inertial k (Multiset.card_map _ _)).trans e, fun s => (f _).trans ?_⟩
  rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
end

variable (H : Ctx L R a ε par) {D : (Ad K)ˣ} (hD : RankinSelbergDefinitions.IsDif D)
theorem cpow_eq (c n : ℕ) (s : ℂ) : ((q v ^ c * ‖RankinSelbergDefinitions.pv v D.val‖ ^ n : ℝ) : ℂ) ^ s = exp ((c * Real.log (q v) + n * Real.log ‖RankinSelbergDefinitions.pv v D.val‖) * s) := by
  simpa only [zpow_natCast, Int.cast_natCast] using Deligne.NormTwistShift.cpow_eq (one_pos.trans (one_lt_q v)) (norm_pos_iff.2 (Coeffs.localComponent_idele_ne_zero (v := v) D)) c n s
include H hD
theorem irred [Footing] (h : Irred φ) : ∃ β P, Bounded v ε φ β P ∧ Good v (Real.log ‖RankinSelbergDefinitions.pv v D.val‖) φ β P := by
  have B := H.built.bijection
  have hp := H.set.place
  obtain ⟨d, c⟩ := h.1
  obtain ⟨π, rfl⟩ := B.surjective _ (Nat.pos_of_ne_zero fun e => Cuspidal.UnitaryCharacterTheory.ne_zero h (Cuspidal.eq_zero_of_isChar (e ▸ c))) (ParameterSlopeDecomposition.param_of_isChar c)
  obtain ⟨γ, g⟩ := H.built.global.discrete π ((B.discrete π).2 h)
  have e : ∀ x : CompletionLanglandsSubgroup t, R t γ x = par π x := fun x => (congrFun (H.built.global.compatible π γ g) x).symm
  have e' : ∀ x ∈ CompletionLanglandsSubgroup t, R t γ x = Function.extend Subtype.val (par π) 0 x := fun x i => (e ⟨x, i⟩).trans (extend_apply _ i).symm
  obtain ⟨f, hf, i, b, rfl⟩ := g
  have Y := CuspWhittakerModels.has (CuspWhittakerModels.eigen b)
  obtain ⟨ε₀, -, E⟩ := Deligne.endConstantsOf
  have A := ((H.laws.2.choose_spec K).1 H.set.good).1
  obtain ⟨u, u'⟩ := A.constants.2.2.2 R H.set.recAt _ _ Y p t v hp
  obtain ⟨_, -, r, -⟩ := A.conductor R H.set.recAt _ _ Y
  obtain ⟨k, l⟩ := Int.eq_ofNat_of_zero_le u
  refine ⟨_, _, ⟨h.1, CuspWhittakerModels.roots_of (H.set.recAt.factor p t v _ (CuspWhittakerModels.wa H.set (CuspWhittakerModels.eigen b)) hp) e, Deligne.ShellInnerProducts.epsilon_mem _ D, fun y => (((E K).2 R H.set.good H.set.recAt).1 _ _ D p t v y Y hD hp).trans ?_⟩,
    c.continuous, codim_congr (fun τ j => e' (τ, 1) j.2) ▸ (r p t v hp).1, d, k, _, c.map_one, ?_, fun s => by rw [Pairs.epsilon, l, zpow_natCast, cpow_eq, show RealIsobaricSum.rank _ = d by simp [RealIsobaricSum.rank]]⟩
  · rw [Deligne.factor, Deligne.factor, EpsilonFactorSign.onWeil_extend, ((E K).1 p t v d _ hp (EpsilonFactorSign.isChar c y)).1 ε H.loc.constants,
      show Deligne.onWeil t _ = par π ∘ LocalConstantContinuity.up from funext fun w => e (LocalConstantContinuity.up w)]
  · rw [conductor, ← Equal.artin_congr inertial (fun τ j => e' (τ, 1) j.2) rfl, ← u', l, Int.cast_natCast]
theorem bounded [Footing] (h : Bounded v ε φ β P) : Good v (Real.log ‖RankinSelbergDefinitions.pv v D.val‖) φ β P := by
  obtain ⟨s, b, rfl⟩ := Cuspidal.UnitaryCharacterTheory.split h.1
  obtain ⟨β', P', c, d⟩ := Multiset.sum_induction (fun φ => ∃ β P, Bounded v ε φ β P ∧ Good v (Real.log ‖RankinSelbergDefinitions.pv v D.val‖) φ β P) s
    (fun _ _ ⟨_, _, c, d⟩ ⟨_, _, c', d'⟩ => ⟨_, _, c.add c', d.add d'⟩) ⟨0, 1, .zero, .zero⟩ fun _ i => irred H hD (b _ i)
  obtain ⟨rfl, rfl⟩ := h.unique H.set.place c
  exact d
end ExponentLc

open ExponentLc in
theorem c_exponent [Footing] (H : Ctx L R a ε par) (F : St_factors v t ε) : St_exponent v t ε := fun n φ β P D h f hD => by
  obtain ⟨-, b, m, c, w, d, e, g⟩ := FactorsLc.induction H.set.place (Q := Good v (Real.log ‖RankinSelbergDefinitions.pv v D.val‖)) f .zero (fun _ _ _ x k => (bounded H hD k).shift x) fun _ _ _ _ _ _ => .add
  obtain rfl : m = n := by exact_mod_cast d.symm.trans (ParameterSlopeDecomposition.param_one h)
  obtain ⟨k, z, i, j⟩ := F.monomial _ _ _ f
  exact ⟨b, c, e, j _ ▸ mul_ne_zero i (zpow_ne_zero _ (Pairs.Equation.residueCardCpow_ne _)), fun s => by rw [cpow_eq, g, g, sub_self, mul_zero, Complex.exp_zero, mul_one]⟩

end GeneralLinearForms.LocalBijection
