import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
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

namespace FactorsLc
open BoundedParameterInverseRoots LocalConstantContinuity
variable {θ θ' : CompletionLanglandsSubgroup t → ℂ} {b b' : Multiset ℂ} {E E' : ℂ → ℂ}

omit [AdeleTopologyProperties K] in
theorem roots_iff : ∃ (_ : CompactSpace (Inertia t)) (ν : Measure (Inertia t)), IsProbabilityMeasure ν ∧ ∀ φ β, Roots v φ β ↔ HasHalfIntegralWeights (q v) β ∧
    ∀ (g : CompletionLanglandsSubgroup t) (j : ℕ+), WeilGroup.deg g.1.1 = primeDegreeK v * j → ∫ τ, φ (g * inl τ) ∂ν = (β.map (sp (q v) j g.1.2)).sum := by
  obtain ⟨c, ν, h, -, e⟩ := exists_measure t
  exact ⟨c, ν, h, fun φ β => and_congr_right fun _ => ⟨fun k g j d => (e φ g).symm.trans (k g g.2 j d), fun k g hg j d => (e φ ⟨g, hg⟩).trans (k ⟨g, hg⟩ j d)⟩⟩
omit [AdeleTopologyProperties K] in
theorem roots_zero : Roots v (0 : CompletionLanglandsSubgroup t → ℂ) 0 := by
  obtain ⟨_, ν, _, e⟩ := roots_iff (v := v) (t := t)
  exact (e _ _).2 ⟨by simp [HasHalfIntegralWeights], by simp⟩
omit [AdeleTopologyProperties K] in
theorem roots_add (c : Eff θ) (c' : Eff θ') (h : Roots v θ b) (h' : Roots v θ' b') : Roots v (θ + θ') (b + b') := by
  obtain ⟨_, ν, _, e⟩ := roots_iff (v := v) (t := t)
  rw [e] at h h' ⊢
  refine ⟨fun z k => (Multiset.mem_add.1 k).elim (h.1 z) (h'.1 z), fun g j d => ?_⟩
  have i {φ : CompletionLanglandsSubgroup t → ℂ} (c : Eff φ) : Integrable (fun τ => φ (g * inl τ)) ν :=
    (c.choose_spec.continuous.comp (continuous_const.mul continuous_inl)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Multiset.map_add, Multiset.sum_add, ← h.2 g j d, ← h'.2 g j d, ← integral_add (i c) (i c')]; rfl
omit [AdeleTopologyProperties K] in
theorem roots_star (h : Roots v θ b) : Roots v (star θ) (b.map (starRingEnd ℂ)) := by
  obtain ⟨_, ν, _, e⟩ := roots_iff (v := v) (t := t)
  rw [e] at h ⊢
  refine ⟨fun z k => ?_, fun g j d => ?_⟩
  · obtain ⟨w, i, rfl⟩ := Multiset.mem_map.1 k
    simpa using h.1 w i
  · refine integral_conj.trans ?_
    rw [h.2 g j d, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp [sp])
theorem roots_twist (hp : PlaceOf t v) (y : ℝ) (h : Roots v θ b) : Roots v (nu (y * I) * θ) (b.map (· * qs v (y * I))) := by
  obtain ⟨_, ν, _, e⟩ := roots_iff (v := v) (t := t)
  obtain ⟨F, -, f, -⟩ := exists_frobenius hp
  rw [e] at h ⊢
  refine ⟨fun z k => ?_, fun g j d => ?_⟩
  · obtain ⟨w, i, rfl⟩ := Multiset.mem_map.1 k
    simpa [Deligne.LocalConstantHomomorphism.norm_residueCpow_imaginary] using h.1 w i
  · have k (τ : Inertia t) : nu (y * I) (g * inl τ) = qs v (y * I) ^ (j : ℕ) := by
      rw [nu_mul, nu_of_deg (g := inl τ) _ τ.1.2, mul_one, ← nu_of_deg_eq hp _ f, ← nu_pow, nu, nu, deg_pow, d, f, mul_comm (primeDegreeK v : ℤ)]
    simp only [Pi.mul_apply, k]
    rw [integral_const_mul, h.2 g j d, ← Multiset.sum_map_mul_left, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp only [sp, Function.comp, norm_mul, Deligne.LocalConstantHomomorphism.norm_residueCpow_imaginary, mul_one]; ring)
theorem roots_unique (hp : PlaceOf t v) (h : Roots v θ b) (h' : Roots v θ b') : b = b' := Pairs.s_rootsUnique K (Pairs.s_degrees K) p t v _ _ _ _ hp (fun _ _ => rfl) h h'

variable (v ε) in
def Bounded (θ : CompletionLanglandsSubgroup t → ℂ) (b : Multiset ℂ) (E : ℂ → ℂ) : Prop :=
  Eff θ ∧ Roots v θ b ∧ E ∈ laurent v ∧ ∀ y : ℝ, E (1 / 2 + y * I) = Deligne.factor ε t v (Function.extend Subtype.val θ 0) b y
theorem Bounded.unique (hp : PlaceOf t v) (h : Bounded v ε θ b E) (h' : Bounded v ε θ b' E') : b = b' ∧ E = E' := by
  obtain rfl := roots_unique hp h.2.1 h'.2.1
  exact ⟨rfl, LocalBijectionUniqueness.eq_of_line h.2.2.1 h'.2.2.1 fun y => (h.2.2.2 y).trans (h'.2.2.2 y).symm⟩
theorem Bounded.zero : Bounded v ε (0 : CompletionLanglandsSubgroup t → ℂ) 0 1 := ⟨Cuspidal.eff_zero, roots_zero, Laurent.const 1, fun y => by
  simp [Deligne.factor, EpsilonFactorSign.onWeil_extend, Deligne.monodromy]⟩
theorem Bounded.add (h : Bounded v ε θ b E) (h' : Bounded v ε θ' b' E') : Bounded v ε (θ + θ') (b + b') (E * E') :=
  ⟨h.1.add h'.1, roots_add h.1 h'.1 h.2.1 h'.2.1, Laurent.mul h.2.2.1 h'.2.2.1, fun y => by
    rw [Pi.mul_apply, h.2.2.2, h'.2.2.2]
    simp only [Deligne.factor, EpsilonFactorSign.onWeil_extend, Deligne.monodromy, Pi.add_comp, add_mul, AddChar.map_add_eq_mul, Multiset.map_add, Multiset.prod_add, Circle.coe_mul]
    ring⟩
theorem Bounded.twist (hp : PlaceOf t v) (y : ℝ) (h : Bounded v ε θ b E) : Bounded v ε (nu (y * I) * θ) (b.map (· * qs v (y * I))) fun s => E (s + y * I) :=
  ⟨eff_twist y h.1, roots_twist hp y h.2.1, Deligne.ShellInnerProducts.shift_mem h.2.2.1 _, fun x => by
    have e : (nu (y * I) * θ) ∘ up * Deligne.normPow t x = θ ∘ up * Deligne.normPow t (y + x) := funext fun w => by
      simp only [Pi.mul_apply, Function.comp, ← nu_up, ofReal_add, add_mul, nu_add]; ring
    have := h.2.2.2 (y + x)
    simp only [Deligne.factor, EpsilonFactorSign.onWeil_extend, e] at this ⊢
    simp only [Multiset.map_map, Function.comp_def, mul_assoc, ← Deligne.ShellInnerProducts.residueCpow_add, ofReal_add, add_mul] at this ⊢
    rw [← this]; congr 1; ring⟩
theorem Bounded.monomial [Footing] (hp : PlaceOf t v) (hε : IsDeligneLanglands ε) (h : Bounded v ε θ b E) : ∃ (k : ℤ) (c : ℂ), c ≠ 0 ∧ ∀ s, E s = c * qs v s ^ k := by
  obtain ⟨ε₀, -, D⟩ := Deligne.endConstantsOf
  obtain ⟨⟨d, c⟩, r, l, e⟩ := h
  obtain ⟨k, f⟩ := ((D K).1 p t v d _ hp (c.comp up continuous_up)).2
  have z := Pairs.Equation.residueCardCpow_ne (v := v)
  have m (y : ℝ) : Deligne.monodromy (q v) (b.map (· * qs v (y * I))) = Deligne.monodromy (q v) b * qs v (y * I) ^ (b.map (wt v)).sum := by
    simp only [Deligne.monodromy, Multiset.map_map, Function.comp_def, norm_mul, Deligne.LocalConstantHomomorphism.norm_residueCpow_imaginary, mul_one]
    clear r e
    induction b using Multiset.induction with
    | empty => simp
    | cons w b i => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, i, wt, pow_add]; rw [show -(w * qs v (y * I)) / ‖w‖ = -w / ‖w‖ * qs v (y * I) by ring, mul_pow]; ring
  refine ⟨k + (b.map (wt v)).sum, ε₀ t (θ ∘ up) * Deligne.monodromy (q v) b / qs v (1 / 2) ^ (k + (b.map (wt v)).sum), div_ne_zero (mul_ne_zero (Circle.coe_ne_zero _) ?_) (zpow_ne_zero _ (z _)),
    congrFun (LocalBijectionUniqueness.eq_of_line l (Laurent.const_mul_zpow_mem_laurent _ _) fun y => ?_)⟩
  · exact norm_ne_zero_iff.1 ((Deligne.LocalConstantHomomorphism.norm_monodromy ..).trans_ne one_ne_zero)
  · rw [e, Deligne.factor, EpsilonFactorSign.onWeil_extend, ((D K).1 p t v d _ hp (EpsilonFactorSign.isChar c y)).1 ε hε, m, Deligne.ShellInnerProducts.residueCpow_add, mul_zpow, ← mul_assoc _ (_ ^ _), div_mul_cancel₀ _ (zpow_ne_zero _ (z _)),
      zpow_add₀ (z _), zpow_natCast]
    erw [f]; ring
theorem Bounded.ex (H : Ctx L R a ε par) (h : Eff θ) : ∃ b E, Bounded v ε θ b E := by
  have B := H.built.bijection
  obtain ⟨d, c⟩ := id h
  obtain rfl | d0 := d.eq_zero_or_pos
  · exact ⟨0, 1, Cuspidal.eq_zero_of_isChar c ▸ .zero⟩
  obtain ⟨π, rfl⟩ := B.surjective _ d0 (ParameterSlopeDecomposition.param_of_isChar c)
  obtain ⟨σ, e⟩ := B.surjective (1 : CompletionLanglandsSubgroup t → ℂ) one_pos (ParameterSlopeDecomposition.param_of_isChar Automorphic.isChar_one)
  obtain ⟨-, β, P, l, -, r, f, -⟩ := H.loc.correspondence.factors d 1 d0 π σ _ _ _ H.set.std L.unif ((B.tempered π).2 h) ((B.tempered σ).2 (e ▸ Cuspidal.eff_one))
  beta_reduce at r f
  rw [e, mul_one] at r f
  exact ⟨β, P, h, r, l, f⟩
end FactorsLc

end GeneralLinearForms.LocalBijection
