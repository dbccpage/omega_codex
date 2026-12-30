import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace SegmentsLc
open BoundedParameterInverseRoots ParameterBijection
open Deligne (HasSupport IsShift absDet)

def realExponentialCharacter (x : ℝ) : Multiplicative ℝ →* ℂ := ⟨⟨fun θ => exp (2 * (θ.toAdd : ℝ) * x * I), by simp⟩, fun a b => by simp [← Complex.exp_add, mul_add, add_mul]⟩
theorem exponentialCharacter_injective : Function.Injective realExponentialCharacter := fun x y h => by_contra fun n => by
  have z : (x : ℂ) - y ≠ 0 := by exact_mod_cast sub_ne_zero.2 n
  have := DFunLike.congr_fun h (.ofAdd (Real.pi / 2 / (x - y)))
  simp only [realExponentialCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at this
  rw [← div_eq_one_iff_eq (exp_ne_zero _), ← Complex.exp_sub, show 2 * (Real.pi / 2 / (x - y) : ℝ) * (x : ℂ) * I - 2 * (Real.pi / 2 / (x - y) : ℝ) * y * I = Real.pi * I by
    push_cast; field_simp, exp_pi_mul_I] at this
  norm_num at this

theorem eq_of_sum {Γ : Type} [Group Γ] [TopologicalSpace Γ] {T T' : Multiset (ℝ × (Γ → ℂ))} (h : ∀ y ∈ T, Irred y.2) (h' : ∀ y ∈ T', Irred y.2)
    (e : ∀ (θ : ℝ) g, (T.map fun y => exp (2 * θ * y.1 * I) * y.2 g).sum = (T'.map fun y => exp (2 * θ * y.1 * I) * y.2 g).sum) : T = T' := by
  have k g : (T.map fun y => Finsupp.single y.1 (y.2 g)).sum = (T'.map fun y => Finsupp.single y.1 (y.2 g)).sum := 
    (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp realExponentialCharacter exponentialCharacter_injective (funext fun θ => by
      simpa [map_multiset_sum, Pi.multiset_sum_apply, mul_comm, realExponentialCharacter] using e θ.toAdd g)
  have f (T : Multiset (ℝ × (Γ → ℂ))) x g : (T.map fun y => Finsupp.single y.1 (y.2 g)).sum x = ((T.filter (·.1 = x)).map (·.2)).sum g := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons y T ih => by_cases c : y.1 = x <;> simp [c, ih]
  have c {T : Multiset (ℝ × (Γ → ℂ))} (h : ∀ y ∈ T, Irred y.2) x φ (i : Irred φ) : T.count (x, φ) = Cuspidal.UnitaryCharacterTheory.ip φ ((T.filter (·.1 = x)).map (·.2)).sum := by
    rw [Cuspidal.UnitaryCharacterTheory.ip_sum_eq_count i (Multiset.forall_mem_map_iff.2 fun y m => h y (Multiset.mem_of_mem_filter m)), Multiset.count_map, Multiset.filter_filter, Multiset.count_eq_card_filter_eq]
    congr 1
    exact Multiset.filter_congr fun y _ => by simp [Prod.ext_iff, and_comm, eq_comm]
  refine Multiset.ext.2 fun ⟨x, φ⟩ => ?_
  by_cases i : Irred φ
  · rw [c h x φ i, c h' x φ i, funext fun g => (f T x g).symm.trans ((DFunLike.congr_fun (k g) x).trans (f T' x g))]
  · rw [Multiset.count_eq_zero.2 (mt (h _) i), Multiset.count_eq_zero.2 (mt (h' _) i)]

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}
  {n m m' k : ℕ} {π π' : Irr v n} {σ σ' : CompletionLanglandsSubgroup t → ℂ} {x y : ℝ} {S : Multiset (Σ d, Irr v d)}

def seg (σ : CompletionLanglandsSubgroup t → ℂ) (x : ℝ) (k : ℕ) : Multiset (CompletionLanglandsSubgroup t → ℂ) := (Multiset.range (k + 1)).map fun j : ℕ => nu ((x + k / 2 - j : ℝ) : ℂ) * σ
variable (par) in
abbrev supportParameters (S : Multiset (Σ d, Irr v d)) : Multiset (CompletionLanglandsSubgroup t → ℂ) := S.map fun ρ => par ρ.2

omit [NumberField K] [AdeleTopologyProperties K] in
theorem noMonodromy_nu (s : ℂ) (h : NoMonodromy σ) : NoMonodromy (nu s * σ) := fun g g' e => by simp [nu, e, h g g' e]

theorem exists_support (L : Pairs.Place v) (π : Irr v n) : ∃ S, π.Support S := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  by_cases h : π.Supercuspidal
  · exact ⟨_, .cusp π h⟩
  simp only [(s_decay L).supercuspidal, not_forall, not_not] at h
  obtain ⟨m, c, a, b, h⟩ := h
  obtain ⟨τ, τ', h, -⟩ := s_jacquet L n m (n - m) (by omega) π c a (by omega) h
  exact (ih _ b τ).elim fun _ s => (ih _ (by omega) τ').elim fun _ s' => ⟨_, .step _ _ _ _ _ _ h s s'⟩

theorem support_twist (B : IsBijection par) (s : ℂ) (h : π.Support S) (tw : π.Twist π' (absPow s)) : ∃ S', π'.Support S' ∧ supportParameters par S' = (supportParameters par S).map (nu s * ·) := by
  induction h with
  | cusp ρ c => exact ⟨_, .cusp _ ((Irr.Twist.supercuspidal (χ := absHom s) tw (continuous_absHom s)).1 c), by simp [supportParameters, B.twist _ _ s tw]⟩
  | step h π τ τ' S S' e _ _ i i' =>
    obtain ⟨_, b⟩ := τ.exists_twist s
    obtain ⟨_, b'⟩ := τ'.exists_twist s
    obtain ⟨_, c, d⟩ := i b
    obtain ⟨_, c', d'⟩ := i' b'
    exact ⟨_, .step h _ _ _ _ _ (embeds_twist e tw b b') c c', by simp only [supportParameters, Multiset.map_add] at *; rw [d, d']⟩

variable (H : Ctx L R a ε par)
include H
theorem hasSupport (h : π.Support S) : ∃ T : Multiset (Form K × ℝ), HasSupport π T ∧ supportParameters par S = T.map (fun g => nu g.2 * fun z : CompletionLanglandsSubgroup t => R t (FunctorialLifts₂.sat g.1) z) ∧
    ∀ g ∈ T, Irred (fun z : CompletionLanglandsSubgroup t => R t (FunctorialLifts₂.sat g.1) z) ∧ NoMonodromy fun z : CompletionLanglandsSubgroup t => R t (FunctorialLifts₂.sat g.1) z := by
  have B := H.built.bijection
  induction h with
  | cusp ρ c =>
    obtain ⟨u, x, h⟩ := (B.supercuspidal ρ).1 c
    have e := B.twist _ _ x (ρ.twist_twist _ (continuous_absHom x))
    obtain ⟨γ, G⟩ := H.built.global.discrete _ ((B.discrete _).2 (e ▸ h))
    have e' := e.symm.trans (H.built.global.compatible _ _ G)
    obtain ⟨φ, hφ, i, d, rfl⟩ := G
    refine ⟨_, .cusp ⟨_, ρ.pos, φ, hφ⟩ (-x) ρ c ⟨_, i, d, fun g => LinearMap.ext fun y => ?_⟩, ?_, fun g m => ?_⟩
    · rw [Deligne.IrreducibleLocalComponents.absDet_eq, ofReal_neg, absPow_neg]
      exact (inv_smul_smul₀ (absPow_ne_zero _ _) _).symm
    · exact congrArg singleton (by beta_reduce; rw [← e', ofReal_neg, nu_neg_mul])
    · rw [Multiset.mem_singleton.1 m, ← e']
      exact ⟨h, noMonodromy_nu _ u⟩
  | @step n m m' h π τ τ' S S' e _ _ i i' =>
    obtain rfl : n = m' + m := by omega
    obtain ⟨T, b, c, d⟩ := i
    obtain ⟨T', b', c', d'⟩ := i'
    exact ⟨_, .step π τ' τ T' T (Deligne.IrreducibleLocalComponents.isJacquet e) b' b, by simp only [supportParameters, Multiset.map_add] at *; rw [c, c', add_comm],
      fun g m => (Multiset.mem_add.1 m).elim (d' g) (d g)⟩

theorem support_zero [Footing] (P : St_parts t) (i : Irred σ) (u : NoMonodromy σ) (e : par π = σ * sym k) (h : π.Support S) : supportParameters par S = seg σ 0 k := by
  obtain ⟨γ, G⟩ := H.built.global.discrete π ((H.built.bijection.discrete _).2 ((P.irred _).2 ⟨σ, k, i, u, e⟩))
  have e' := e.symm.trans (H.built.global.compatible _ _ G)
  obtain ⟨φ, hφ, j, d, rfl⟩ := G
  obtain ⟨T, b, c, f⟩ := hasSupport H h
  have s := ((Deligne.s_support K H.set.good R H.laws (Deligne.s_inputs K resultOf H.set.good (Pairs.factors K (s_rules H.set).premises) R H.laws)).1 p t v ⟨_, π.pos, φ, hφ⟩ π T
    H.set.place ⟨_, _, d, by simp [absDet]⟩ b).2
  have := eq_of_sum (T := T.map fun g => (g.2, fun z : CompletionLanglandsSubgroup t => R t (FunctorialLifts₂.sat g.1) z)) (T' := (Multiset.range (k + 1)).map fun j : ℕ => ((0 + k / 2 - j : ℝ), σ))
    (Multiset.forall_mem_map_iff.2 fun g m => (f g m).1) (Multiset.forall_mem_map_iff.2 fun _ _ => i) fun θ g => by
      let g' : CompletionLanglandsSubgroup t := ⟨(g.1.1, QuaternionForms.Spin.ofCircle (Circle.exp θ)), g.2⟩
      have := (congrFun e' g').trans (s g'.1 g'.2 θ (exp_ofReal_mul_I_re θ))
      rw [Multiset.map_map, Multiset.map_map]
      refine ((congrArg _ (Multiset.map_congr rfl fun y m => congrArg _ ((f y m).2 g ⟨(g.1.1, 1), g.2⟩ rfl))).trans this.symm).trans ?_
      rw [Pi.mul_apply, sym, QuaternionForms.spinChar_ofCircle, Finset.mul_sum, u g' g rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Circle.coe_exp, ← exp_int_mul, mul_comm]
      exact congrArg (exp · * σ g) (by push_cast; ring)
  simpa only [c, seg, Multiset.map_map, Function.comp_def] using congrArg (Multiset.map fun y => nu y.1 * y.2) this

theorem support [Footing] (P : St_parts t) (i : Irred σ) (u : NoMonodromy σ) (e : par π = nu x * σ * sym k) (h : π.Support S) : supportParameters par S = seg σ x k := by
  obtain ⟨π₀, tw⟩ := π.exists_twist (-x)
  obtain ⟨S', b, c⟩ := support_twist H.built.bijection _ h tw
  have := congrArg (Multiset.map (nu x * ·)) (c.symm.trans (support_zero H P i u (k := k) (by rw [H.built.bijection.twist _ _ _ tw, e, mul_assoc, nu_neg_mul]) b))
  simp only [Multiset.map_map, seg, Function.comp_def, nu_mul_neg] at this
  refine this.trans (Multiset.map_congr rfl fun j _ => ?_)
  rw [← mul_assoc, ← nu_add]
  exact congrArg (nu · * σ) (by push_cast; ring)

end SegmentsLc

end GeneralLinearForms.LocalBijection
