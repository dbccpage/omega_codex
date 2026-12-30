import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.MaximalCompactRestriction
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

namespace LevelsLc
open BoundedParameterInverseRoots GeneralLinearForms.Cuspidal
variable {n m m' : ℕ} {π π' π'' : Irr v n} {τ σ : Irr v m} {τ' σ' : Irr v m'}
variable (ε par) in
def Rel (π π' : Irr v n) : Prop := IsoOnMaximalCompact π π' ∧ (degreeZero t).EqOn (par π) (par π') ∧ ∀ β P β' P', Factors v ε (par π) β P → Factors v ε (par π') β' P' → β.card = β'.card
omit [AdeleTopologyProperties K] in
theorem conductor_eq {φ φ' : CompletionLanglandsSubgroup t → ℂ} (h : (degreeZero t).EqOn φ φ') {β β' : Multiset ℂ} (c : β.card = β'.card) : conductor φ β = conductor φ' β' :=
  EpsilonFactors₂.Equal.artin_congr ⟨QuaternionForms.Local.Fields.isOpen_inertia.inter ((Uniq.isOpen_embeddingStabilizer t).preimage (by fun_prop : Continuous fun τ : WeilGroup p => ((τ, 1) : LG p))), inf_le_left⟩
    (fun τ k => (Subtype.val_injective.extend_apply φ 0 ⟨(τ, 1), k.2⟩).trans ((h k.1).trans (Subtype.val_injective.extend_apply φ' 0 ⟨(τ, 1), k.2⟩).symm)) c

variable (H : Ctx L R a ε par) (F : St_factors v t ε)
include H F
theorem ex (π : Irr v n) : ∃ β P, Factors v ε (par π) β P := have ⟨_, h, _⟩ := F.factors n _ (H.built.bijection.parameter π); ⟨_, _, h⟩
theorem trans (h : Rel ε par π π') (h' : Rel ε par π' π'') : Rel ε par π π'' := have ⟨_, _, k⟩ := ex H F π'
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun _ _ _ _ a b => (h.2.2 _ _ _ _ a k).trans (h'.2.2 _ _ _ _ k b)⟩
theorem twist {s} (h : π.Twist π' (absPow s)) : Rel ε par π π' := by
  have e := H.built.bijection.twist π π' s h
  refine ⟨of_twist h, fun g c => by simp [e, nu_of_deg _ c], fun β P β' P' a b => ?_⟩
  beta_reduce at a b
  rw [e] at b
  rw [(F.unique _ _ _ _ _ b (F.shift _ _ _ s a)).1, Multiset.card_map]
theorem sum {h : m + m' = n} (A : ∃ ℓ, π.IsInduced h τ τ' ℓ) (A' : ∃ ℓ, π'.IsInduced h σ σ' ℓ) (e : par π = par τ + par τ') (e' : par π' = par σ + par σ')
    (i : Rel ε par τ σ) (i' : Rel ε par τ' σ') : Rel ε par π π' := by
  refine ⟨induced A.choose_spec A'.choose_spec i.1 i'.1, fun g c => by simp [e, e', i.2.1 c, i'.2.1 c], fun β P β' P' a b => ?_⟩
  obtain ⟨_, _, c⟩ := ex H F τ
  obtain ⟨_, _, c'⟩ := ex H F τ'
  obtain ⟨_, _, d⟩ := ex H F σ
  obtain ⟨_, _, d'⟩ := ex H F σ'
  beta_reduce at a b
  rw [e] at a
  rw [e'] at b
  rw [(F.unique _ _ _ _ _ a (F.add _ _ _ _ _ _ c c')).1, (F.unique _ _ _ _ _ b (F.add _ _ _ _ _ _ d d')).1, Multiset.card_add, Multiset.card_add,
    i.2.2 _ _ _ _ c d, i'.2.2 _ _ _ _ c' d']
theorem tempered [Footing] (h : π.Tempered) (h' : π'.Tempered) (e : (degreeZero t).EqOn (par π) (par π')) : Rel ε par π π' := by
  induction n using Nat.strong_induction_on with | _ n ih
  have B := H.built.byLimits
  obtain ⟨δ, ρ, hδ, hρ, E⟩ : ∃ δ ρ, Irred δ ∧ Eff ρ ∧ par π = δ + ρ := by
    obtain ⟨s, i, E⟩ := UnitaryCharacterTheory.split (B.eff h)
    induction s using Multiset.induction_on with
    | empty => exact (B.ne_zero h E.symm).elim
    | cons δ s => exact ⟨δ, s.sum, i _ (by simp), eff_sum fun ψ c => (i ψ (by simp [c])).1, by simp [← E]⟩
  obtain ⟨y, u⟩ := clifford_of_inner_restriction_ne_zero H.set.place (B.eff h') hδ fun z => by
    rw [show par π' ∘ (Zero t).subtype = δ ∘ (Zero t).subtype + ρ ∘ (Zero t).subtype from funext fun g => (e g.2).symm.trans (congrFun E _),
      UnitaryCharacterTheory.innerProduct_add_left₂ (eff_res hδ.1) (eff_res hρ) (eff_res hδ.1)] at z
    exact UnitaryCharacterTheory.ne_zero hδ (ParameterAdditivity.eq_zero hδ.1 (congrFun (UnitaryCharacterTheory.eq_zero_of_innerProduct_self (eff_res hδ.1) (by omega)) 1))
  obtain ⟨ρ', hρ', E'⟩ : ∃ ρ', Eff ρ' ∧ par π' = nu ((-y : ℝ) * I) * δ + ρ' := ⟨_, eff_twist (-y) u, by simp [mul_sub, nu_neg_mul]⟩
  have e' : (degreeZero t).EqOn ρ ρ' := fun g c => by simpa [E, E', nu_of_deg _ c] using e c
  by_cases z : ρ = 0
  · obtain ⟨σ, w, -, k⟩ := B.exists_twist H.set h (-y)
    refine twist H F (w.congr (.refl _) ((H.built.bijection.injective _ _).1 ?_))
    rw [k, E, E', ParameterAdditivity.eq_zero hρ' ((e' deg_one).symm.trans (congrFun z 1)), z, add_zero, add_zero]
  obtain ⟨m, τ, a, rfl⟩ := s_onto H.set B δ hδ.1 (UnitaryCharacterTheory.ne_zero hδ)
  obtain ⟨σ, w, b, k⟩ := B.exists_twist H.set a (-y)
  obtain ⟨m', τ', a', rfl⟩ := s_onto H.set B ρ hρ z
  obtain ⟨r, σ', b', rfl⟩ := s_onto H.set B ρ' hρ' fun c => z (ParameterAdditivity.eq_zero hρ ((e' deg_one).trans (congrFun c 1)))
  obtain rfl : r = m' := by exact_mod_cast (B.map_one b').symm.trans ((e' deg_one).symm.trans (B.map_one a'))
  beta_reduce at E E'
  have d : m + r = n := by
    have := congrFun E 1
    rw [Pi.add_apply, B.map_one h, B.map_one a, B.map_one a'] at this
    exact_mod_cast this.symm
  rw [← k] at E'
  exact sum H F ((((s_tempered H.set).2 _ _ _ d τ τ' a a').2 π ((H.built.bijection.sum d _ _ _ a a').2 E)).2)
    ((((s_tempered H.set).2 _ _ _ d σ σ' b b').2 π' ((H.built.bijection.sum d _ _ _ b b').2 E')).2) E E' (twist H F w) (ih r (by have := τ.pos; omega) a' b' e')
theorem standard [Footing] (G : GivesData par) {l} (h : π.LanglandsData True l) : ∃ π₀ : Irr v n, π₀.Tempered ∧ Rel ε par π₀ π := by
  induction h with
  | one π τ x a w => exact ⟨τ, a, twist H F w⟩
  | cons h π σ π' d l a b c e i ih ih' =>
    obtain ⟨τ, k, r⟩ := ih
    obtain ⟨τ', k', r'⟩ := ih'
    obtain ⟨⟨π₀, u⟩, w⟩ := (s_tempered H.set).2 _ _ _ h τ τ' k k'
    refine ⟨π₀, (w π₀ u).1, sum H F (w π₀ u).2 (i trivial) ((H.built.bijection.sum h _ _ _ k k').1 u) ?_ r r'⟩
    rw [show par π = _ from (G _ π).2 _ _ (.cons h π σ π' d l a b c e i), show par σ = _ from (G _ σ).2 _ _ a, show par π' = _ from (G _ π').2 _ _ b]
    simp
end LevelsLc

open LevelsLc in
theorem c_levels [Footing] (H : Ctx L R a ε par) (F : St_factors v t ε) (G : GivesData par) : KeepsLevels ε par := by
  intro m π l β P c d f e
  obtain ⟨π₀, a, r⟩ := standard H F G d
  obtain ⟨π₁, γ, g, -, u⟩ := H.built.global.dense π₀ a _ univ_mem
  have b := H.set.global_tempered g
  replace r := LevelsLc.trans H F (tempered H F b a u) r
  obtain ⟨β₁, P₁, f₁⟩ := ex H F π₁
  exact r.1.level (global H g ((F.bounded _ _ _ (H.built.byLimits.eff b)).1 f₁).1 ((conductor_eq r.2.1 (r.2.2 _ _ _ _ f₁ f)).trans e))

end GeneralLinearForms.LocalBijection
