import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.ZetaIntegralIdeal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace StandardLc
open Polynomial GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor
variable {n : ℕ} {β β' γ : Multiset ℂ} {P P' : ℂ → ℂ} {π π' : Irr v n}
omit [AdeleTopologyProperties K] in
theorem bezout (h : ∀ z ∈ γ, ∀ w ∈ β, z * w ≠ q v) : ∃ A ∈ laurent v, ∃ B ∈ laurent v, ∀ s, A s * eulerFactorPolynomial γ (qs v s) + B s * eulerFactorPolynomial β (qs v (1 - s)) = 1 := by
  have q0 := EpsilonFactors₂.Loc.q0 v
  obtain ⟨a, b, h⟩ : IsCoprime (eulerPolynomial₃ γ) (β.map fun z : ℂ => X - C (z / q v)).prod := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun x => by_contra fun hx => ?_
    simp only [not_or, not_not, coe_aeval_eq_eval, ← eul_eval, eulerFactorPolynomial, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map, Multiset.map_map,
      Function.comp, eval_sub, eval_X, eval_C, ne_eq] at hx
    obtain ⟨⟨z, hz, e⟩, w, hw, e'⟩ := hx
    rw [sub_eq_zero] at e e'
    rw [e', ← mul_div_assoc, eq_div_iff q0, one_mul] at e
    exact h z hz w hw e.symm
  refine ⟨_, Laurent.poly Laurent.self a, _, Laurent.poly Laurent.self (b * X ^ β.card), fun s => ?_⟩
  have e : ∀ β : Multiset ℂ, (β.map fun z : ℂ => X - C (z / q v)).prod.eval (qs v s) = qs v s ^ β.card * eulerFactorPolynomial β (qs v (1 - s)) := fun β => by
    rw [Laurent.qs_one_sub]
    induction β using Multiset.induction_on with
    | empty => simp [eulerFactorPolynomial]
    | cons z β ih =>
      have := EpsilonFactors₂.Loc.residueCpow_ne_zero (v := v) s
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, ih, eulerFactorPolynomial, eval_sub, eval_X, eval_C, Multiset.card_cons]
      generalize (Multiset.prod _ : ℂ) = u
      field_simp
      ring
  have := congrArg (eval (qs v s)) h
  simp only [eval_add, eval_mul, e, ← eul_eval, eval_one, eval_pow, eval_X] at this ⊢
  linear_combination this
theorem across' (S : IsStandard L.μ L.ψ) (d : π.IsContragredient π') (E : π.Equation L.μ L.ψ β β' P) (m : ∃ (k : ℤ) (c : ℂ), c ≠ 0 ∧ ∀ s, P s = c * qs v s ^ k) {F}
    (h : F ∈ quotients L.μ β (coeffs π.ρ)) : (fun s => F (1 - s)) ∈ quotients L.μ β' (coeffs π'.ρ) := by
  have := L.self.haar
  obtain ⟨k, c, c0, m⟩ := m
  convert ideal π' (Laurent.bar (Laurent.const_mul_zpow_mem_laurent c⁻¹ (-k))).2 (coeffs_dual d ▸ across S E h) using 2 with s
  have := zpow_ne_zero k (EpsilonFactors₂.Loc.residueCpow_ne_zero (v := v) (1 - s))
  simp only [Pi.mul_apply, m, _root_.zpow_neg]
  field_simp
theorem whole (S : IsStandard L.μ L.ψ) (d : π.IsContragredient π') (E : π.Equation L.μ L.ψ β β' P) (E' : π'.Equation L.μ L.ψ β' β P')
    (m : ∃ (k : ℤ) (c : ℂ), c ≠ 0 ∧ ∀ s, P s = c * qs v s ^ k) (m' : ∃ (k : ℤ) (c : ℂ), c ≠ 0 ∧ ∀ s, P' s = c * qs v s ^ k) (x : ℝ)
    (G : (fun s => eulerFactorPolynomial γ (qs v s)) ∈ quotients L.μ β' (coeffs π'.ρ)) (b : ∀ z ∈ β, ‖z‖ ≤ q v ^ (-x)) (g : ∀ z ∈ γ, ‖z‖ ≤ q v ^ (- -x)) : π.StandardFactors L.μ L.ψ β β' P := by
  have := L.self.haar
  obtain ⟨A, hA, B, hB, e⟩ := bezout (v := v) (γ := γ) (β := β) fun z hz w hw e => by
    have k := mul_le_mul (g z hz) (b w hw) (norm_nonneg _) (Real.rpow_nonneg q_pos.le _)
    rw [← norm_mul, e, ← Real.rpow_add q_pos, neg_add_cancel, Real.rpow_zero, norm_real, Real.norm_of_nonneg q_pos.le] at k
    exact k.not_gt (EpsilonFactors₂.Loc.q1 v)
  have o : (1 : ℂ → ℂ) ∈ quotients L.μ β' (coeffs π'.ρ) := (funext e : _ = (1 : ℂ → ℂ)) ▸ add_mem (ideal π' hA G) (ideal π' hB (across' S d E m (eul_mem π)))
  have o' : (1 : ℂ → ℂ) ∈ quotients L.μ β (coeffs π.ρ) := across' S d.symm E' m' o
  exact ⟨E, quotients_le.antisymm fun A h => mul_one A ▸ ideal π h o', quotients_le.antisymm fun A h => coeffs_dual d ▸ mul_one A ▸ ideal π' h o⟩

variable (H : Ctx L R a ε par) (F : St_factors v t ε)
include H
theorem par_dual (d : π.IsContragredient π') : par π' = dual (par π) := funext ((H.loc.correspondence.duals n π π').1 d)
include F
theorem ex (π : Irr v n) : ∃ β P β' P', Factors v ε (par π) β P ∧ Factors v ε (dual (par π)) β' P' :=
  have h := H.built.bijection.parameter π
  have ⟨x, a, _⟩ := F.factors n _ h
  have ⟨y, b, _⟩ := F.factors n _ (F.closed n n _ _ h h).1
  ⟨_, _, _, _, a, b⟩
theorem discrete [Footing] (d : π.Discrete) (f : Factors v ε (par π) β P) (f' : Factors v ε (dual (par π)) β' P') : π.Equation L.μ L.ψ β β' P := by
  obtain ⟨γ, g⟩ := H.built.global.discrete π d
  have e := H.built.global.compatible π γ g
  have r : Roots v (par π) (lr γ v) := CuspWhittakerModels.roots_of (H.set.recAt.factor p t v γ (LocalBijectionSurjective.of_global g) H.set.place) fun x => (congrFun e x).symm
  have ef := (H.built.bijection.tempered π).1 d.1
  obtain ⟨φ, hφ, i, c, rfl⟩ := g
  obtain ⟨D, hD⟩ := Main.Top.adelic_analysis_aux_one K
  obtain ⟨ε₀, -, Z⟩ := Deligne.endConstantsOf
  have := L.self.haar
  have has : Has ⟨1, fun _ => ⟨n, π.pos, φ, hφ⟩, 0⟩ (FunctorialLifts₂.sat ⟨n, π.pos, φ, hφ⟩) :=
    ⟨fun _ => rfl, (s_model K _ _ _ _ _ c).1.mono fun v h => ⟨fun _ => _, fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat h, by simp⟩⟩
  obtain ⟨rfl, rfl⟩ := F.unique _ _ _ _ _ f ((F.bounded _ _ _ ef).2 ⟨r, Deligne.ShellInnerProducts.epsilon_mem _ D, fun y => by
    obtain ⟨k, ch⟩ := ef
    rw [((Z K).2 R H.set.good H.set.recAt).1 _ _ D p t v y has hD H.set.place, Deligne.factor, Deligne.factor, EpsilonFactorSign.onWeil_extend,
      ((Z K).1 p t v _ _ H.set.place (EpsilonFactorSign.isChar ch y)).1 ε H.loc.constants, e]
    rfl⟩)
  obtain rfl := Pairs.s_rootsUnique K (Pairs.s_degrees K) p t v _ _ _ _ H.set.place (fun _ _ => rfl) ((F.bounded _ _ _ (F.bar _ 0 ef).2.1).1 f').1 ((F.bar _ _ ef).2.2 r)
  intro Φ hΦ c' hc
  obtain ⟨G, G', b, b', k⟩ := ((s_rules H.set).premises.2.2.2.2.2 _ v _ _ i c (EpsilonFactors₂.epsilonExponentAndRootNumber v _).1 (EpsilonFactors₂.epsilonExponentAndRootNumber v _).2).2 rfl L.μ D hD Φ hΦ c' hc
  refine ⟨G, G', of_quotient b, fourier_eq H.set.std ▸ of_quotient b', fun s => (k s).trans ?_⟩
  have o : overSelfDual L.μ D n = 1 := by simpa [overSelfDual, ← L.norm_δ H.set.std hD] using congrArg (fun r => (r * √‖L.δ.val‖) ^ (n * n)) (L.self.ball 1)
  simp [o, Pairs.epsilon, EpsilonFactors₂.root, EpsilonFactors₂.cond, RealIsobaricSum.rank]
variable (S : St_split par) (step : St_step L)
include S step
theorem equation [Footing] (n : ℕ) : ∀ (π : Irr v n) {β β' P P'}, Factors v ε (par π) β P → Factors v ε (dual (par π)) β' P' → π.Equation L.μ L.ψ β β' P := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro π β β' P P' f f'
  obtain ⟨π₀, x, d, T⟩ | ⟨m, m', h, τ, τ', x, e, s, -⟩ := S n π
  · obtain ⟨_, _, _, _, g, g'⟩ := ex H F π₀
    have e := H.built.bijection.twist _ _ _ T
    obtain ⟨rfl, rfl⟩ := F.unique _ _ _ _ _ f (e ▸ F.shift _ _ _ x g)
    obtain ⟨rfl, -⟩ := F.unique _ _ _ _ _ f' (by
      convert F.shift _ _ _ (-x) g' using 1
      funext y; simp [e, dual, BoundedParameterInverseRoots.nu_inv])
    exact equation_twist T (discrete H F d g g')
  · obtain ⟨_, _, _, _, g, g'⟩ := ex H F τ
    obtain ⟨_, _, _, _, k, k'⟩ := ex H F τ'
    have := τ.pos
    have := τ'.pos
    rw [show par π = _ from s] at f f'
    obtain ⟨rfl, rfl⟩ := F.unique _ _ _ _ _ f (F.add _ _ _ _ _ _ g k)
    obtain ⟨rfl, -⟩ := F.unique _ _ _ _ _ f' (F.add _ _ _ _ _ _ g' k')
    exact step n m m' h π τ τ' _ _ _ _ _ _ e (ih m (by omega) τ g g') (ih m' (by omega) τ' k k')
theorem all [Footing] (first : St_first L) (n : ℕ) : ∀ (π : Irr v n) {β β' P P'}, Factors v ε (par π) β P → Factors v ε (dual (par π)) β' P' → π.StandardFactors L.μ L.ψ β β' P := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro π β β' P P' f f'
  have := L.self.haar
  have W {γ} := whole (γ := γ) H.set.std π.dual_dual (equation H F S step n π f f')
    (equation H F S step n π.dual (par_dual H π.dual_dual ▸ f') (par_dual H π.dual_dual.symm ▸ f)) (F.monomial _ _ _ f) (F.monomial _ _ _ f')
  have inv {φ : CompletionLanglandsSubgroup t → ℂ} {x : ℝ} (h : Slopes φ {x}) : Slopes (dual φ) (Set.Ici (-x)) := ContragredientDual.slopes_inv h fun y i => by simp [Set.eq_of_mem_singleton i]
  have le {φ : CompletionLanglandsSubgroup t → ℂ} {x : ℝ} (h : Slopes φ {x}) : Slopes φ (Set.Ici x) := ParameterBijection.slopes_mono h (by simp)
  obtain ⟨π₀, x, d, T⟩ | ⟨m, m', h, τ, τ', x, e, s, b, b', e'⟩ := S n π
  · have b : Slopes (par π) {x} := H.built.bijection.twist _ _ _ T ▸ ParameterSlopeDecomposition.slopes_single rfl ((H.built.bijection.tempered π₀).1 d.1)
    exact W x (eul_mem _) (fun z i => (F.size _ _ _ x f z i).2 (le b)) fun z i => (F.size _ _ _ (-x) f' z i).2 (inv b)
  · obtain ⟨_, _, γ, _, -, g'⟩ := ex H F τ
    obtain ⟨_, _, _, _, k, k'⟩ := ex H F τ'
    have := τ.pos
    refine W (γ := γ) x ?_ (fun z i => (F.size _ _ _ x f z i).2 ((show par π = _ from s) ▸ ParameterSlopeDecomposition.slopes_add (le b) (b'.elim le fun c => ParameterBijection.slopes_mono c Set.Ioi_subset_Ici_self)))
      fun z i => (F.size _ _ _ (-x) g' z i).2 (inv b)
    rw [show par π = _ from s] at f'
    obtain ⟨rfl, -⟩ := F.unique _ _ _ _ _ f' (F.add _ _ _ _ _ _ g' k')
    have o := (ih m' (by omega) τ' k k').2.2.ge (Laurent.const 1)
    rw [← coeffs_dual τ'.dual_dual] at o
    exact first _ _ _ _ _ _ _ _ (e' _ _ _ π.dual_dual τ.dual_dual τ'.dual_dual) (mul_one (fun s => eulerFactorPolynomial γ (qs v s)) ▸ quotients_more o γ)
end StandardLc

theorem c_standard [Footing] (H : Ctx L R a ε par) (F : St_factors v t ε) (S : St_split par) (step : ∀ L : Pairs.Place v, St_step L) (first : ∀ L : Pairs.Place v, St_first L) : KeepsStandard ε par := by
  intro n π μ ψ β β' P P' s f f'
  obtain ⟨δ, h, H'⟩ := H.change s L.unif
  exact StandardLc.all H' F S (step _) (first _) n π f f'

end GeneralLinearForms.LocalBijection
