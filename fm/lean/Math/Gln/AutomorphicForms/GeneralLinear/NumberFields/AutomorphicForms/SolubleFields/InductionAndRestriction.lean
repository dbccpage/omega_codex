import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ProjectionFormula
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.InfinitePlacesNaturality

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)
open GeneralLinearForms.Local (TraceMatchesFrobenius)

namespace Move
theorem mul {K H : Type} [Field K] [NumberField K] [Group H] [TopologicalSpace H] {Fr : Pl K → H → Prop} {φ ψ γ δ} (h : TraceMatchesFrobenius Fr φ γ) (h' : TraceMatchesFrobenius Fr ψ δ) : TraceMatchesFrobenius Fr (φ * ψ) (tn γ δ) :=
  ⟨⟨_, h.1.choose_spec.mul h'.1.choose_spec⟩, (h.2.and h'.2).mono fun v ⟨a, b⟩ u hu j => by rw [tn, NoTransfers.powerSum_tensor₆, ← a u hu, ← b u hu]; rfl⟩
end Move

theorem s_move : St_move := by
  intro st pr M R liftingCondition T r k K _ _ _ _ _
  obtain ⟨y, hy⟩ := ((liftingCondition.rules k).2.2.2 ⟨2, Nat.prime_two⟩).1.ex (((M.e _).comp (M.ε K)).comp (algebraMap k K))
  have hy : ∀ a, M.gal y (M.ε k a) = M.ε K (algebraMap k K a) := fun a => (M.e _).injective (hy a)
  have m : ∀ u ∈ M.H K, y⁻¹ * u * y ∈ M.H k := fun u hu => (M.mem k _).2 fun a => by
    simp only [map_mul, AlgEquiv.mul_apply, hy, (M.mem K u).1 hu]
    simp [← hy]
  obtain ⟨θ, fr⟩ := T.frob
  have key : ∀ c, R K c → R k (ind K c) ∧ ∀ φ γ φ' γ', TraceMatchesFrobenius (M.Fr k) φ γ → TraceMatchesFrobenius (M.Fr K) φ' γ' → (∀ u ∈ M.H K, extend φ' u = extend φ (y⁻¹ * u * y)) →
      ∀ᶠ p in cofinite, ∀ j : ℕ+, sm (tn c γ') p j = sm (tn c (res K γ)) p j := fun c hc => by
    obtain ⟨ψ, tψ⟩ := (T.rep K c).1 hc
    obtain ⟨e, Ψ, cΨ, hΨ⟩ := st _ _ _ y (M.isOpen k) (M.isOpen K) (T.index K) m _ ψ tψ.1.choose_spec
    obtain ⟨ε, tε⟩ := T.sys k Ψ e cΨ
    have rε := (T.rep k ε).2 ⟨_, tε⟩
    have one : ∀ φ γ φ' γ', TraceMatchesFrobenius (M.Fr k) φ γ → TraceMatchesFrobenius (M.Fr K) φ' γ' → (∀ u ∈ M.H K, extend φ' u = extend φ (y⁻¹ * u * y)) →
        ∀ᶠ p in cofinite, ∀ j : ℕ+, sm (tn ε γ) p j = sm (tn c γ') p j := fun φ γ φ' γ' t t' h =>
      ((fr k _ _ (Move.mul tε t)).and (fr K _ _ (Move.mul tψ t'))).mono fun p ⟨a, b⟩ j => by rw [← a, ← b, hΨ _ φ φ' t.1.choose_spec h]
    have eq : ε =ᶠ[cofinite] ind K c := pr.sep k _ _ ((r.ring k).1.tm _ rε) ((pr.proj k K c 0).1 ((r.ring K).1.tm _ hc)) fun x hx => by
      obtain ⟨χ, t, -⟩ := (liftingCondition.rules k).2.2.1.chr x hx
      obtain ⟨χ', t', h⟩ := GoodFieldModel.InfinitePlacesNaturality.base (E := K) liftingCondition t (.of_forall fun _ => rfl) y hy
      exact (one _ _ _ _ ⟨t.1, t.2.1⟩ ⟨t'.1, t'.2.1⟩ h).mono fun p a j => (a j).trans ((pr.proj k K c _).2.2 p j).symm
    refine ⟨(r.ring k).1.congr _ _ rε eq, fun φ γ φ' γ' t t' h => ?_⟩
    filter_upwards [one _ _ _ _ t t' h, Proj.fibrePowerSum_congr_of_eventuallyEq (α := tn ε γ) (β := tn (ind K c) γ) (eq.mono fun v hv => by simp only [tn, hv])] with p a b j
    rw [← a, b, (pr.proj k K c γ).2.2]
  refine ⟨fun c hc => (key c hc).1, fun γ hγ => ?_⟩
  obtain ⟨φ, t⟩ := (T.rep k γ).1 hγ
  obtain ⟨d, c⟩ := t.1
  have c' : IsChar d fun u : M.H K => φ ⟨_, m u u.2⟩ := c.comp (((MulAut.conj y).symm.toMonoidHom.comp (M.H K).subtype).codRestrict _ fun u => m u u.2)
    (Continuous.subtype_mk (show Continuous fun u : M.H K => y⁻¹ * u * y by fun_prop) _)
  obtain ⟨δ, tδ⟩ := T.sys K ⟨_, c'.continuous⟩ d c'
  have rδ := (T.rep K δ).2 ⟨_, tδ⟩
  refine (r.ring K).1.congr _ _ rδ (pr.sep K _ _ ((r.ring K).1.tm _ rδ) ((pr.proj k K 0 γ).2.1 ((r.ring k).1.tm _ hγ)) fun x hx => ?_)
  simpa only [Proj.tensor_character_right_eq_twist, Proj.character_tensor_eq_twist] using (key _ (r.low K _ _ 1 one_le_two (NoTransfers.rk_chr hx))).2 _ _ _ _ t tδ fun u hu => by
    simp only [extend, hu, m _ hu, dite_true, ContinuousMap.coe_mk]

end GeneralLinearForms.Soluble
