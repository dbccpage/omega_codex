import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.LocalConverseTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.TemperedParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopesAndTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopeDecomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Constants)
open GeneralLinearForms.Cuspidal (Eff)

namespace LocalBijectionUniqueness
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {ε : Constants} {par par' : Map v t} {n : ℕ}

structure Weak (par : Map v t) : Prop where
  parameter {n : ℕ} (π : Irr v n) : IsParameter n (par π)
  tempered {n : ℕ} (π : Irr v n) : π.Tempered → Eff (par π)
  twist {n : ℕ} (π π' : Irr v n) s : π.Twist π' (absPow s) → par π' = nu s * par π
  langlands {n m m' : ℕ} (h : m + m' = n) (π : Irr v n) (τ : Irr v m) (τ' : Irr v m') (x : ℝ) : Slopes (par τ) {x} → Slopes (par τ') (Set.Ioi x) →
    π.Embeds h τ τ' → par π = par τ + par τ'

theorem differentiable {P : ℂ → ℂ} (h : P ∈ laurent v) : Differentiable ℂ P := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact (differentiable_neg.const_cpow (.inl Pairs.Cell.q0)).zpow (.inl EpsilonFactors₂.Loc.residueCpow_ne_zero)
  | zero => exact differentiable_const 0
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.const_smul c

theorem eq_of_line {P P' : ℂ → ℂ} (h : P ∈ laurent v) (h' : P' ∈ laurent v) (e : ∀ y : ℝ, P (1 / 2 + y * I) = P' (1 / 2 + y * I)) : P = P' := by
  refine AnalyticOnNhd.eq_of_frequently_eq (fun s _ => (differentiable h).analyticAt s) (fun s _ => (differentiable h').analyticAt s) (z₀ := 1 / 2)
    (Tendsto.frequently (l₁ := 𝓝[≠] (0 : ℝ)) (f := fun y : ℝ => 1 / 2 + y * I) ?_ (.of_forall e))
  exact tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun y => by simp⟩

variable [AdeleTopologyProperties K] {L : Pairs.Place v} {R : Family} (H : Setting t L R)
include H
theorem iso [Footing] (z : 0 < n) (k : KeepsFactors ε par (n + 1) n) (k' : KeepsFactors ε par' (n + 1) n) (ih : ∀ σ : Irr v n, par' σ = par σ) {π π' : Irr v (n + 1)}
    (a : π.Tempered) (a' : π'.Tempered) (e : par' π' = par π) : π.Iso π' := by
  obtain ⟨A, -, f⟩ := H.fits a
  obtain ⟨A', -, f'⟩ := H.fits a'
  refine Lim.iso_of_fits f (Lim.space_ext (s_converse H n z _ _ (H.regular a f) (H.regular a' f') fun M hM => ?_) ▸ f')
  obtain ⟨M', ⟨σ, γ, g, s, -⟩, -, b⟩ := (H.symmetric₀ n M hM).1
  have c := H.global_tempered g
  have d := Lim.model_inv (B := M.toSpace) (H.regular c s) s (by rw [b]; exact ((Set.image_image ..).trans ((Set.image_congr fun w _ => Lim.bar_bar w).trans (Set.image_id _))).symm)
  obtain ⟨u, β, P, l, x, r, y, F⟩ := k n.le_succ π σ _ _ _ H.std L.unif a c
  obtain ⟨u', β', P', l', x', r', y', F'⟩ := k' n.le_succ π' σ _ _ _ H.std L.unif a' c
  simp only [e, ih] at r' y'
  obtain rfl := Pairs.s_rootsUnique K (Pairs.s_degrees K) p t v _ _ _ _ H.place (fun _ _ => rfl) r r'
  obtain rfl := eq_of_line l l' fun s => (y s).trans (y' s).symm
  obtain rfl : u = u' := have := σ.nontrivial; smul_left_injective ℂ one_ne_zero (x.symm.trans x')
  rw [d, Lim.model_eq (H.regular a f) f] at F
  rw [d, Lim.model_eq (H.regular a' f') f'] at F'
  exact ⟨β, _, List.forall_mem_cons.2 ⟨F, List.forall_mem_singleton.2 F'⟩⟩

open ParameterBijection in
theorem unique [Footing] (B : IsBijection par) (W : Weak par') (one : ∀ π : Irr v 1, par' π = par π) (k : ∀ n, KeepsFactors ε par (n + 1) n ∧ KeepsFactors ε par' (n + 1) n)
    (n) (π : Irr v n) : par' π = par π := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  have S := s_slopes H.place
  have te (π : Irr v n) (a : π.Tempered) : par' π = par π := by
    obtain ⟨π₀, e⟩ := B.surjective _ π.pos (W.parameter π)
    obtain _ | _ | n := n
    · exact absurd π.pos (lt_irrefl 0)
    · exact one π
    · exact e.symm.trans ((B.injective ..).2 (iso H n.succ_pos (k _).1 (k _).2 (ih _ (Nat.lt_succ_self _)) ((B.tempered _).2 (e ▸ W.tempered π a)) a e.symm))
  obtain ⟨o, s⟩ := (S.1 _ _).1 (B.parameter π)
  obtain ⟨x, ψ, ψ', z, a, a', e⟩ := slopes_split s fun z => π.pos.ne' (Nat.cast_eq_zero.1 (o.symm.trans (congrFun z 1)))
  obtain rfl | z' := eq_or_ne ψ' 0
  · obtain ⟨σ, b⟩ := π.exists_twist (-x)
    rw [W.twist _ _ _ b.absPow_neg, B.twist _ _ _ b.absPow_neg, te σ ((B.tempered σ).2 (by rw [B.twist _ _ _ b, e, add_zero]; exact slopes_single.1 a))]
  obtain ⟨m, m0, c⟩ := slopes_rank S a z
  obtain ⟨m', m0', c'⟩ := slopes_rank S a' z'
  obtain ⟨τ, rfl⟩ := B.surjective _ m0 c
  obtain ⟨τ', rfl⟩ := B.surjective _ m0' c'
  have h : m + m' = n := by rw [e, Pi.add_apply, ParameterSlopeDecomposition.param_one c, ParameterSlopeDecomposition.param_one c'] at o; exact_mod_cast o
  have b := (B.langlands h π τ τ' x a a').2 e
  rw [← ih m (by omega)] at a e
  rw [← ih m' (by omega)] at a' e
  exact (W.langlands h π τ τ' x a a' b).trans e.symm
end LocalBijectionUniqueness

theorem s_unique [Footing] : St_unique := fun K _ _ _ _ v _ _ _ good hv B B' => by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨L, hL⟩ := Pairs.exists_standard' K
  obtain ⟨R, A, -, h⟩ := Footing.fields.2
  exact LocalBijectionUniqueness.unique (L := L v) ⟨hv, good, (h K good).1.parameters.1, hL v⟩ B ⟨B'.parameter, fun π => (B'.tempered π).1, B'.twist, fun h π τ τ' x a b => (B'.langlands h π τ τ' x a b).1⟩

end GeneralLinearForms.LocalBijection
