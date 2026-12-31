import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.TransportOfZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Bijection
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.LocalConstantsContinuity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.EpsilonFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.DeterminantsAndTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Contragredient
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.WeilGroupAdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.ArtinMap
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.TateGaussSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)
open GeneralLinearForms.Cuspidal (Eff)
open Subgroup (inclusion)

namespace CorrespondenceTransport
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {v : Pl K} {v' : Pl K'} {n m m' : ℕ} {e : kv v ≃+* kv v'}
variable {p : Nat.Primes} {t : K →+* PadicAlgCl p} {t' : K' →+* PadicAlgCl p} {φ : CompletionLanglandsSubgroup t → ℂ} {ε : Constants} {a : Weil t →ₜ* (kv v)ˣ} {a' : Weil t' →ₜ* (kv v')ˣ}

omit [NumberField K] [NumberField K'] in
theorem slopes_comp (le : CompletionLanglandsSubgroup t' ≤ CompletionLanglandsSubgroup t) {S} : Slopes φ S → Slopes (φ ∘ inclusion le) S := by
  rintro ⟨c, s, f, rfl⟩
  refine ⟨c.mapRange (· ∘ inclusion le) rfl, (Finset.coe_subset.2 Finsupp.support_mapRange).trans s, fun x => (f x).imp fun _ k => k.comp _ (continuous_inclusion le), ?_⟩
  rw [Finsupp.sum_mapRange_index fun _ => mul_zero _]
  exact funext fun g => by simp only [Finsupp.sum, Function.comp, Finset.sum_apply]; rfl
omit [NumberField K] [NumberField K'] in
theorem extend_comp (w : CompletionLanglandsSubgroup t' = CompletionLanglandsSubgroup t) : Function.extend Subtype.val (φ ∘ inclusion w.le) 0 = Function.extend Subtype.val φ 0 := by
  generalize CompletionLanglandsSubgroup t' = H at w
  subst w
  rfl
theorem Match.hasLFactor_eq_of_match (h : Match e) (w : CompletionLanglandsSubgroup t' = CompletionLanglandsSubgroup t) : HasArtinLFactor t' v' = HasArtinLFactor t v := by
  unfold HasArtinLFactor LanglandsGroupStatements.primeDegreeK
  rw [w, h.q, Nat.cast_injective h.q]

variable (hε : IsDeligneLanglands ε) (ha : IsArtinMap t v a) (ha' : IsArtinMap t' v' a')
include hε ha
theorem eps_const [Footing] (d : ℕ) : ε t (fun _ => d) = 1 := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  rw [show (fun _ => (d : ℂ)) = d • fun w => ((1 : (kv v)ˣ →ₜ* Circle) (a w) : ℂ) from funext fun w => by simp, AddChar.map_nsmul_eq_pow,
    ((Deligne.s_tate K v 1).2 _ ((hε.tate K p t v a 1 _ ha).2 rfl)).1 rfl, one_pow]
include ha'
theorem eps_comp [Footing] (w : Weil t' = Weil t) {d} {σ : Weil t → ℂ} (c : Automorphic.IsChar d σ) : ε t' (σ ∘ inclusion w.le) = ε t σ := by
  have i := hε.ind K' K p t' t d σ _ w.ge c (Automorphic.isChar_const d)
  have : Subsingleton (Weil t' ⧸ (Weil t).subgroupOf (Weil t')) := Subgroup.subgroupOf_eq_top.2 w.le ▸ QuotientGroup.subsingleton_quotient_top
  rwa [show Deligne.induce t t' (σ - fun _ => (d : ℂ)) = σ ∘ inclusion w.le - fun _ => (d : ℂ) from funext fun g => ?_, AddChar.map_sub_eq_div, AddChar.map_sub_eq_div, eps_const hε ha, eps_const hε ha', div_left_inj] at i
  refine (finsum_eq_single _ (QuotientGroup.mk 1) fun x k => (k (Subsingleton.elim ..)).elim).trans ((dite_eq_left (Subgroup.mem_subgroupOf.2 (w.le (Subtype.prop _)))).trans (congrArg (· - (d : ℂ)) ?_))
  exact (fun k => (by simpa only [inv_inv] using (c.comp (inclusion w.le) (continuous_inclusion w.le)).map_conj g k⁻¹ : (σ ∘ inclusion w.le) (k⁻¹ * g * k) = _)) _
theorem Match.factor [Footing] (h : Match e) (w : Weil t' = Weil t) (c : Eff φ) (β y) :
    Deligne.factor ε t' v' (Function.extend Subtype.val φ 0) β y = Deligne.factor ε t v (Function.extend Subtype.val φ 0) β y := by
  obtain ⟨d, c⟩ := BoundedParameterInverseRoots.eff_twist y c
  rw [Deligne.factor, Deligne.factor, h.q, h.qs, ← eps_comp hε ha ha' w ((c.comp _ LocalConstantContinuity.continuous_up).of_eq rfl fun g => ?_)]
  · rfl
  exact (mul_comm ..).trans (congrArg₂ _ (Subtype.val_injective.extend_apply ..).symm (LocalConstantContinuity.nu_up y g))

omit hε ha ha'
variable {par : Map v t} (h : Match e) (w : Weil t' = Weil t)
def Match.carry (par : Map v t) : Map v' t' := fun π => par (h.pull π) ∘ inclusion (Subgroup.comap_mono w.le)
theorem Match.weak (B : IsBijection par) : LocalBijectionUniqueness.Weak (h.carry w par) where
  parameter π := have ⟨r, c, k⟩ := B.parameter (h.pull π); ⟨r.comp _, c.comp (continuous_subtype_val.subtype_mk _), fun _ => k _⟩
  tempered π c := ((B.tempered _).1 (h.tempered c)).imp fun _ k => k.comp _ (continuous_subtype_val.subtype_mk _)
  twist _ _ s c := funext fun _ => congrFun (B.twist _ _ s (h.twist c)) _
  langlands c _ _ _ x s s' k := funext fun _ => congrFun ((B.langlands c _ _ _ x (slopes_comp (Subgroup.comap_mono w.ge) s) (slopes_comp (Subgroup.comap_mono w.ge) s')).1 (h.embeds k)) _
include hε ha ha' in
theorem Match.keeps [Footing] (B : IsBijection par) (k : KeepsFactors ε par n m) : KeepsFactors ε (h.carry w par) n m := fun le π σ μ' ψ' ϖ s u b c => by
  obtain ⟨μ, ψ, s₀, P, i⟩ := h.standard s
  have := s.2.choose_spec.haar
  have := s₀.2.choose_spec.haar
  have w' : CompletionLanglandsSubgroup t' = CompletionLanglandsSubgroup t := congrArg (Subgroup.comap _) w
  obtain ⟨z, β, F, l, x, r, y, f⟩ := k le _ _ μ ψ _ s₀ (h.symm.unif u) (h.tempered b) (h.tempered c)
  have E : Function.extend Subtype.val (h.carry w par π * h.carry w par σ) 0 = _ := extend_comp (φ := par (h.pull π) * par (h.pull σ)) w'
  refine ⟨z, β, F, h.laurent ▸ l, gl_neg_one (n := m) e ▸ x, by rwa [Roots, E, h.hasLFactor_eq_of_match w'], fun s => ?_, ?_⟩
  · obtain ⟨_, b⟩ := (B.tempered _).1 (h.tempered b)
    obtain ⟨_, c⟩ := (B.tempered _).1 (h.tempered c)
    rw [y, E, h.factor hε ha ha' w ⟨_, b.mul c⟩]
  · exact (Units.ext (e.apply_symm_apply _) : unit e (unit e.symm ϖ) = ϖ) ▸ h.factors P _ i le π σ f
theorem rank_one (C : IsCorrespondence a ε par) (π : Irr v 1) (g) : π.ρ (blockScalarDiagonal 1 (a (toWeil g))) = par π g • 1 := by
  obtain ⟨r, -, k⟩ := C.parameter π
  rw [C.determinants 1 π r k, ← k, det_fin_one, trace_fin_one]
end CorrespondenceTransport
open CorrespondenceTransport

theorem s_correspondence [Footing] : St_correspondence := fun K _ _ p t v a ε good ha hε => by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨L, hL⟩ := Pairs.exists_standard' K
  obtain ⟨R, A, -, h⟩ := Footing.fields.2
  have P := (h K good).1.parameters
  have H : Setting t (L v) R := ⟨ha.1, good, P.1, hL v⟩
  obtain ⟨par, B⟩ := s_bijection H
  have C : IsCorrespondence a ε par := ⟨B.bijection, (s_twists H B ha).1, (s_twists H B ha).2, s_duals H B, s_epsilon H B hε⟩
  refine ⟨par, C, fun R' r => ⟨fun π γ g => (B.global.compatible π γ g).trans (funext fun x => (P.2.1 R R' P.1 r p t γ ?_ x x.2).symm), B.global.discrete, B.global.dense⟩,
    fun K' _ _ t' v' a' par' e ha' s C' => ?_⟩
  · obtain ⟨_, _, _, c, rfl⟩ := g
    exact CuspWhittakerModels.wa H (CuspWhittakerModels.eigen c)
  obtain ⟨w, q, k⟩ := s_additive v t K' t' v' e s
  have M := Match.symm ⟨q, fun x => (k x).1, fun x => (k x).2⟩
  refine ⟨congrArg (Subgroup.comap _) w, fun n π π' g g' b c => ?_⟩
  beta_reduce
  rw [← LocalBijectionUniqueness.unique H B.bijection (M.weak w C'.toIsBijection) (fun σ => funext fun x => ?_) (fun n => ⟨C.factors _ _, M.keeps hε ha' ha w C'.toIsBijection (C'.factors _ _)⟩) n π,
    ← (C'.injective ..).2 (M.iso b)]
  · exact congrArg _ (Subtype.ext c.symm)
  refine smul_left_injective ℂ one_ne_zero ((rank_one C' (M.pull σ) _).symm.trans ((congrArg σ.ρ ((gl_dia_eq_dia_unit ..).trans (congrArg _ (Units.ext ?_)))).trans (rank_one C σ x)))
  exact e.symm_apply_eq.2 (s_artin ha K' t' v' a' e _ _ s ha' rfl)

end GeneralLinearForms.LocalBijection
