import Gln.AnabelianGeometry.CoveringTowers.Exact.Forms.Statement
import Gln.AnabelianGeometry.CoveringTowers.Exact.Forms.Weights
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Asymmetric
import Gln.AnabelianGeometry.CoveringTowers.Forms.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Tower.Forms

section

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime] {ι : PadicAlgCl p ≃+* ℂ}
  {ρ : FullRepresentation p g (galoisGroup K)} {T : FormTower ι ρ} {Φ Φ' : GaloisAction K p g}

theorem isAsymmetric_limit_iff (h : Φ.IsLimit T) : Φ.IsAsymmetric ρ ↔ T.IsAsymmetric :=
  ((Nonempty.some h).toLevel 1).isAsymmetric_iff le_rfl

theorem isNormalised_of_isAsymmetric (normalisation : NormalisationTheorem) (I : Inputs ρ) (hg : 3 ≤ g)
    (hT : T.IsAsymmetric) : T.IsNormalised := by
  obtain ⟨Φ, c, hΦ, -⟩ := exists_limit T
  choose V hV hm ht using fun k => (T.produces k).1
  refine fun k => matches_congr (hm k) (normalisation p g _ ρ T.chain V hg I.prime
    (exists_not_isOfFinOrder_multiplier I.reciprocity I.cyclotomic) T.liesOver hT
    (fun k => ⟨hV k, ?_, ht k⟩) (fun k N _ hN => congrFun ?_) k)
  · exact hasNonzeroWeights_of_isWeilFamily ι.toRingHom (hV k)
      (I.isWeilFamily (I.standing hΦ c k) (T.isEigenform k) (hV k) (hm k))
  · have hN' := (T.chain.down k).isOpenIn_comap hN
    exact (hm _ _ hN').eq I.reciprocity
      (((T.isExtendedBy k N hN).and ((hm k N hN).comap (T.chain.down k))).mono
        fun _ _ _ h => h.1.trans h.2)
      (continuous_of_character ((hV _).character _ hN'))
      ((continuous_of_character ((hV k).character N hN)).comp (T.chain.down k).hom.continuous)

theorem isomorphic_of_isQuotient {Y : AnabelianReciprocityLaw.Extension K} (hY : Y.HasType g 0) (h : Φ.IsQuotient Y)
    (h' : Φ'.IsQuotient Y) : Φ.Isomorphic Φ' := by
  have key {Ψ : GaloisAction K p g} {f : Y.E →ₜ* Ψ.group} (hf : Function.Surjective f)
      (hπ : ∀ y, Ψ.proj (f y) = Y.proj y) : f.toMonoidHom.ker = Layers.proPResidual p Y.Δ :=
    (Layers.ker_le_proPResidual hY f hf hπ).antisymm <| (Layers.proPResidual_le_ker_iff f).2 fun x hx =>
      tendsto_subtype_rng.1 (IsProP.tendsto_pow (p := p) (⟨f x, (hπ x).trans hx⟩ : Ψ.kernel))
  obtain ⟨f, hf, hπ⟩ := h
  obtain ⟨f', hf', hπ'⟩ := h'
  have hker := (key hf' hπ').trans (key hf hπ).symm
  have hu := Profinite.descend_apply f' hf' f hker.le
  exact ⟨⟨Profinite.descend f' hf' f hker.le, hf.forall.2 fun y => ⟨_, hu y⟩,
    hf'.forall.2 fun y => by rw [hu, hπ, hπ']⟩,
    (injective_iff_map_eq_one _).2 <| hf'.forall.2 fun y hy => hker.ge ((hu y).symm.trans hy)⟩

end

variable (normalisation : NormalisationTheorem) (metabelian : MetabelianTheorem)
  (lifting : LiftingTheorem) (h4 : IntegralRep.Main) (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties)
  (tate : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], SatisfiesTate p (galoisGroup K))
include normalisation metabelian lifting h4 h14 tate

theorem exactMatchingTheorem_of : ExactMatchingTheorem := by
  intro K _ _ p g _ ι ρ T hg hp hρ hT
  have h := isNormalised_of_isAsymmetric normalisation
    (inputs metabelian lifting h4 h14 tate (by omega) hp hρ) hg hT
  exact ⟨h, fun Φ c => ⟨fun k => matches_congr (h k) (agree_cone c k), fun _ _ => exists_eq_comap c⟩⟩

theorem exactTowerTheorem_of : ExactTowerTheorem := by
  intro K _ _ p g _ ι ρ hg hp hρ
  have h {T : FormTower ι ρ} := isNormalised_of_isAsymmetric (T := T) normalisation
    (inputs metabelian lifting h4 h14 tate (by omega) hp hρ) hg
  obtain ⟨hlimit, himage, hiso⟩ := towerTheorem_of metabelian lifting h4 h14 tate K p g ι ρ (by omega) hp hρ
  refine ⟨fun T => ⟨(hlimit T).imp fun _ h => h.nonempty, fun _ => isAsymmetric_limit_iff⟩, fun Φ => ?_,
    fun T T' Φ Φ' hT hT' => hiso T T' Φ Φ' (h hT) (h hT')⟩
  rw [← himage]
  exact ⟨fun ⟨T, hT, hl⟩ => ⟨(isAsymmetric_limit_iff hl).2 hT, T, h hT, hl⟩,
    fun ⟨hΦ, T, _, hl⟩ => ⟨T, (isAsymmetric_limit_iff hl).1 hΦ, hl⟩⟩

theorem exactCurveTheorem_of (law : AnabelianReciprocityLaw.ReciprocityLaw) : ExactCurveTheorem := by
  intro K _ _ p g _ ι ρ Y Φ hg hp hρ hY hc hq hΦ ha
  obtain ⟨T, hT, ⟨c⟩⟩ := (curveTheorem_of metabelian lifting h4 h14 tate law K p g Y (by omega) hp hY hc).2
    Φ ι ρ hq hρ hΦ
  refine ⟨T, ⟨c⟩, fun T' Φ' hq' ⟨c'⟩ => ?_⟩
  obtain ⟨f, -⟩ := isomorphic_of_isQuotient hY hq' hq
  have hT' : T'.IsNormalised := isNormalised_of_isAsymmetric normalisation
    (inputs metabelian lifting h4 h14 tate (by omega) hp hρ) hg
    ((((c'.toLevel 1).comp f).isAsymmetric_iff le_rfl).1 ha)
  exact (isomorphic_iff hT hT' c c').2 (isomorphic_of_isQuotient hY hq hq')

end MainClauses.AnabelianReciprocity.Tower.Exact
