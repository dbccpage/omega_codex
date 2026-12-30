import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Main
import Gln.AnabelianGeometry.CoveringTowers.Forms.Towers
import Gln.AnabelianGeometry.CoveringTowers.Forms.Unimodular.Main
import Gln.AnabelianGeometry.CoveringTowers.Forms.Weil.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms

variable (metabelian : MetabelianTheorem) (lifting : LiftingTheorem) (h4 : IntegralRep.Main)
  (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties)
  (tate : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], SatisfiesTate p (galoisGroup K))
include metabelian lifting h4 h14 tate

theorem inputs {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime]
    {ρ : FullRepresentation p g (galoisGroup K)} (hg : 2 ≤ g) (hp : 4 * g - 1 ≤ p)
    (hρ : ρ.IsCyclotomic) : Inputs ρ :=
  ⟨hg, hp, hρ, metabelian, lifting, reciprocityStep h4 h14 K p, germStep h14 K p, tate K p⟩

theorem eigenformTheorem_of : EigenformTheorem := by
  intro K _ _ p g k _ ι ρ X π hg hp hk hρ hX hπ
  have I := inputs metabelian lifting h4 h14 tate hg hp hρ
  have h : Standing ρ X := ⟨hg, hp, hk, hX⟩
  exact ⟨I.exists_lift h hπ, I.generically_cuspidal h hπ, I.cuspidal h hπ⟩

theorem automorphyTheorem_of : AutomorphyTheorem := by
  intro K _ _ p g _ ι ρ hg hp hρ
  have I := inputs metabelian lifting h4 h14 tate hg hp hρ
  refine ⟨fun X L hX => ?_, fun k X L hk hX => ?_⟩
  all_goals
    have h : Standing ρ X := ⟨hg, hp, by omega, hX⟩
    have hV := I.isIntegralFamily h L
    rw [lift_hasWeilLayers_iff h14 I.germ L]
  · exact ⟨fun ⟨π, hπ, hm⟩ => ⟨I.isUnimodular h hπ hV hm, I.isWeilFamily h hπ hV hm⟩,
      fun hL => I.exists_eigenform_one h hV hL.2 hL.1⟩
  · exact ⟨fun ⟨π, hπ, hm⟩ => I.isWeilFamily h hπ hV hm,
      fun hL => I.exists_eigenform_of_ne_one h hV hL (by omega)⟩

theorem determinationTheorem_of : DeterminationTheorem := by
  intro K _ _ p g _ ι ρ T T' hg hp hρ
  obtain ⟨s, hs, -⟩ := ((T.isEigenform 0).central rfl).1
  obtain ⟨s', hs', -⟩ := ((T'.isEigenform 0).central rfl).1
  exact ⟨exists_isomorphism_of_split T.liesOver T'.liesOver hs hs',
    (inputs metabelian lifting h4 h14 tate hg hp hρ).exists_next_isomorphism T T'⟩

theorem towerTheorem_of : TowerTheorem := by
  intro K _ _ p g _ ι ρ hg hp hρ
  have I := inputs metabelian lifting h4 h14 tate hg hp hρ
  exact ⟨exists_limit, I.exists_tower_iff (weilLayerStep h14 I.germ),
    fun _ _ _ _ hT hT' ⟨c⟩ ⟨c'⟩ => isomorphic_iff hT hT' c c'⟩

theorem curveTheorem_of (law : AnabelianReciprocityLaw.ReciprocityLaw) : CurveTheorem := by
  intro K _ _ p g _ Y hg hp hY hc
  obtain ⟨hex, h⟩ := curveStep law (reciprocityStep h4 h14 K p) hg Y hY hc
  refine ⟨hex, fun Φ ι ρ hq hρ hΦ => ?_⟩
  have I := inputs metabelian lifting h4 h14 tate hg hp hρ
  obtain ⟨C, ⟨c⟩⟩ := Φ.exists_chain
  refine (I.exists_tower_iff (weilLayerStep h14 I.germ) Φ).2 ⟨hΦ, ⟨_, c.toLevel 0,
    isUnimodular_congr (unimodularStep (I.standing hΦ c 0) ⟨_, C.down 0⟩ ?_) (agree_cone c 0)⟩, (h Φ hq).1⟩
  intro N _ hN
  have := (h Φ hq).2 ρ _ (c.toLevel 0) hρ N hN
  rwa [← agree_cone c 0 N hN] at this

end MainClauses.AnabelianReciprocity.Tower.Forms
