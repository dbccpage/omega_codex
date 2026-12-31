import Gln.AnabelianGeometry.TeichmullerForms.Moduli.TowerComponents

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer

theorem eventually_evaluationsSpan {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} [Rigidity.RiemannExistence]
    (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (hM : Rigidity.MochizukiProPIsomorphism p) (hK : CanonicalIsAmple p)
    (hT : TransferTheorem p) (hS : ∀ 𝒳 : GenericCurve g P, SiegelInputs p 𝒳.F)
    (h : ∀ 𝒳 : GenericCurve g P, 𝒳.HasPrymLevels p) (hB : ∀ 𝒳 : GenericCurve g P, 𝒳.HasBaseLevels p) :
    ∀ᶠ k in Filter.atTop, Rigidity.FormsAreNormed g P k ∧ Rigidity.EvaluationsSpan g P k := by
  obtain ⟨r, part, hpart⟩ := exists_description hg hP h hK
  refine (formsAreNormed hg hP h).and (hT g P _ part hg (formsAreBounded hg hP h) fun i => ?_)
  obtain ⟨𝒳, h𝒳⟩ := hpart i
  obtain ⟨T, N, hN, hU⟩ := 𝒳.exists_tower hg hP h hM (hB 𝒳)
  exact ⟨𝒳.F, _, _, T, hS 𝒳, h𝒳 T N hN hU⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli
