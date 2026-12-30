import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Mochizuki
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Weil
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.LocalCurve
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Models
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Schemes

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter AnabelianReciprocityLaw

variable [Forms.Rigidity.RiemannExistence]

theorem isCurve_of_agree {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K} (hg : 2 ≤ g)
    (hΔ : IsProSurfaceGroup p g X.Δ) {ι : AlgebraicClosure K →+* PadicAlgCl p} (Y : Curve p (PadicAlgCl p) X.Δ) {Ψ}
    (hΨ : (Marking.id X).Induces ι (globalGalois _) Ψ)
    (h : ∀ᶠ V : OpenNormalSubgroup X.Δ in atBot, AgreeGenerically p V.toSubgroup (globalGalois _) Y.aut Ψ) : IsCurve p X := by
  have := Forms.Rigidity.MochizukiProPIsomorphism.nonempty_openNormalSubgroup X.Δ
  refine (curveAlongIffModel p K K X _).2 (modelOfRealization p K X hΔ.1 (weilDescent p g K X ι Y hg hΔ fun σ e he => ?_).some)
  have cont := continuous_conjNormal e
  obtain ⟨ε, hε⟩ := genericMochizuki p g X.Δ (Y.twist σ _ cont) Y hg hΔ <|
    ((frequently_atBot.2 hΔ.exists_characteristic_le).and_eventually h).mono fun V ⟨hV, h⟩ =>
      ((((h.comp (tendsto_globalGalois_conj σ)).conj cont (hV _ cont)).trans
        ((hΨ.conj he).agreeGenerically hΨ V.isOpen)).trans h.symm).mono localGalois_le_globalGalois
  exact ⟨(Y.twistEquiv σ _ cont).trans ε.toRingEquiv, by simp, fun γ y => (congrArg ε (Y.twistEquiv_smul ..)).trans (hε ..)⟩

theorem isCurve_of_isGeometric {p g : ℕ} [Fact p.Prime] (agree : MembersAgree p) {K : Type} [Field K] [NumberField K]
    {X : Extension K} (hg : 2 ≤ g) (hΔ : IsProSurfaceGroup p g X.Δ) (h : IsGeometric p X) : IsCurve p X := by
  obtain ⟨ι⟩ : Nonempty (AlgebraicClosure K →+* PadicAlgCl p) :=
    let _ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := PadicAlgCl p)).toAlgebra
    ⟨(IsAlgClosed.lift (R := K)).toRingHom⟩
  obtain ⟨Y, hY⟩ := localCurveExists p g K X ι hΔ h
  obtain ⟨Ψ, hΨ⟩ := hΔ.exists_induces ι
  exact isCurve_of_agree hg hΔ Y hΨ (agree g K X ι Y Ψ hg hΔ h hY hΨ)

theorem proPLaw_of (agree : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → MembersAgree p) : ProPLaw :=
  fun p _ _ _ _ _ hp odd => have := Fact.mk hp; isCurve_of_isGeometric (agree p odd)

end MainClauses.AnabelianReciprocity.ProP.Descent
