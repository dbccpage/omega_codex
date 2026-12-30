import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedLineAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_nat {X : Ctx p} {A : Arith X} (T : Pre0 A) (κ : X.F ≃* X.F) (hκ : Continuous κ.symm)
    (ψ : T.KK →+* T.KK) (hc : ∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s)
    (hx : ψ T.x = T.x) (hD : T.D = ⊤) (ha : ∀ (d : X.F) (z : T.KK), ψ (T.a d z) = T.a (κ d) (ψ z))
    {w : X.F → ℂ_[p]} {g : T.KK} (h : T.IsFormOfHomomorphism ⊤ w g) : T.IsFormOfHomomorphism ⊤ (fun v : X.F => w (κ.symm v)) (ψ g) := by
  obtain ⟨r, c, P, h1, h2, h3⟩ := h
  refine ⟨r, c, fun v => P (κ.symm v), fun i => ⟨?_, fun u _ v _ => ?_⟩, fun v _ => h2 _ trivial, ?_⟩
  · exact (h1 i).1.comp hκ.continuousOn fun _ _ => trivial
  · have := (h1 i).2 (κ.symm u) trivial (κ.symm v) trivial
    simpa only [map_mul] using this
  · intro n G io q L x0 F hL D i1 i2 i3 i4 i5
    have e : (io.comp ψ) T.x = io T.x := by rw [RingHom.comp_apply, hx]
    obtain ⟨S, s1, s2⟩ := i5
    have := h3 n G (io.comp ψ) (fun σ => κ.symm (q σ)) L x0 F hL D
      (fun s => by rw [RingHom.comp_apply, hc, i1]) (by rw [e]; exact i2) (by rw [e]; exact i3) i4
      ⟨S, s1, fun σ hσ => ⟨by rw [hD]; exact ⟨trivial, trivial⟩, fun z => by
        rw [RingHom.comp_apply, RingHom.comp_apply, ha, κ.apply_symm_apply]; exact (s2 σ hσ).2 (ψ z)⟩⟩
    refine ⟨this.1, fun k => ?_⟩
    have h4 := this.2 k
    rw [e] at h4
    simpa using h4

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedLineAssembly
