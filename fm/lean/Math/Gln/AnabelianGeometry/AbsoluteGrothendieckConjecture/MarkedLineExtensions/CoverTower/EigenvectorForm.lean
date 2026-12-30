import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Assembly.FormNaturality

namespace AbsoluteGrothendieck.LocalLinesDensityOne.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem form_eigenvector_of_eigenvector (hOm : DifferentialOfCharacter p) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] (hD : T.D = ⊤)
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A ⊤) {g : T.KK} (hg : T.IsFormOfHomomorphism ⊤ w g) (κ : X.F ≃* X.F) (hκ : Continuous κ)
    (ψ : T.KK ≃+* T.KK) (hc : ∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s)
    (hx : ψ T.x = T.x) (ha : ∀ (d : X.F) (z : T.KK), ψ (T.a d z) = T.a (κ d) (ψ z)) (c : Qb p)
    (hwc : ∀ v, w (κ v) = algebraMap (Qb p) ℂ_[p] c * w v) : algebraMap (Qb p) T.KK c * ψ g = g := by
  have hc' : ∀ s : Qb p, ψ.symm (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := fun s => by
    rw [ψ.symm_apply_eq, hc]
  have h1 := MarkedLineAssembly.as_nat T.toPre0 κ.symm (by simpa using hκ) ψ.symm.toRingHom hc'
    (by show ψ.symm T.x = T.x; rw [ψ.symm_apply_eq, hx]) hD (fun d z => by
      show ψ.symm _ = _
      rw [ψ.symm_apply_eq, ha, MulEquiv.apply_symm_apply]
      exact congrArg (T.a d) (ψ.apply_symm_apply z).symm) hg
  have H := (hOm X A T ⊤ isOpen_univ).1
  obtain ⟨l1, l2⟩ := ((H w hw).2 g hg).2.2.2.1 w hw g hg (-1)
  have e1 : (fun v => w v + algebraMap (Qb p) ℂ_[p] (-1) * w v) = fun _ => 0 := funext fun v => by simp
  have e2 : g + algebraMap (Qb p) T.KK (-1) * g = 0 := by simp
  rw [e1, e2] at l2
  rw [e1] at l1
  obtain ⟨l3, l4⟩ := ((H _ l1).2 0 l2).2.2.2.1 w hw g hg c
  have e3 : (fun v => (fun _ => (0 : ℂ_[p])) v + algebraMap (Qb p) ℂ_[p] c * w v) = fun v => w (κ.symm.symm v) :=
    funext fun v => by simp [hwc]
  rw [e3] at l3 l4
  have e4 := (H _ l3).1.unique h1 l4
  rw [zero_add] at e4
  have e5 := congrArg ψ e4
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, map_mul, hc] at e5
  exact e5.symm

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
