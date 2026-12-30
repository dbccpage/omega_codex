import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def kw (w : X.F → ℂ_[p]) (ha : ∀ v v', w (v * v') = w v + w v') : Subgroup X.F where
  carrier := {d | w d = 0}
  one_mem' := by
    have h := ha 1 1
    rw [one_mul] at h
    exact (left_eq_add.1 h)
  mul_mem' := fun {a b} h1 h2 => by
    show w (a * b) = 0
    rw [ha, h1, h2, add_zero]
  inv_mem' := fun {a} h1 => by
    have h := ha a a⁻¹
    have h0 : w 1 = 0 := by
      have h3 := ha 1 1
      rw [one_mul] at h3
      exact left_eq_add.1 h3
    rw [mul_inv_cancel, h0, h1, zero_add] at h
    exact h.symm

theorem additive_eq_zero_on_cyc_conj {w : X.F → ℂ_[p]} (hc : Continuous w) (ha : ∀ v v', w (v * v') = w v + w v') {y : X.F}
    (hy : w y = 0) (t : X.F) : ∀ d ∈ Cyc (t * y * t⁻¹), w d = 0 := by
  have hK : IsClosed (kw w ha : Set X.F) := isClosed_singleton.preimage hc
  have hm : t * y * t⁻¹ ∈ kw w ha := by
    show w _ = 0
    rw [ha, ha, hy, add_zero, ← ha, mul_inv_cancel]
    exact (kw w ha).one_mem
  exact fun d hd => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hm) hK hd

theorem exists_weightOne_form_regular (hOm : DifferentialOfCharacter p) (hGal : GaloisTheoryStatement p) (hInj : AbsoluteGrothendieck.LocalLinesDensityOne.Inj_Cut p) (T : Pre A)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] (hF : T.Full) (c0 : Fin X.n)
    (hAt : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)) (hn : 2 ≤ X.n) (hN : NoStableNoncuspidalClass p X.ρ X.x) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHomomorphisms A ⊤) (hw0 : w ≠ 0) (hc : Continuous w) (ha : ∀ v v', w (v * v') = w v + w v')
    (hcus : ∀ c, w (X.x c) = 0)
    (hex : ∀ b : Place (Qb p) (T.M ⊤), ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M ⊤) T.KK) = b.1) :
    ∃ g1 : T.M ⊤, T.IsFormOfHomomorphism ⊤ w g1 ∧ g1 ≠ 0 ∧ ∀ b : Place (Qb p) (T.M ⊤), 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g1 := by
  obtain ⟨⟨g, hg, -⟩, h2⟩ := (hOm X A T ⊤ isOpen_univ).1 w hw
  obtain ⟨-, ⟨g1, rfl, h3⟩, -⟩ := h2 g hg
  have hne : g1 ≠ 0 := fun e => hw0 (funext fun v => by
    rw [e] at hg
    exact hInj X A c0 T hAt hn hN hF w hw hg v)
  refine ⟨g1, hg, hne, fun b => ?_⟩
  obtain ⟨O, hO⟩ := hex b
  obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 ⊤ isOpen_univ).2.2.2.2.2.1 O).2
  have hmv : T.MapsPlaceTo₃ ν O O := ((hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).2
  have hwν : w ν = 0 := by
    rcases hF.2.2.2 O with h | ⟨c, t, h⟩
    · rw [h ν hmv]
      exact (kw w ha).one_mem
    · exact additive_eq_zero_on_cyc_conj hc ha (hcus c) t ν ((h ν).1 hmv)
  rcases (h3 b O ν hO hν).1 with e | ⟨-, e⟩
  · exact absurd e hne
  · exact e hwν

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
