import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Basic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BaseChange.Measures
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.FrobeniusPolynomials
namespace ArtinSoluble.L.Rep
open ArtinSoluble.R hiding Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

theorem IsDet.trace_axis {ρ : Det D.GK (ZMod p) X.Λ} (hρ : IsDet ρ X.H) (h : HeckeLaws X) (pol : ∀ g, ρ.trace (D.cK g) = ρ.trace g⁻¹)
    (frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → ρ.poly φ = X.H w) (g) :
    Ideal.Quotient.mk X.𝔓 (ρ.trace g) = (X.V g).trace := by
  have tr : ∀ g, (X.V g).trace = X.axis₀ ((Det.of D.V₀).trace g) := fun g => by
    rw [Det.trace_of, AddMonoidHom.map_trace]; rfl
  have h0 : ∀ g, D.cyclotomicCharacterK g = 1 → (ρ.map (Ideal.Quotient.mk X.𝔓)).trace g = (X.V g).trace := by
    refine HeckeFamilyGluing.eq_of_frob D.toR ?_ (.sum _ fun k _ => (Slice.Ext.isRep_V X subset_rfl).cont k k) fun w φ k => ?_
    · rw [funext (ρ.trace_map _)]
      exact (((hρ.cont 1).map (-.id)).map (Algebra.linearMap X.Λ X.Λbar)).extend (IsCont.jacobson_le (Ideal.Quotient.mk X.𝔓))
    · rw [← Det.trace_of, Det.trace, Det.map_poly, frob w (fun a => k.notMem (.inr a)) k.good k.deep φ k.frob, h.H_axis w k.notMem φ k.frob]
      rfl
  simp only [tr] at h0 ⊢
  obtain ⟨e, he, hd⟩ := HeckeFamilyGluing.irreducibleAt_V D.toR
  obtain ⟨x, y, hxy, rfl⟩ := (HeckeFamilyGluing.cyc D.toR).split g
  have key := Rigid.formula_map (HeckeFamilyGluing.cyc D.toR) X.axis₀ h0 he hxy
  have hg : (ρ.map (Ideal.Quotient.mk X.𝔓)).gram e = X.axis₀.mapMatrix ((Det.of D.V₀).gram e) := Rigid.gram_map _ h0 he
  rw [Rigid.formula_eq _ (by simp [pol]), Rigid.formula_eq, hg, ← RingHom.map_det, map_mul, map_pow, Det.trace_map] at key
  · exact mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff _ (Nine.axis₀_injective X)).2 hd)) key
  intro g
  simp only [Det.trace_of]
  refine HeckeFamilyGluing.trace_monomial D.toR (fun j g => (D.θ₀ (D.ξ j g)).1) (fun _ _ _ => rfl) D.K_le_F rfl fun j hj => ?_
  rw [D.coe_conj_complexConjugation, D.ξ_c _ _ g.2]
  simp

end ArtinSoluble.L.Rep
