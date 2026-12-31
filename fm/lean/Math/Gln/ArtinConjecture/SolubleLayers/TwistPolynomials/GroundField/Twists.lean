import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Representations
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Congruences
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.TwistPolynomials.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Ramification
namespace ArtinSoluble.G.Base
open R Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {v : Place p} {χ χ' : C.UnitValuedFunctions} {b : Bool} {S S' : Set (Place p)}

theorem sys_K (e b h) : C.I.sys e b D.K h = C.X.sys e b := by rw [Measures.sys, C.I.Θ_K, C.I.H_K]; rfl

theorem kuriharaRichHypotheses_of_isPoint {f} (h : C.IsPoint D.K b S χ f) (n : C.Nondeg D.K χ) (e) : (C.X.sys e b).KuriharaRichHypotheses S f.toRingHom :=
  sys_K (C := C) e b _ ▸ Calc.kuriharaRichHypotheses_of_reached h .K n e

theorem isDeep_of_ram (h : C.IsTwist D.K χ) (hp : v ∉ pPlaces p) (r : ¬ C.Unr D.K χ v) : v.IsDeep D.K := (h.deep hp).resolve_left r

theorem red_point {f f'} (h : C.IsPoint D.K false S χ f) (h' : C.IsPoint D.K false S' χ' f') (k : S ⊆ S')
    (e : ∀ g, C.red (χ' g) = C.red (χ g)) :
    C.red.comp f'.toRingHom = (C.red.comp f.toRingHom).comp (System.lower D.K.toSubgroup C.X.Λ k).toRingHom := by
  obtain ⟨R₁, s₁, m₁⟩ := h.small
  obtain ⟨R₂, s₂, m₂⟩ := h'.small
  obtain ⟨R, s, l₁, l₂⟩ := C.directed s₁ s₂
  have := C.cnl s
  have := System.zpFinite h'.level
  let I := RingHom.ker (C.red.comp R.val.toRingHom)
  have : I.IsPrime := RingHom.ker_isPrime _
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have iff : ∀ x y : R, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ C.red x = C.red y := fun x y =>
    Ideal.Quotient.eq.trans (RingHom.sub_mem_ker_iff _)
  have := ringHom_ext' (p := p) (IsLocalRing.maximalIdeal (R ⧸ I)) (F := (Ideal.Quotient.mk I).comp (f'.codRestrict R fun x => l₂ (m₂ x)).toRingHom)
    (F' := (Ideal.Quotient.mk I).comp ((f.codRestrict R fun x => l₁ (m₁ x)).comp (System.lower D.K.toSubgroup C.X.Λ k)).toRingHom)
    (map_nonunit (Ideal.Quotient.mk I) _ (Char.p_nonunit s)) (fun g => map_nonunit (Ideal.Quotient.mk I) _ (Char.of_sub_one s _ g))
    (by simp) fun g => (iff _ _).mpr (by
      obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
      change C.red (f' _) = C.red (f (System.lower _ _ k _))
      rw [← cl_coe, System.lower_of, h.eq g g.2, h'.eq g g.2]; exact e g)
  exact RingHom.ext fun x => (iff _ _).mp (RingHom.congr_fun this x)

end ArtinSoluble.G.Base
