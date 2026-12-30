import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.ArtinSchreierWitt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}
variable {d d' : Ainf p} {y : TensorAinf p}

theorem kappa_spec {w : WittVectorsOfTilt p} {c : ℤ_[p]} (h : σW g w - w = algebraMap ℤ_[p] _ c) : kappa g (φW w - w) = c := ArtinSchreierWitt.spec h
theorem kap_cancel (h : d.coeff 0 ≠ 0) : kap g (d * d') (ofA d * y) = kap g d' y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, map_zero]
  | add x y a b => rw [mul_add, map_add, map_add, a, b]
  | tmul a b =>
    rw [show ofA d = 1 ⊗ₜ d from rfl, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ArtinSchreierWitt.kap_tmul, ArtinSchreierWitt.kap_tmul, map_mul ainfToWittTilt, map_mul ainfToWittTilt,
      Ring.mul_inverse_rev, mul_assoc, Ring.inverse_mul_cancel_left _ _ (ArtinSchreierWitt.isUnit_ainfToWittTilt h)]
theorem kap_frob (hd : σA g d = d) (hy : tiltEndomorphismMap (σF g) y = y) (n : ℕ) :
    kap g (WittVector.map (iterateFrobenius (Fl p) p n) d) (tiltEndomorphismMap (iterateFrobenius (Fl p) p n) y) = kap g d y := 
  ArtinSchreierWitt.transport (iterateFrobenius_inj _ p n) (fun x => (σF g).map_iterateFrobenius p x n) hd y hy
theorem kap_conj (hd : σA g d = d) (hy : tiltEndomorphismMap (σF g) y = y) (s : Γ p) : kap (s * g * s⁻¹) (σA s d) (tiltEndomorphismMap (σF s) y) = kap g d y := 
  ArtinSchreierWitt.transport (σF_injective s) (fun x => by rw [← σF_mul, ← σF_mul, inv_mul_cancel_right]) hd y hy
theorem kap_one (hg : g ∈ commutator (Γ p)) (hy : tiltEndomorphismMap (σF g) y = y) : kap g 1 y = 0 := by
  refine ArtinSchreierWitt.fixed_ind (P := fun y => kap g 1 y = 0) (fun a b hb => ?_) (fun x y a b => by rw [map_add, a, b, add_zero]) y hy
  obtain ⟨w, rfl⟩ := ArtinSchreierWitt.solve_Ainf b
  obtain ⟨c, e⟩ : ∃ c : ℤ_[p], σA g w - w = algebraMap _ _ c := fix_W _ (show φA (σA g w - w) = _ by
    rw [map_sub] at hb ⊢
    rw [show σA g (φA w) = φA (σA g w) from WittVector.ext fun _ => (σF g).map_frobenius p _] at hb
    linear_combination hb)
  have f : σA g (piA p w) = piA p w := WittVector.ext fun _ => ArtinSchreierWitt.commutator_fix_Fb hg (O.Fb_pi0_apply _)
  have z : σA g w - w = 0 := by rw [e, ← (piA p).commutes, ← e, map_sub, O.ainfProj_galois, f, sub_self]
  rw [ArtinSchreierWitt.kap_tmul, map_one, Ring.inverse_one, one_mul, map_sub ainfToWittTilt, ← ArtinSchreierWitt.φ_ainfToWittTilt, kappa_spec (c := 0), map_zero, mul_zero]
  rw [ArtinSchreierWitt.σ_ainfToWittTilt, ← map_sub, z, map_zero, map_zero]
theorem commutator_fix_ep (hg : g ∈ commutator (Γ p)) : σF g (ep p) = ep p := ArtinSchreierWitt.comm_fix hg hp.out.ne_zero untilt_epsilonRoot_pow_eq_one_and_ne_one.1
theorem xi0_associated_xi : Associated (xi0 p) (xi p) := associated_xt_xi untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2
theorem xi0_coeff_zero_ne_zero : (xi0 p).coeff 0 ≠ 0 := ((xi0_associated_xi (p := p)).map c0).ne_zero_iff.2 c0_xi_ne

end ArtinSoluble.C.Rec.Leg
