import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Circle
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
open scoped TensorProduct
namespace ArtinGalois.AinfAnnulus
noncomputable section

section Ring
variable (p : ℕ) [Fact p.Prime]

abbrev tiltOfP : Fl p := PadicHodge.pb p

def u : Ainf p := tm (tiltOfP p)

abbrev Pre : Type := MvPolynomial (Fin 2) (Ainf p)

def rel : Ideal (Pre p) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (u p ^ (p - 1))}

abbrev Q : Type := Pre p ⧸ rel p

def Y : Q p := Ideal.Quotient.mk _ (MvPolynomial.X 0)
def Z : Q p := Ideal.Quotient.mk _ (MvPolynomial.X 1)
def X : Q p := algebraMap (Ainf p) (Q p) (u p) * Y p

theorem Y_mul_Z : Y p * Z p = algebraMap (Ainf p) (Q p) (u p ^ (p - 1)) := by
  rw [Y, Z, ← map_mul, ← sub_eq_zero, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

end Ring

section Action
variable (p : ℕ) [Fact p.Prime]

instance annulus_polynomial_algebra : Algebra (Polynomial ℤ_[p]) (Q p) := (Polynomial.aeval (R := ℤ_[p]) (X p)).toRingHom.toAlgebra

theorem algebraMap_annulus_eq_aeval (r : Polynomial ℤ_[p]) :
    algebraMap (Polynomial ℤ_[p]) (Q p) r = Polynomial.aeval (R := ℤ_[p]) (X p) r := rfl

theorem algebraMap_annulus_X : algebraMap (Polynomial ℤ_[p]) (Q p) Polynomial.X = X p := by
  simp [algebraMap_annulus_eq_aeval]

abbrev N : Type := Q p ⧸ LinearMap.range (Algebra.linearMap (Polynomial ℤ_[p]) (Q p))

theorem kum_dvd_one_apply (g : Γ p) : PadicHodge.kummerCocycle₃ g ∣ 1 :=
  (PadicHodge.fl1.dvd _ _).2 (by simp [PadicHodge.nF, (PadicHodge.fl1.kum g).2])

def ratio (g : Γ p) : (Fl p)ˣ := (isUnit_of_dvd_one (kum_dvd_one_apply p g)).unit

theorem good (g : Γ p) : σF g (tiltOfP p) = tiltOfP p * (ratio p g : Fl p) := by
  rw [ratio, IsUnit.unit_spec, (PadicHodge.fl1.kum g).1, mul_comm]

def actPre (g : Γ p) : Pre p →+* Pre p :=
  MvPolynomial.eval₂Hom ((algebraMap (Ainf p) (Pre p)).comp (σA g).toRingHom)
    ![MvPolynomial.C (tm (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) * MvPolynomial.X 0,
      MvPolynomial.C (tm (ratio p g : Fl p) ^ p) * MvPolynomial.X 1]

theorem tm_inv_mul_tm (v : (Fl p)ˣ) : tm ((v⁻¹ : (Fl p)ˣ) : Fl p) * tm (v : Fl p) = 1 := by
  rw [← map_mul]; simp

theorem σA_u (g : Γ p) : σA g (u p) = u p * tm (ratio p g : Fl p) := by
  change WittVector.map (σF g) (WittVector.teichmuller p (tiltOfP p)) = _
  rw [WittVector.map_teichmuller, good, map_mul]; rfl

theorem actPre_X_zero (g : Γ p) : actPre p g (MvPolynomial.X 0) =
    MvPolynomial.C (tm (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) * MvPolynomial.X 0 := by
  simp [actPre]

theorem actPre_X1 (g : Γ p) : actPre p g (MvPolynomial.X 1) =
    MvPolynomial.C (tm (ratio p g : Fl p) ^ p) * MvPolynomial.X 1 := by
  simp [actPre]

theorem actPre_C (g : Γ p) (a : Ainf p) : actPre p g (MvPolynomial.C a) = MvPolynomial.C (σA g a) := by
  simp [actPre, MvPolynomial.algebraMap_eq]

theorem rel_le (g : Γ p) : rel p ≤ (rel p).comap (actPre p g) := by
  rw [rel, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have key : actPre p g (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (u p ^ (p - 1))) =
      MvPolynomial.C (tm (ratio p g : Fl p) ^ (p - 1)) *
        (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (u p ^ (p - 1))) := by
    rw [map_sub, map_mul, actPre_X_zero, actPre_X1, actPre_C, map_pow (σA g), σA_u p g]
    have hw : MvPolynomial.C (σ := Fin 2) (tm (((ratio p g)⁻¹ : (Fl p)ˣ) : Fl p)) *
        MvPolynomial.C (tm (ratio p g : Fl p)) = 1 := by
      rw [← map_mul, tm_inv_mul_tm, map_one]
    have e1 : tm (ratio p g : Fl p) ^ p = tm (ratio p g : Fl p) ^ (p - 1) * tm (ratio p g : Fl p) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    rw [e1, mul_pow]
    simp only [map_mul, map_pow]
    linear_combination (MvPolynomial.C (σ := Fin 2) (tm (ratio p g : Fl p)) ^ (p - 1) * MvPolynomial.X 0 *
      MvPolynomial.X 1) * hw
  rw [key]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

def annulusGaloisAction (g : Γ p) : Q p →+* Q p := Ideal.quotientMap (rel p) (actPre p g) (rel_le p g)

theorem annulusGaloisAction_mk (g : Γ p) (x : Pre p) :
    annulusGaloisAction p g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (actPre p g x) := by
  rw [annulusGaloisAction, Ideal.quotientMap_mk]

theorem annulusGaloisAction_algebraMap (g : Γ p) (a : ℤ_[p]) : annulusGaloisAction p g (algebraMap ℤ_[p] (Q p) a) = algebraMap ℤ_[p] (Q p) a := by
  rw [← Ideal.Quotient.mk_algebraMap, annulusGaloisAction_mk, MvPolynomial.algebraMap_apply, actPre_C, AlgHom.commutes]

theorem annulusGaloisAction_X (g : Γ p) : annulusGaloisAction p g (X p) = X p := by
  rw [X, Y, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, ← map_mul, annulusGaloisAction_mk, map_mul,
    actPre_C, actPre_X_zero, σA_u p g, ← mul_assoc, ← map_mul, mul_assoc, mul_comm (tm _) (tm _), tm_inv_mul_tm, mul_one]

def annulusActionPadicInt (g : Γ p) : Q p →ₐ[ℤ_[p]] Q p := { annulusGaloisAction p g with commutes' := annulusGaloisAction_algebraMap p g }

def annulusActionPolynomial (g : Γ p) : Q p →ₐ[Polynomial ℤ_[p]] Q p :=
  { annulusGaloisAction p g with
    commutes' := fun r => by
      change annulusActionPadicInt p g (Polynomial.aeval (X p) r) = Polynomial.aeval (X p) r
      rw [← Polynomial.aeval_algHom_apply, show annulusActionPadicInt p g (X p) = X p from annulusGaloisAction_X p g] }

def annulusCokernelAction (g : Γ p) : N p →ₗ[Polynomial ℤ_[p]] N p :=
  Submodule.mapQ _ _ (annulusActionPolynomial p g).toLinearMap (by
    rintro _ ⟨r, rfl⟩
    exact ⟨r, by simp⟩)

def thetaTr {S : Type} [CommRing S] (x : S) (g : Γ p) (c : ℕ) : S := (1 + x) ^ (ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c

def theta {S : Type} [CommRing S] (x : S) (g : Γ p) : AdicCompletion (Ideal.span {x}) S :=
  open Classical in
  if h : AdicCompletion.IsAdicCauchy (Ideal.span {x}) S (thetaTr p x g) then
    AdicCompletion.mk _ S ⟨thetaTr p x g, h⟩ else 1
end Action


end
end ArtinGalois.AinfAnnulus
