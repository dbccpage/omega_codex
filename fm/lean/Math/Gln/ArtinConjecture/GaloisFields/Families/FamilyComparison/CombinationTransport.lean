import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_three
open ArtinGalois.Fam ArtinGalois.Fam.F12_three

theorem eval_hom {R X T : Type} [CommRing R] [CommRing X] [CommRing T] (sx : R →+* X) (κ : X →+* T) (P : R[X])
    (x : X) : κ (P.eval₂ sx x) = P.eval₂ (κ.comp sx) (κ x) :=
  Polynomial.hom_eval₂ _ _ _ _

theorem aeval_map_eq {R R' T : Type} [CommRing R] [CommRing R'] [CommRing T] [Algebra R' T] (φ : R →+* R') (P : R[X])
    (y : T) : aeval y (P.map φ) = P.eval₂ ((algebraMap R' T).comp φ) y := by
  rw [aeval_def, eval₂_map]

theorem aeval_deriv_map_eq {R R' T : Type} [CommRing R] [CommRing R'] [CommRing T] [Algebra R' T] (φ : R →+* R')
    (P : R[X]) (y : T) : aeval y (derivative (P.map φ)) = (derivative P).eval₂ ((algebraMap R' T).comp φ) y := by
  rw [Polynomial.derivative_map, aeval_def, eval₂_map]

theorem kap_eval {R R' X T : Type} [CommRing R] [CommRing R'] [CommRing X] [CommRing T] [Algebra R' T]
    (sx : R →+* X) (κ : X →+* T) (φ : R →+* R') (h : κ.comp sx = (algebraMap R' T).comp φ) (P : R[X]) (t : X) :
    aeval (κ t) (P.map φ) = κ (P.eval₂ sx t) := by
  rw [aeval_def, eval₂_map, ← h, eval_hom]

theorem kap_eval_deriv {R R' X T : Type} [CommRing R] [CommRing R'] [CommRing X] [CommRing T] [Algebra R' T]
    (sx : R →+* X) (κ : X →+* T) (φ : R →+* R') (h : κ.comp sx = (algebraMap R' T).comp φ) (P : R[X]) (t : X) :
    aeval (κ t) (derivative (P.map φ)) = κ ((derivative P).eval₂ sx t) := by
  rw [Polynomial.derivative_map, kap_eval sx κ φ h]

theorem prod_mem {R X : Type} [CommRing R] [CommRing X] (sx : R →+* X) (t : X) (𝒬 : Finset (Ideal X))
    (m : Ideal X → R[X]) (Q : Ideal X) (hQ : Q ∈ 𝒬) (h : (m Q).eval₂ sx t ∈ Q) :
    (∏ Q ∈ 𝒬, m Q).eval₂ sx t ∈ Q := by
  rw [Polynomial.eval₂_finsetProd, ← Finset.mul_prod_erase 𝒬 _ hQ]
  exact Q.mul_mem_right _ h

theorem deriv_zero {K : Type} [Field K] (p q r : K[X]) (z : K) (hp : p.eval z = 0) (hq : q.eval z = 0) :
    (derivative (p * q * r)).eval z = 0 := by
  simp [derivative_mul, hp, hq]

theorem deriv_prod_zero {R K I : Type} [CommRing R] [Field K] (x : R →+* K) (𝒬 : Finset I)
    (m : I → R[X]) (Q0 Q1 : I) (h0 : Q0 ∈ 𝒬) (h1 : Q1 ∈ 𝒬) (hne : Q1 ≠ Q0) (z : K)
    (hz0 : (m Q0).eval₂ x z = 0) (hz1 : (m Q1).eval₂ x z = 0) :
    (derivative (∏ Q ∈ 𝒬, m Q)).eval₂ x z = 0 := by
  have h1' : Q1 ∈ 𝒬.erase Q0 := Finset.mem_erase.mpr ⟨hne, h1⟩
  rw [← Finset.mul_prod_erase 𝒬 _ h0, ← Finset.mul_prod_erase _ _ h1', ← mul_assoc, ← eval_map, ← derivative_map,
    Polynomial.map_mul, Polynomial.map_mul]
  exact deriv_zero _ _ _ z (by rw [eval_map]; exact hz0) (by rw [eval_map]; exact hz1)


theorem sum_map {B : Base} {D : Datum B} {c : Coef B} {T : Type} [CommRing T] (g : bT D c →+* T)
    (HTf : (ℕ → RamanujanSelberg.Pl D.K) → T[X]) (hH : ∀ w, (LimitHeckePolynomial₂ D c w).map g = HTf w) (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) :
    g (tB l) = (l.map fun e => (e.1 : T) * (HTf fun _ => e.2.1).coeff e.2.2).sum := by
  induction l with
  | nil => simp [tB]
  | cons e l ih =>
    have ih' : g (tB l) = _ := ih
    simp only [tB, List.map_cons, List.sum_cons, map_add, map_mul, map_intCast] at ih' ⊢
    rw [ih', ← hH, Polynomial.coeff_map]

theorem sum_transport {T T' : Type} {K : Type} [CommRing T] [CommRing T'] (g : T →+* T')
    (H1 : (ℕ → K) → T[X]) (H2 : (ℕ → K) → T'[X]) (l : List (ℤ × K × ℕ))
    (hH : ∀ e ∈ l, (H1 fun _ => e.2.1).map g = H2 fun _ => e.2.1) :
    g ((l.map fun e => (e.1 : T) * (H1 fun _ => e.2.1).coeff e.2.2).sum) =
      (l.map fun e => (e.1 : T') * (H2 fun _ => e.2.1).coeff e.2.2).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast]
    rw [ih (fun e' he' => hH e' (List.mem_cons_of_mem _ he')), ← hH e (List.mem_cons_self), Polynomial.coeff_map]

end ArtinGaloisProofs.F12_three
