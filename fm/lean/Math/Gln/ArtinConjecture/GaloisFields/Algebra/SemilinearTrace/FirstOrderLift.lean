import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.FreenessStatements
import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.GeometricPoints

set_option autoImplicit false
set_option linter.style.haveILetI false

open scoped BigOperators

noncomputable section

namespace ArtinGaloisProofs.SemilinearTraceFreeCase

open Matrix

def firstOrderLift {A R : Type} [CommRing A] [CommRing R] {j : ℕ} (y : A →+* R) (e : Fin j → A →+ R)
    (he : ∀ l, ArtinGalois.FA.IsDer y (e l)) : A →+* TrivSqZeroExt R (Fin j → R) where
  toFun x := TrivSqZeroExt.inl (y x) + TrivSqZeroExt.inr (fun l => e l x)
  map_one' := by
    ext
    · simp
    · rename_i l
      have h := he l 1 1
      simp only [mul_one, map_one, one_mul] at h
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_one, Pi.zero_apply]
      linear_combination -h
  map_mul' x x' := by
    ext
    · simp
    · rename_i l
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Pi.zero_apply]
      rw [he l x x']
      ring
  map_zero' := by ext <;> simp
  map_add' x x' := by
    ext
    · simp
    · rename_i l; simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        Pi.add_apply, map_add, Pi.zero_apply]

@[simp] theorem firstOrderLift_fst {A R : Type} [CommRing A] [CommRing R] {j : ℕ} (y : A →+* R) (e : Fin j → A →+ R)
    (he : ∀ l, ArtinGalois.FA.IsDer y (e l)) (x : A) : (firstOrderLift y e he x).fst = y x := by
  simp [firstOrderLift]

@[simp] theorem firstOrderLift_snd {A R : Type} [CommRing A] [CommRing R] {j : ℕ} (y : A →+* R) (e : Fin j → A →+ R)
    (he : ∀ l, ArtinGalois.FA.IsDer y (e l)) (x : A) (l : Fin j) : (firstOrderLift y e he x).snd l = e l x := by
  simp [firstOrderLift]

def dE {R : Type} [CommRing R] {j : ℕ} (l : Fin j) : TrivSqZeroExt R (Fin j → R) →+ R :=
  AddMonoidHom.mk' (fun x => x.snd l) (fun _ _ => rfl)

def fE {R : Type} [CommRing R] {j : ℕ} : TrivSqZeroExt R (Fin j → R) →+* R :=
  (TrivSqZeroExt.fstHom R R (Fin j → R)).toRingHom

theorem isDer_fE_dE {R : Type} [CommRing R] {j : ℕ} (l : Fin j) : ArtinGalois.FA.IsDer (fE (R := R) (j := j)) (dE l) := by
  intro x x'
  show (x * x').snd l = x.fst * x'.snd l + x'.fst * x.snd l
  simp only [TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

theorem Ttr_eq_Ttr_map {B E R : Type} [CommRing B] [CommRing E] [CommRing R] {j n : ℕ} (d : Fin j → B →+ R)
    (d' : Fin j → E →+ R) (φ : B →+* E) (h : ∀ l b, d' l (φ b) = d l b) (u : Matrix (Fin n) (Fin n) R)
    (A : Fin j → Matrix (Fin n) (Fin n) B) :
    ArtinGalois.FA.Ttr d u A = ArtinGalois.FA.Ttr d' u (fun k => (A k).map φ) := by
  have : ∀ k l, ((A k).map φ).map (d' l) = (A k).map (d l) := fun k l => by ext; simp [h]
  simp only [ArtinGalois.FA.Ttr, this]

theorem list_prod_diag {R : Type} [CommRing R] {n : ℕ} : ∀ {m : ℕ} (D : Fin m → Fin n → R),
    (List.ofFn fun l => Matrix.diagonal (D l)).prod = Matrix.diagonal (fun r => ∏ l, D l r)
  | 0, D => by simp
  | m + 1, D => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_diag (fun l => D l.succ), Matrix.diagonal_mul_diagonal]
    congr 1; ext r; rw [Fin.prod_univ_succ]

theorem Ttr_diagonal_eq_sum_mul_det {E R : Type} [CommRing E] [CommRing R] {j n : ℕ} (d' : Fin j → E →+ R)
    (U : Matrix (Fin n) (Fin n) R) (v : Fin j → Fin n → E) :
    ArtinGalois.FA.Ttr d' U (fun k => Matrix.diagonal (v k)) =
      ∑ r, U r r * Matrix.det (Matrix.of fun k l => d' l (v k r)) := by
  unfold ArtinGalois.FA.Ttr
  have h1 : ∀ s : Equiv.Perm (Fin j), (List.ofFn fun l => (Matrix.diagonal (v (s l))).map (d' l)).prod
      = Matrix.diagonal (fun r => ∏ l, d' l (v (s l) r)) := by
    intro s
    rw [← list_prod_diag]
    congr 1; congr 1; funext l
    rw [Matrix.diagonal_map (map_zero _)]
  simp only [h1, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.det_apply', Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by ring))

theorem expand {B' 𝒜 E : Type} [CommRing B'] [CommRing 𝒜] [Algebra B' 𝒜] [CommRing E] {n : ℕ}
    (β : Module.Basis (Fin n) B' 𝒜) (ψ : B' →+* E) (Z : 𝒜 →+* E) (hZ : ∀ b, Z (algebraMap B' 𝒜 b) = ψ b) (z : 𝒜) :
    Z z = ∑ i, ψ (β.repr z i) * Z (β i) := by
  conv_lhs => rw [← β.sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Algebra.smul_def, map_mul, hZ]

theorem conj {B' 𝒜 E : Type} [CommRing B'] [CommRing 𝒜] [Algebra B' 𝒜] [CommRing E] {n : ℕ}
    (β : Module.Basis (Fin n) B' 𝒜) (ψ : B' →+* E) (Z : Fin n → 𝒜 →+* E)
    (hZ : ∀ r b, Z r (algebraMap B' 𝒜 b) = ψ b) (x : 𝒜) :
    (Matrix.of fun r i => Z r (β i)) * (LinearMap.toMatrix β β (LinearMap.mulLeft B' x)).map ψ =
      Matrix.diagonal (fun r => Z r x) * Matrix.of fun r i => Z r (β i) := by
  ext r i'
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
    LinearMap.mulLeft_apply, Matrix.diagonal_mul]
  rw [← map_mul, expand β ψ (Z r) (hZ r)]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end ArtinGaloisProofs.SemilinearTraceFreeCase
