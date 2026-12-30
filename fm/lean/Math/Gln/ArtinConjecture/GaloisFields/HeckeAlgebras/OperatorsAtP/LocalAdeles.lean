import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.ShiftedOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugateDecomposition
open ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation
open NumberField IsDedekindDomain
section loc
variable {B : Base} {D : Datum B}

def aS (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : FiniteAdeleRing (𝓞 D.K) D.K :=
  RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl D.K => v.adicCompletionIntegers D.K) w x

def aZ (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : FiniteAdeleRing (𝓞 D.K) D.K :=
  RestrictedProduct.single (fun v : RamanujanSelberg.Pl D.K => v.adicCompletionIntegers D.K) w x

lemma aS_at (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : (aS w x) w = x :=
  Pi.mulSingle_eq_same (M := fun v : RamanujanSelberg.Pl D.K => v.adicCompletion D.K) w x

lemma aZ_apply_self (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : (aZ w x) w = x :=
  Pi.single_eq_same (M := fun v : RamanujanSelberg.Pl D.K => v.adicCompletion D.K) w x

lemma aS_off (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) {v : RamanujanSelberg.Pl D.K} (hv : v ≠ w) : (aS w x) v = 1 :=
  Pi.mulSingle_eq_of_ne (M := fun v : RamanujanSelberg.Pl D.K => v.adicCompletion D.K) hv x

lemma aZ_apply_of_ne (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) {v : RamanujanSelberg.Pl D.K} (hv : v ≠ w) : (aZ w x) v = 0 :=
  Pi.single_eq_of_ne (M := fun v : RamanujanSelberg.Pl D.K => v.adicCompletion D.K) hv x

def eM (w : RamanujanSelberg.Pl D.K) (X : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) :
    Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) :=
  fun i j => if i = j then aS w (X i j) else aZ w (X i j)

lemma eM_at (w : RamanujanSelberg.Pl D.K) (X : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (i j : Fin D.N) :
    (eM w X i j) w = X i j := by
  by_cases hij : i = j
  · have e : eM w X i j = aS w (X i j) := if_pos hij
    rw [e, aS_at]
  · have e : eM w X i j = aZ w (X i j) := if_neg hij
    rw [e, aZ_apply_self]

lemma eM_off (w : RamanujanSelberg.Pl D.K) (X : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) {v : RamanujanSelberg.Pl D.K}
    (hv : v ≠ w) (i j : Fin D.N) :
    (eM w X i j) v = (1 : Matrix (Fin D.N) (Fin D.N) (v.adicCompletion D.K)) i j := by
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · have e : eM w X i j = aS w (X i j) := if_pos hij
    rw [e, aS_off w _ hv, if_pos hij]
  · have e : eM w X i j = aZ w (X i j) := if_neg hij
    rw [e, aZ_apply_of_ne w _ hv, if_neg hij]

lemma ev_mul (P Q : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) (v : RamanujanSelberg.Pl D.K) (i j : Fin D.N) :
    ((P * Q) i j) v = ∑ l, (P i l) v * (Q l j) v := by
  have h : (P * Q).map (RestrictedProduct.evalRingHom (fun v : RamanujanSelberg.Pl D.K => v.adicCompletion D.K) v) =
      P.map (RestrictedProduct.evalRingHom (fun v : RamanujanSelberg.Pl D.K => v.adicCompletion D.K) v) *
      Q.map (RestrictedProduct.evalRingHom (fun v : RamanujanSelberg.Pl D.K => v.adicCompletion D.K) v) := Matrix.map_mul
  have h2 := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.mul_apply] at h2
  exact h2

lemma eM_mul_one (w : RamanujanSelberg.Pl D.K) (X Y : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (h : X * Y = 1) :
    eM w X * eM w Y = 1 := by
  refine Matrix.ext fun i j => ?_
  apply IsDedekindDomain.FiniteAdeleRing.ext
  intro v
  rw [ev_mul]
  have h1 : ((1 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) i j) v =
      (1 : Matrix (Fin D.N) (Fin D.N) (v.adicCompletion D.K)) i j := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
  rw [h1]
  by_cases hv : v = w
  · subst hv
    simp only [eM_at]
    rw [← Matrix.mul_apply, h]
  · simp only [eM_off w _ hv]
    rw [← Matrix.mul_apply, mul_one]

def eG (w : RamanujanSelberg.Pl D.K) (Q : GL (Fin D.N) (w.adicCompletion D.K)) : FiniteAdelicGL₁₁ D :=
  ⟨eM w Q.val, eM w (Q⁻¹).val, eM_mul_one w _ _ (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]),
    eM_mul_one w _ _ (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])⟩

lemma isLocAt_eG (w : RamanujanSelberg.Pl D.K) (Q : GL (Fin D.N) (w.adicCompletion D.K)) : IsLocAt D w Q.val (eG w Q) := by
  refine ⟨?_, fun v hv => ?_⟩
  · exact Matrix.ext fun i j => eM_at w Q.val i j
  · exact Units.ext (Matrix.ext fun i j => eM_off w Q.val hv i j)

lemma exists_loc (w : RamanujanSelberg.Pl D.K) (Q : GL (Fin D.N) (w.adicCompletion D.K)) : ∃ x : FiniteAdelicGL₁₁ D, IsLocAt D w Q.val x :=
  ⟨eG w Q, isLocAt_eG w Q⟩

lemma localComponent_eq_of_isLocAt {w : RamanujanSelberg.Pl D.K} {a : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)} {x : FiniteAdelicGL₁₁ D}
    (hx : IsLocAt D w a x) (Q : GL (Fin D.N) (w.adicCompletion D.K)) (hQ : Q.val = a) : atW D w x = Q :=
  Units.ext (hx.1.trans hQ.symm)

end loc
end ArtinGaloisProofs.LevelConjugateDecomposition
