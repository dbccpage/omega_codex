import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinIdempotent.LevelBound
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinLocalGlobalReps
open ArtinGalois.Fam NumberField IsDedekindDomain

variable {B : Base} {D : Datum B}

abbrev ev (v : RamanujanSelberg.Pl D.K) : FiniteAdeleRing (𝓞 D.K) D.K →+* v.adicCompletion D.K :=
  RestrictedProduct.evalRingHom _ v

def singleTerm₂ (w : RamanujanSelberg.Pl D.K) (z : w.adicCompletion D.K) : FiniteAdeleRing (𝓞 D.K) D.K :=
  RestrictedProduct.single (fun v : RamanujanSelberg.Pl D.K => v.adicCompletionIntegers D.K) w z

lemma eval_singleAdele (w v : RamanujanSelberg.Pl D.K) (z : w.adicCompletion D.K) : ev v (singleTerm₂ w z) = Pi.single w z v := rfl

lemma far_ext (x y : FiniteAdeleRing (𝓞 D.K) D.K) (h : ∀ v, ev v x = ev v y) : x = y := by
  apply Subtype.ext; funext v; exact h v

def liftM (w : RamanujanSelberg.Pl D.K) (a : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) :
    Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) :=
  fun i j => singleTerm₂ w (a i j - (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j) +
    (1 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) i j

lemma ev_liftM_same (w : RamanujanSelberg.Pl D.K) (a : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) :
    (ev (D := D) w).mapMatrix (liftM w a) = a := by
  funext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, liftM, map_add, eval_singleAdele, Pi.single_eq_same, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

lemma ev_liftM_ne {w v : RamanujanSelberg.Pl D.K} (h : v ≠ w) (a : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) :
    (ev (D := D) v).mapMatrix (liftM w a) = 1 := by
  funext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, liftM, map_add, eval_singleAdele, Pi.single_eq_of_ne h, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

lemma mat_ext (m m' : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K))
    (h : ∀ v, (ev (D := D) v).mapMatrix m = (ev (D := D) v).mapMatrix m') : m = m' := by
  funext i j
  exact far_ext _ _ fun v => congrFun (congrFun (h v) i) j

lemma liftM_mul (w : RamanujanSelberg.Pl D.K) (a b : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (hab : a * b = 1) :
    liftM w a * liftM w b = 1 := by
  apply mat_ext
  intro v
  rw [map_mul, map_one]
  by_cases h : v = w
  · subst h; rw [ev_liftM_same, ev_liftM_same, hab]
  · rw [ev_liftM_ne h, ev_liftM_ne h, one_mul]

def localToAdelicGL₂ (w : RamanujanSelberg.Pl D.K) (x : GL (Fin D.N) (w.adicCompletion D.K)) : FiniteAdelicGL₁₁ D where
  val := liftM w x.val
  inv := liftM w x⁻¹.val
  val_inv := liftM_mul w _ _ (by simp)
  inv_val := liftM_mul w _ _ (by simp)

lemma componentAt_val (v : RamanujanSelberg.Pl D.K) (g : FiniteAdelicGL₁₁ D) : (atW D v g).val = (ev (D := D) v).mapMatrix g.val := rfl

lemma componentAt_localToAdelicGL_same (w : RamanujanSelberg.Pl D.K) (x : GL (Fin D.N) (w.adicCompletion D.K)) : atW D w (localToAdelicGL₂ w x) = x := by
  ext : 1
  rw [componentAt_val]; exact ev_liftM_same w x.val

lemma componentAt_localToAdelicGL_ne {w v : RamanujanSelberg.Pl D.K} (h : v ≠ w) (x : GL (Fin D.N) (w.adicCompletion D.K)) :
    atW D v (localToAdelicGL₂ w x) = 1 := by
  ext : 1
  rw [componentAt_val]; exact ev_liftM_ne h x.val

end ArtinGaloisProofs.BernsteinLocalGlobalReps
