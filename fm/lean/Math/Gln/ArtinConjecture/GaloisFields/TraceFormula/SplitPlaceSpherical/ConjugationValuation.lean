import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemPieces
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.ConstantTerms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalComponentsAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.SatakeTransport
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

section val
variable {K : Type} [Field K] [NumberField K]

theorem v_eq {w w' : RamanujanSelberg.Pl K} (hq : Ideal.absNorm w.asIdeal = Ideal.absNorm w'.asIdeal)
    (x : w.adicCompletion K) (y : w'.adicCompletion K) (h : ‖x‖ = ‖y‖) : Valued.v x = Valued.v y := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def] at h
  have h2 := NNReal.coe_injective h
  have key : ∀ (e e' : NNReal) (he : e ≠ 0) (he' : e' ≠ 0), e = e' → ∀ a b,
      WithZeroMulInt.toNNReal he a = WithZeroMulInt.toNNReal he' b →
        WithZeroMulInt.toNNReal he a = WithZeroMulInt.toNNReal he b := by
    rintro e _ he he' rfl a b h
    exact h
  exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).injective
    (key _ _ _ _ (by exact_mod_cast hq) _ _ h2)

end val

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def l0 (u : RamanujanSelberg.Pl k) (y : u.adicCompletion k) : RamanujanSelberg.Ad k :=
  (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from
    (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) u y))

theorem l0_same (u : RamanujanSelberg.Pl k) (y : u.adicCompletion k) : (l0 u y).2 u = y :=
  RestrictedProduct.single_eq_same _ _ _

theorem l0_ne {u v : RamanujanSelberg.Pl k} (h : v ≠ u) (y : u.adicCompletion k) : (l0 u y).2 v = 0 :=
  RestrictedProduct.single_eq_of_ne _ _ h

theorem snd_sub (x y : RamanujanSelberg.Ad k) (v : RamanujanSelberg.Pl k) : (x - y).2 v = x.2 v - y.2 v := rfl
theorem snd_add (x y : RamanujanSelberg.Ad k) (v : RamanujanSelberg.Pl k) : (x + y).2 v = x.2 v + y.2 v := rfl
theorem snd_mul (x y : RamanujanSelberg.Ad k) (v : RamanujanSelberg.Pl k) : (x * y).2 v = x.2 v * y.2 v := rfl
theorem snd_one (v : RamanujanSelberg.Pl k) : (1 : RamanujanSelberg.Ad k).2 v = 1 := rfl

variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c)

def ph (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : w.adicCompletion k := (c (l0 (conjOf w) y)).2 w
def ps (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (conjOf w).adicCompletion k := (c (l0 w y)).2 (conjOf w)

include hc in
theorem c_w (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) : (c x).2 w = ph c w (x.2 (conjOf w)) := by
  have h := ArtinGaloisProofs.a12_conj.c_norm c hc (x - l0 (conjOf w) (x.2 (conjOf w))) w
  rw [snd_sub, l0_same, sub_self, norm_zero, map_sub, snd_sub] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 h)

include hc in
theorem conj_apply_conjOf (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) : (c x).2 (conjOf w) = ps c w (x.2 w) := by
  have h := ArtinGaloisProofs.a12_conj.c_norm c hc (x - l0 w (x.2 w)) (conjOf w)
  rw [ArtinGaloisProofs.g1true.conjOf_conjOf, snd_sub, l0_same, sub_self, norm_zero, map_sub, snd_sub] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 h)

include hc in
theorem ph_ps_cancel (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : ph c w (ps c w y) = y := by
  have h := c_w c hc w (c (l0 w y))
  rw [ArtinGaloisProofs.a12_conj.c_invol c hc, l0_same] at h
  exact h.symm

include hc in
theorem ps_ph_cancel (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : ps c w (ph c w y) = y := by
  have h := conj_apply_conjOf c hc w (c (l0 (conjOf w) y))
  rw [ArtinGaloisProofs.a12_conj.c_invol c hc, l0_same] at h
  exact h.symm

def E (w : RamanujanSelberg.Pl k) : (conjOf w).adicCompletion k ≃+* w.adicCompletion k where
  toFun := ph c w
  invFun := ps c w
  left_inv := ps_ph_cancel c hc w
  right_inv := ph_ps_cancel c hc w
  map_mul' a b := by
    have h := c_w c hc w (l0 (conjOf w) a * l0 (conjOf w) b)
    rw [map_mul, snd_mul, snd_mul, l0_same, l0_same] at h
    exact h.symm
  map_add' a b := by
    have h := c_w c hc w (l0 (conjOf w) a + l0 (conjOf w) b)
    rw [map_add, snd_add, snd_add, l0_same, l0_same] at h
    exact h.symm

theorem E_apply (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : E c hc w y = ph c w y := rfl
theorem E_symm_apply (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (E c hc w).symm y = ps c w y := rfl

theorem c_w' (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) : (c x).2 w = E c hc w (x.2 (conjOf w)) := c_w c hc w x
theorem c_wb' (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.Ad k) : (c x).2 (conjOf w) = (E c hc w).symm (x.2 w) := conj_apply_conjOf c hc w x

theorem norm_E (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : ‖E c hc w y‖ = ‖y‖ := by
  show ‖(c (l0 (conjOf w) y)).2 w‖ = _
  rw [ArtinGaloisProofs.a12_conj.c_norm c hc, l0_same]

theorem val_E (w : RamanujanSelberg.Pl k) (y : (conjOf w).adicCompletion k) : Valued.v (E c hc w y) = Valued.v y :=
  v_eq (ArtinGaloisProofs.g1true.absNorm_conjOf w).symm _ _ (norm_E c hc w y)

theorem valued_conjEquiv_symm (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : Valued.v ((E c hc w).symm y) = Valued.v y := by
  rw [← val_E c hc w, RingEquiv.apply_symm_apply]

end ArtinGaloisProofs.SplitOutsideComparison
