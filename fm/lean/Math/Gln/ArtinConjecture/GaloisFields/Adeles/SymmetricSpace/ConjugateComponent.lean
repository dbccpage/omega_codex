import Gln.ArtinConjecture.GaloisFields.Adeles.SymmetricSpace.SingleSupport
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairSurjectivity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.PW DworkFamily.St ArtinGaloisProofs.a12_conj
variable {k : Fld} [NumberField k] [IsCMField k]
section
variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (w : RamanujanSelberg.Pl k)

include hc in
theorem conj_localInclusion_fst (x : w.adicCompletion k) : (c (d w x)).1 = 0 := by
  have h : d w x = eF * d w x := Prod.ext (zero_mul _).symm (one_mul _).symm
  rw [h, map_mul]
  change (c eF).1 * (c (d w x)).1 = 0
  rw [map_finiteIdempotent_fst c hc, zero_mul]

include hc in
theorem conj_localInclusion_snd_of_ne (u : RamanujanSelberg.Pl k) (hu : u ≠ conjOf w) (x : w.adicCompletion k) : (c (d w x)).2 u = 0 := by
  have h1 : conjOf u ≠ w := fun h => hu (by rw [← h, ArtinGaloisProofs.g1true.conjOf_conjOf])
  rw [← norm_eq_zero, c_norm c hc, d_ne w _ h1, norm_zero]

include hc in
theorem conj_localInclusion_one_snd_conjOf : (c (d w 1)).2 (conjOf w) = 1 := by
  have hid : c (d w 1) * c (d w 1) = c (d w 1) := by rw [← map_mul, ← d_mul, mul_one]
  have h2 : (c (d w 1)).2 (conjOf w) * (c (d w 1)).2 (conjOf w) = (c (d w 1)).2 (conjOf w) := by
    have := congrArg (ev (conjOf w)) hid
    rwa [map_mul] at this
  rcases idem_field h2 with h | h
  · exfalso
    have hn := c_norm c hc (d w 1) (conjOf w)
    rw [h, ArtinGaloisProofs.g1true.conjOf_conjOf, d_self, norm_zero, norm_one] at hn
    exact zero_ne_one hn
  · exact h

def beta : w.adicCompletion k →+* (conjOf w).adicCompletion k where
  toFun x := (c (d w x)).2 (conjOf w)
  map_one' := conj_localInclusion_one_snd_conjOf c hc w
  map_mul' x y := by
    show ev (conjOf w) (c (d w (x * y))) = ev (conjOf w) (c (d w x)) * ev (conjOf w) (c (d w y))
    rw [d_mul, map_mul, map_mul]
  map_zero' := by
    show ev (conjOf w) (c (d w 0)) = 0
    rw [d_zero, map_zero, map_zero]
  map_add' x y := by
    show ev (conjOf w) (c (d w (x + y))) = ev (conjOf w) (c (d w x)) + ev (conjOf w) (c (d w y))
    rw [d_add, map_add, map_add]

def e : RamanujanSelberg.Ad k := 1 - d w 1 - c (d w 1)

include hc in
theorem c_e : c (e c w) = e c w := by
  unfold e
  rw [map_sub, map_sub, map_one, c_invol c hc]
  abel

variable {N : ℕ}
def ConjugateComponentMatrix (y : GL (Fin N) (w.adicCompletion k)) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  Matrix.of fun i j => d w (y.val i j) + c (d w ((y⁻¹).val i j)) + if i = j then e c w else 0

theorem symmetricSpaceMatrix_map {T : Type*} [Ring T] (y : GL (Fin N) (w.adicCompletion k)) (f : RamanujanSelberg.Ad k →+* T)
    (a b : w.adicCompletion k → T) (t : T) (ha : ∀ x, f (d w x) = a x) (hb : ∀ x, f (c (d w x)) = b x)
    (ht : f (e c w) = t) :
    (ConjugateComponentMatrix c w y).map f = y.val.map a + (y⁻¹).val.map b + diagonal (fun _ => t) := by
  ext i j
  simp only [ConjugateComponentMatrix, map_apply, of_apply, Matrix.add_apply, map_add, ha, hb]
  split_ifs with h <;> simp [ht, h]

theorem map_zero_fun {T T' : Type*} [Zero T'] (M : Matrix (Fin N) (Fin N) T) : M.map (fun _ => (0 : T')) = 0 := by
  ext i j; rfl

end
end ArtinGaloisProofs.SplitPairSurjectivity
