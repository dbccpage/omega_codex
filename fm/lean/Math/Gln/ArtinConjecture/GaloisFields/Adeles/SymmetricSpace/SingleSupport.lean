import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitSurjectivity
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairSurjectivity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.PW DworkFamily.St ArtinGaloisProofs.a12_conj
variable {k : Fld} [NumberField k] [IsCMField k]

def d (w : RamanujanSelberg.Pl k) (x : w.adicCompletion k) : RamanujanSelberg.Ad k :=
  inF (RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w x)

theorem d_fst (w : RamanujanSelberg.Pl k) (x : w.adicCompletion k) : (d w x).1 = 0 := rfl

theorem d_self (w : RamanujanSelberg.Pl k) (x : w.adicCompletion k) : (d w x).2 w = x := by
  show (RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w x) w = x
  simp

theorem d_ne (w u : RamanujanSelberg.Pl k) (h : u ≠ w) (x : w.adicCompletion k) : (d w x).2 u = 0 := by
  show (RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w x) u = 0
  simp [Pi.single_eq_of_ne h]

theorem d_add (w : RamanujanSelberg.Pl k) (x y : w.adicCompletion k) : d w (x + y) = d w x + d w y := by
  refine Prod.ext (show (0 : InfiniteAdeleRing k) = 0 + 0 by rw [add_zero]) (RestrictedProduct.ext _ _ fun u => ?_)
  by_cases h : u = w
  · subst h; show (d u (x + y)).2 u = (d u x).2 u + (d u y).2 u; simp [d_self]
  · show (d w (x + y)).2 u = (d w x).2 u + (d w y).2 u; simp [d_ne w u h]

theorem d_mul (w : RamanujanSelberg.Pl k) (x y : w.adicCompletion k) : d w (x * y) = d w x * d w y := by
  refine Prod.ext (show (0 : InfiniteAdeleRing k) = 0 * 0 by rw [mul_zero]) (RestrictedProduct.ext _ _ fun u => ?_)
  by_cases h : u = w
  · subst h; show (d u (x * y)).2 u = (d u x).2 u * (d u y).2 u; simp [d_self]
  · show (d w (x * y)).2 u = (d w x).2 u * (d w y).2 u; simp [d_ne w u h]

theorem d_zero (w : RamanujanSelberg.Pl k) : d w 0 = 0 := by
  have := d_add w 0 0
  simpa using this

def ev (u : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* u.adicCompletion k :=
  { toFun := fun a => a.2 u, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem ev_apply (u : RamanujanSelberg.Pl k) (a : RamanujanSelberg.Ad k) : ev u a = a.2 u := rfl

theorem adele_ext {a b : RamanujanSelberg.Ad k} (h1 : a.1 = b.1) (h2 : ∀ u : RamanujanSelberg.Pl k, a.2 u = b.2 u) : a = b :=
  Prod.ext h1 (RestrictedProduct.ext _ _ h2)

def fs : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k := RingHom.fst _ _

theorem mat_ext {N : ℕ} {M M' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)}
    (h1 : M.map fs = M'.map fs) (h2 : ∀ u : RamanujanSelberg.Pl k, M.map (ev u) = M'.map (ev u)) :
    M = M' := by
  ext i j
  exact adele_ext (congrFun (congrFun h1 i) j) (fun u => congrFun (congrFun (h2 u) i) j)

end ArtinGaloisProofs.SplitPairSurjectivity
