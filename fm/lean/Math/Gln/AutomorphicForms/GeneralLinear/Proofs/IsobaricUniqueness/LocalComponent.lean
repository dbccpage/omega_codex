import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricIdeleOrder
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

def cp (v : Pl k) : Ad k →+* v.adicCompletion k where
  toFun x := (Prod.snd (α := InfiniteAdeleRing k) (β := FiniteAdeleRing (𝓞 k) k) x) v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem localComponent_algebraMap (v : Pl k) (a : k) : cp v (algebraMap k (Ad k) a) = (a : v.adicCompletion k) := rfl

theorem cp_det_jFin_of_ne (v w : Pl k) (h : GL (Fin 1) (v.adicCompletion k)) (hw : w ≠ v) :
    cp w ((Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v h : G k 1) : (Ad k)ˣ) : Ad k) = 1 := by
  simp [Matrix.det_unique, finitePlaceEmbedding, emb, cp]
  show (Pi.single (M := fun w : Pl k => w.adicCompletion k) v ((h : Matrix (Fin 1) (Fin 1) _) 0 0) w) -
    Pi.single (M := fun w : Pl k => w.adicCompletion k) v 1 w = 0
  simp [Pi.single_eq_of_ne hw]

theorem cp_det_jFin_self (v : Pl k) (h : GL (Fin 1) (v.adicCompletion k)) :
    cp v ((Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v h : G k 1) : (Ad k)ˣ) : Ad k) = (h : Matrix (Fin 1) (Fin 1) (v.adicCompletion k)) 0 0 := by
  simp [Matrix.det_unique, finitePlaceEmbedding, emb, cp]
  show 1 + ((Pi.single (M := fun w : Pl k => w.adicCompletion k) v ((h : Matrix (Fin 1) (Fin 1) _) 0 0) v) -
    Pi.single (M := fun w : Pl k => w.adicCompletion k) v 1 v) = (h : Matrix (Fin 1) (Fin 1) _) 0 0
  simp

end GeneralLinearForms.Proofs₂.IsobaricIdeleOrder
