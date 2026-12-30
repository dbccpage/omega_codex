import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def singleFiniteAdele (u : RamanujanSelberg.Pl k) (x : u.adicCompletion k) : RamanujanSelberg.Ad k :=
  ((0 : InfiniteAdeleRing k), RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) u x)

theorem jFin_entry (u : RamanujanSelberg.Pl k) (y : GL (Fin r) (u.adicCompletion k)) (i j : Fin r) :
    (RamanujanSelberg.finitePlaceEmbedding u y).val i j = (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j + singleFiniteAdele u ((y.val - 1) i j) := rfl

theorem cpt_entry (v : RamanujanSelberg.Pl k) (g : RamanujanSelberg.G k r) (i j : Fin r) : (cpt v g).val i j = (g.val i j).2 v := rfl

theorem aF_snd_apply_self (u : RamanujanSelberg.Pl k) (x : u.adicCompletion k) : (singleFiniteAdele u x).2 u = x :=
  RestrictedProduct.single_eq_same _ _ x
theorem adeleSingleFinitePlace_snd_of_ne {u v : RamanujanSelberg.Pl k} (hv : v ≠ u) (x : u.adicCompletion k) : (singleFiniteAdele u x).2 v = 0 :=
  RestrictedProduct.single_eq_of_ne _ x hv

theorem adele_one_snd_apply (v : RamanujanSelberg.Pl k) : (1 : RamanujanSelberg.Ad k).2 v = 1 := rfl
theorem zero2 (v : RamanujanSelberg.Pl k) : (0 : RamanujanSelberg.Ad k).2 v = 0 := rfl

theorem cpt_jFin_same (u : RamanujanSelberg.Pl k) (y : GL (Fin r) (u.adicCompletion k)) : cpt u (RamanujanSelberg.finitePlaceEmbedding u y) = y := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_entry, jFin_entry]
  show ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 u + (singleFiniteAdele u ((y.val - 1) i j)).2 u = y.val i j
  rw [aF_snd_apply_self]
  by_cases h : i = j
  · subst h; simp [adele_one_snd_apply]
  · simp [h, zero2]

theorem cpt_jFin_ne {u v : RamanujanSelberg.Pl k} (hv : v ≠ u) (y : GL (Fin r) (u.adicCompletion k)) : cpt v (RamanujanSelberg.finitePlaceEmbedding u y) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_entry, jFin_entry]
  show ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 v + (singleFiniteAdele u ((y.val - 1) i j)).2 v = (1 : GL (Fin r) (v.adicCompletion k)).val i j
  rw [adeleSingleFinitePlace_snd_of_ne hv]
  by_cases h : i = j
  · subst h; simp [adele_one_snd_apply]
  · simp [h, zero2]

theorem projectionToPlaces_mul_localEmbedding (T : Finset (RamanujanSelberg.Pl k)) (w : T) (y : GL (Fin r) (w.1.adicCompletion k)) (g : RamanujanSelberg.G k r) :
    prT T (g * RamanujanSelberg.finitePlaceEmbedding w.1 y) = prT T g * Pi.mulSingle w y := by
  funext w'
  simp only [prT, map_mul, Pi.mul_apply]
  by_cases h : w' = w
  · subst h; rw [Pi.mulSingle_eq_same, cpt_jFin_same]
  · rw [Pi.mulSingle_eq_of_ne h, cpt_jFin_ne (fun e => h (Subtype.ext e)), mul_one]

theorem projectionToPlaces_localEmbedding_mul (T : Finset (RamanujanSelberg.Pl k)) (w : T) (y : GL (Fin r) (w.1.adicCompletion k)) (g : RamanujanSelberg.G k r) :
    prT T (RamanujanSelberg.finitePlaceEmbedding w.1 y * g) = Pi.mulSingle w y * prT T g := by
  funext w'
  simp only [prT, map_mul, Pi.mul_apply]
  by_cases h : w' = w
  · subst h; rw [Pi.mulSingle_eq_same, cpt_jFin_same]
  · rw [Pi.mulSingle_eq_of_ne h, cpt_jFin_ne (fun e => h (Subtype.ext e)), one_mul]

end ArtinGaloisProofs.SpectralMeasureRelations
