import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.ProductOverPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.LocalComponent
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k]

theorem cpt_jFin_self {N : ℕ} (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) : cpt w (RamanujanSelberg.finitePlaceEmbedding w x) = x :=
  ArtinGaloisProofs.GenericLocalComponent.map_evw_jFin w x

theorem cpt_jFin_ne {N : ℕ} {w w' : RamanujanSelberg.Pl k} (h : w' ≠ w) (x : GL (Fin N) (w.adicCompletion k)) :
    cpt w' (RamanujanSelberg.finitePlaceEmbedding w x) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show ((RamanujanSelberg.finitePlaceEmbedding w x).val i j).2 w' = (1 : Matrix (Fin N) (Fin N) (w'.adicCompletion k)) i j
  rw [ArtinGaloisProofs.GenericLocalComponent.jFin_val]
  have : (ArtinGalois.F3G.localToAdeleAddHom w (x.val i j - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) i j)).2 w' = 0 := by
    change (RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w _) w' = 0
    exact RestrictedProduct.single_eq_of_ne _ _ h
  have e : ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j +
      ArtinGalois.F3G.localToAdeleAddHom w (x.val i j - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) i j)).2 w' =
      ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 w' +
        (ArtinGalois.F3G.localToAdeleAddHom w (x.val i j - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) i j)).2 w' := rfl
  rw [e, this, add_zero]
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]; rfl

theorem infOne_jFin {N : ℕ} (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) : InfOne (RamanujanSelberg.finitePlaceEmbedding w x) := by
  intro a b
  rw [ArtinGaloisProofs.GenericLocalComponent.jFin_val]
  have : (ArtinGalois.F3G.localToAdeleAddHom w (x.val a b - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) a b)).1 = 0 := rfl
  have e : ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b +
      ArtinGalois.F3G.localToAdeleAddHom w (x.val a b - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) a b)).1 =
      ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) a b).1 +
        (ArtinGalois.F3G.localToAdeleAddHom w (x.val a b - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) a b)).1 := rfl
  rw [e, this, add_zero]
  by_cases hab : a = b
  · subst hab; rw [Matrix.one_apply_eq, if_pos rfl]; rfl
  · rw [Matrix.one_apply_ne hab, if_neg hab]; rfl

theorem existsAdelicMatrixWithComponents_holds : ExistsAdelicMatrixWithComponents := by
  intro k _ N l hl
  refine ⟨(l.map fun p => RamanujanSelberg.finitePlaceEmbedding p.1 p.2).prod, fun p hp => ?_, fun w hw => ?_, ?_⟩
  · have hl' : l.Nodup := hl.of_map _
    rw [map_list_prod, List.map_map]
    have := prod_single l hl' (cpt p.1 ∘ fun p : (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k)) => RamanujanSelberg.finitePlaceEmbedding p.1 p.2) p
      (fun q hq hqp => by
        have hne : p.1 ≠ q.1 := fun e => hqp (List.inj_on_of_nodup_map hl hq hp e.symm)
        exact cpt_jFin_ne hne q.2)
    rw [this, if_pos hp]
    exact cpt_jFin_self p.1 p.2
  · rw [map_list_prod, List.map_map]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hne : w ≠ q.1 := fun e => hw (e ▸ List.mem_map_of_mem hq)
    exact cpt_jFin_ne hne q.2
  · exact infOne_prod _ (fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact infOne_jFin q.1 q.2)

end ArtinGaloisProofs.TestSystemExistence
