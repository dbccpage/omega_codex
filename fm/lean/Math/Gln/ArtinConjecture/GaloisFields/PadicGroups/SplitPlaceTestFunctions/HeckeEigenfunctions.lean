import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.Properties
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section IteratedIntegral
variable {k : Type} [Field k] [NumberField k] {N : ℕ} {w : RamanujanSelberg.Pl k}

theorem fold_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ} (hF : ∀ b, IsRightIntegralInvariantPair (F b))
    (hI : ∀ x, Integrable (fun b => F b x) μ) :
    ∀ (l : List (Bool × GL (Fin N) (w.adicCompletion k))) (y : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k)),
    Integrable (fun b => Fold (w := w) l (F b) y) μ ∧
      ∫ b, Fold (w := w) l (F b) y ∂μ = Fold (w := w) l (fun x => ∫ b, F b x ∂μ) y
  | [], y => ⟨hI y, rfl⟩
  | p :: l, y => by
    have hF' : IsRightIntegralInvariantPair (w := w) (fun x => ∫ b, F b x ∂μ) := fun y₁ y₂ κ hκ =>
      ⟨by simp only [(hF _ y₁ y₂ κ hκ).1], by simp only [(hF _ y₁ y₂ κ hκ).2]⟩
    have ih := fold_integral μ hF hI l
    simp only [fold_cons]
    rw [pairHecke_eq_sum_reps (fold_rk hF' l)]
    have e : ∀ b, hkS w p (Fold (w := w) l (F b)) y = if p.1 then ∑ j ∈ Jof w p.2, Fold (w := w) l (F b) (y.1, y.2 * j)
        else ∑ j ∈ Jof w p.2, Fold (w := w) l (F b) (y.1 * j, y.2) := fun b => pairHecke_eq_sum_reps (fold_rk (hF b) l) p y
    simp only [e]
    split_ifs
    · refine ⟨integrable_finset_sum _ fun j _ => (ih _).1, ?_⟩
      rw [integral_finset_sum _ fun j _ => (ih _).1]
      exact Finset.sum_congr rfl fun j _ => (ih _).2
    · refine ⟨integrable_finset_sum _ fun j _ => (ih _).1, ?_⟩
      rw [integral_finset_sum _ fun j _ => (ih _).1]
      exact Finset.sum_congr rfl fun j _ => (ih _).2

theorem fold_eig {A B : GL (Fin N) (w.adicCompletion k) → ℂ} (hA : IsRightIntegralInvariant₂ w A) (hB : IsRightIntegralInvariant₂ w B)
    (lamA lamB : GL (Fin N) (w.adicCompletion k) → ℂ)
    (eA : ∀ g y, hkLoc w g A y = lamA g * A y) (eB : ∀ g y, hkLoc w g B y = lamB g * B y) :
    ∀ (l : List (Bool × GL (Fin N) (w.adicCompletion k))) (y : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k)),
    Fold (w := w) l (fun x => A x.1 * B x.2) y = (l.map fun p => if p.1 then lamB p.2 else lamA p.2).prod * (A y.1 * B y.2)
  | [], y => by simp [Fold]
  | p :: l, y => by
    rw [fold_cons]
    have ih : Fold (w := w) l (fun x => A x.1 * B x.2) =
        fun x => (l.map fun p => if p.1 then lamB p.2 else lamA p.2).prod * (A x.1 * B x.2) :=
      funext (fold_eig hA hB lamA lamB eA eB l)
    rw [ih]
    unfold hkS
    split_ifs with hp
    · have e1 : hkLoc w p.2 (fun z => (l.map fun p => if p.1 then lamB p.2 else lamA p.2).prod * (A y.1 * B z)) y.2 =
          (l.map fun p => if p.1 then lamB p.2 else lamA p.2).prod * A y.1 * hkLoc w p.2 B y.2 := by
        rw [localHecke_eq_sum_reps (fun z κ hκ => by simp only [hB z κ hκ]) _ (Jof_spec w p.2), localHecke_eq_sum_reps hB _ (Jof_spec w p.2),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, eB, List.map_cons, List.prod_cons, if_pos hp]; ring
    · have e1 : hkLoc w p.2 (fun z => (l.map fun p => if p.1 then lamB p.2 else lamA p.2).prod * (A z * B y.2)) y.1 =
          (l.map fun p => if p.1 then lamB p.2 else lamA p.2).prod * B y.2 * hkLoc w p.2 A y.1 := by
        rw [localHecke_eq_sum_reps (fun z κ hκ => by simp only [hA z κ hκ]) _ (Jof_spec w p.2), localHecke_eq_sum_reps hA _ (Jof_spec w p.2),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, eA, List.map_cons, List.prod_cons, if_neg hp]; ring
end IteratedIntegral
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
