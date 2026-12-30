import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.IteratedIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.MeanDerivative
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegInsertion
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

lemma binom (x y : ℂ) (r : ℕ) :
    (x - y) ^ r = ∑ s : Finset (Fin r), (-1) ^ s.card * (x ^ sᶜ.card * y ^ s.card) := by
  have h := Finset.prod_add (fun _ : Fin r => -y) (fun _ => x) Finset.univ
  have e : (x - y) ^ r = ∏ _j : Fin r, (-y + x) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [e, h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const, Finset.prod_const, neg_pow]
  ring

lemma sh_zero {B : Places} (a : B.P → ℂ) : sh a 0 = a := by
  funext p; simp [sh]

lemma map_const_sort {α : Type} {r : ℕ} (s : Finset (Fin r)) (b : α) :
    (s.sort).map (fun _ : Fin r => b) = List.replicate s.card b := by
  rw [List.map_const', Finset.length_sort]

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

lemma meanK_zero_of_linear {l : ℝ} {Θ : B.P → ℂ}
    (hlin : ∀ f ∈ W.LenK i l, ∀ f' ∈ W.LenK i l, ∀ s : ℂ, W.placewiseMean i (s • f + f') Θ = s * W.placewiseMean i f Θ + W.placewiseMean i f' Θ) :
    W.placewiseMean i 0 Θ = 0 := by
  have h := hlin 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) 1
  simp only [smul_zero, add_zero, one_mul] at h
  linear_combination -h

lemma meanK_finset_sum_smul {l : ℝ} {Θ : B.P → ℂ}
    (hlin : ∀ f ∈ W.LenK i l, ∀ f' ∈ W.LenK i l, ∀ s : ℂ, W.placewiseMean i (s • f + f') Θ = s * W.placewiseMean i f Θ + W.placewiseMean i f' Θ)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (F : ι → W.K → ℂ) (hF : ∀ j ∈ S, F j ∈ W.LenK i l) :
    W.placewiseMean i (∑ j ∈ S, a j • F j) Θ = ∑ j ∈ S, a j * W.placewiseMean i (F j) Θ := by
  induction S using Finset.induction_on with
  | empty => simpa using meanK_zero_of_linear W i hlin
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      hlin _ (hF j (Finset.mem_insert_self _ _)) _
        (Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (hF x (Finset.mem_insert_of_mem hx))),
      ih fun x hx => hF x (Finset.mem_insert_of_mem hx)]

end ArtinGaloisProofs.LegInsertion
