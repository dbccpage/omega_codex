import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.MeanLinearity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegInsertion
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def loL (r₁ : ℕ) {r₂ : ℕ} (a₁ aS : B.P → ℂ) (s : Finset (Fin r₂)) : List (B.P → ℂ) :=
  List.replicate r₁ a₁ ++ ((sᶜ).sort).map (fun _ : Fin r₂ => aS)
def laL {r₂ : ℕ} (aS : B.P → ℂ) (s : Finset (Fin r₂)) : List (B.P → ℂ) := (s.sort).map (fun _ : Fin r₂ => aS)
def gL (r₁ : ℕ) {r₂ : ℕ} (a₁ aS : B.P → ℂ) (s : Finset (Fin r₂)) (x : W.K) : ℂ :=
  ((loL r₁ a₁ aS s).map fun a => ∑' p, a p * W.x i p x).prod

theorem key {e₂ : ℝ} {o₀ : W.Ω i} {cf : List (Ptc B)} {a₀ a₁ aS : B.P → ℂ} {P : ℂ} {r₁ r₂ k : ℕ} {l : ℝ}
    (hlin : ∀ f ∈ W.LenK i l, ∀ f' ∈ W.LenK i l, ∀ s : ℂ,
      W.placewiseMean i (s • f + f') (W.J cf + a₀) = s * W.placewiseMean i f (W.J cf + a₀) + W.placewiseMean i f' (W.J cf + a₀))
    (hmem : ∀ s : Finset (Fin r₂),
      (fun x => gL W i r₁ a₁ aS s x * ((laL aS s).map fun a => bias W c i e₂ a (o₀, x)).prod) ∈ W.LenK i l)
    (hAux : ∀ s : Finset (Fin r₂),
      W.placewiseMean i (fun x => gL W i r₁ a₁ aS s x * ((laL aS s).map fun a => bias W c i e₂ a (o₀, x)).prod) (W.J cf + a₀) =
      aux W c i e₂ (laL aS s).length fun gs => (((laL aS s).zip gs).map fun y => pr y.1 (W.J y.2.2)).prod *
        AuxiliaryFactorMean.crossD W (W.J cf + a₀) gs * W.placewiseMean i (gL W i r₁ a₁ aS s) (W.J cf + a₀ + TotalGroupData W gs))
    (hLimitLatticeCrossStatement : ∀ gs, OnL W c i gs →
      D a₀ (W.J cf) * AuxiliaryFactorMean.crossD W (W.J cf + a₀) gs = cross W ((0, cf) :: gs) * D a₀ (TotalGroupData W ((0, cf) :: gs)))
    (hΓ : ∀ α cf' o, W.Γs i α cf' o = 1) (hint : ∫ _o, (1 : ℂ) ∂W.μΩ i = 1) :
    D a₀ (W.J cf) * W.placewiseMean i (fun g => P ^ k * AuxiliaryFactorMean.lf W i a₁ g ^ r₁ *
        (AuxiliaryFactorMean.lf W i aS g - bias W c i e₂ aS (o₀, g)) ^ r₂) (W.J cf + a₀) =
      P ^ k * AuxiliaryFactorMean.term W c i e₂ a₀ (List.replicate r₁ a₁) (fun _ : Fin r₂ => aS) cf := by
  have hexp : (fun g => P ^ k * AuxiliaryFactorMean.lf W i a₁ g ^ r₁ * (AuxiliaryFactorMean.lf W i aS g - bias W c i e₂ aS (o₀, g)) ^ r₂) =
      ∑ s : Finset (Fin r₂), (P ^ k * (-1) ^ s.card) •
        (fun x => gL W i r₁ a₁ aS s x * ((laL aS s).map fun a => bias W c i e₂ a (o₀, x)).prod) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gL, loL, laL, map_const_sort, List.map_append,
      List.map_replicate, List.prod_append, List.prod_replicate, AuxiliaryFactorMean.lf]
    rw [binom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hexp, meanK_finset_sum_smul W i hlin _ _ _ (fun s _ => hmem s)]
  unfold AuxiliaryFactorMean.term
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hAux s, show (laL aS s).length = s.card by simp [laL]]
  have h2 : D a₀ (W.J cf) * aux W c i e₂ s.card (fun gs => (((laL aS s).zip gs).map fun y => pr y.1 (W.J y.2.2)).prod *
        AuxiliaryFactorMean.crossD W (W.J cf + a₀) gs * W.placewiseMean i (gL W i r₁ a₁ aS s) (W.J cf + a₀ + TotalGroupData W gs)) =
      aux W c i e₂ s.card (fun gs => integrandP W i a₀ ((s.sort).map fun _ : Fin r₂ => aS)
        (List.replicate r₁ a₁ ++ ((sᶜ).sort).map fun _ : Fin r₂ => aS) ((0, cf) :: gs)) := by
    rw [← aux_smul]
    refine aux_congr W c i e₂ _ fun gs hgs => ?_
    have hJ : a₀ + TotalGroupData W ((0, cf) :: gs) = W.J cf + a₀ + TotalGroupData W gs := by
      simp only [TotalGroupData, List.map_cons, List.sum_cons, sh_zero]; abel
    have hG : (∫ o, ((((0 : ℂ), cf) :: gs).map fun g => W.Γs i g.1 g.2 o).prod ∂W.μΩ i) = 1 := by
      simp only [hΓ, List.map_const', List.prod_replicate, one_pow]; exact hint
    simp only [integrandP, List.tail_cons]
    rw [hJ, hG]
    have hC := hLimitLatticeCrossStatement gs hgs
    have hg : gL W i r₁ a₁ aS s = fun x => ((List.replicate r₁ a₁ ++ ((sᶜ).sort).map fun _ : Fin r₂ => aS).map
        fun a => ∑' p, a p * W.x i p x).prod := rfl
    rw [hg]
    simp only [laL]
    linear_combination ((((s.sort).map fun _ : Fin r₂ => aS).zip gs).map fun y => pr y.1 (W.J y.2.2)).prod *
      W.placewiseMean i (fun x => ((List.replicate r₁ a₁ ++ ((sᶜ).sort).map fun _ : Fin r₂ => aS).map
        fun a => ∑' p, a p * W.x i p x).prod) (W.J cf + a₀ + TotalGroupData W gs) * hC
  linear_combination (P ^ k * (-1) ^ s.card) * h2

end ArtinGaloisProofs.LegInsertion
