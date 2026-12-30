import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.LaplaceSumAlternating
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

def laplaceSumAlternating {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {h : ℕ} (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) (v : Fin (2 * h) → M)
    (b : Matrix (Fin (2 * h)) (Fin h) A) : A :=
  ∑ I : {I : Finset (Fin (2 * h)) // I.card = h},
    (lapSign I.1 : A) * (b.submatrix (I.1.orderEmbOfFin I.2) id).det * L fun i => v (I.1ᶜ.orderEmbOfFin (card_compl_half I) i.1)

theorem laplaceSumAlternating_change_coordinates {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {h : ℕ} (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) (v : Fin (2 * h) → M)
    (b : Matrix (Fin (2 * h)) (Fin h) A) (P : Matrix (Fin (2 * h)) (Fin (2 * h)) A) :
    laplaceSumAlternating L (fun i => ∑ l, P i l • v l) (P * b) = P.det * laplaceSumAlternating L v b := by
  have E : ∀ (v' : Fin (2 * h) → M) (b' : Matrix (Fin (2 * h)) (Fin h) A),
      laplaceSumAlternating L v' b' = lapAlt L (fun i => (b' i, v' i)) := by
    intro v' b'
    rw [lapAlt_apply, lapMulti_apply]
    unfold laplaceSumAlternating
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [lapBlock_apply, lapL'_apply, mul_assoc]
    rfl
  have hrows : (fun i => ((P * b) i, ∑ l, P i l • v l)) = fun i => ∑ l, P i l • (b l, v l) := by
    funext i
    refine Prod.ext ?_ ?_
    · funext k
      simp [Matrix.mul_apply, Prod.fst_sum, Finset.sum_apply]
    · simp [Prod.snd_sum]
  rw [E, E, hrows, alt_change]

theorem laplaceSumAlternating_of_vanishing_rows {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {h : ℕ} (L : M [⋀^(Fin h × Unit)]→ₗ[A] A) (v : Fin (2 * h) → M)
    (b : Matrix (Fin (2 * h)) (Fin h) A) (R : {I : Finset (Fin (2 * h)) // I.card = h}) (hb : ∀ i ∉ R.1, ∀ k, b i k = 0) :
    laplaceSumAlternating L v b = (lapSign R.1 : A) * (b.submatrix (R.1.orderEmbOfFin R.2) id).det * L fun i => v (R.1ᶜ.orderEmbOfFin (card_compl_half R) i.1) := by
  unfold laplaceSumAlternating
  rw [Finset.sum_eq_single R]
  · intro I _ hIR
    have hsub : ¬ I.1 ⊆ R.1 := fun hs =>
      hIR (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [I.2, R.2])))
    obtain ⟨i, hiI, hiR⟩ := Finset.not_subset.1 hsub
    have hr : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hiI
    obtain ⟨k, hk⟩ := hr
    have hz : (b.submatrix (I.1.orderEmbOfFin I.2) id).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k (fun l => by rw [Matrix.submatrix_apply, hk]; exact hb i hiR l)
    rw [hz, mul_zero, zero_mul]
  · intro hR
    exact absurd (Finset.mem_univ R) hR

end ArtinAllFieldsProofs.RankOneLaplace
