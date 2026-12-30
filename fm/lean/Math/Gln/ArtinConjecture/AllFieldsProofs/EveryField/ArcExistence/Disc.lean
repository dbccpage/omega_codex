import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.PointRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.SpanIrreducibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem isDisc {S : D.K.Lev} {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))} (z : ParallelLocusPoint 𝔣 𝔫 𝔓) (hz : z.IsGen)
    (C : CompleteFieldOverPadicComplex p) (ι₀ : z.R →+* C⟦X⟧) (u : D.B.PrimesAboveP D.K.K) (hu : D.B.place u.emb ∈ D.V)
    (h0 : ∀ i, ctr ι₀ (z.sol.t i) = 0) (ht : ∀ i, ι₀ (z.sol.t i) ≠ 0)
    (hspan : ∀ a : Matrix (Fin D.N) (Fin D.N) C, a ∈ Submodule.span C (Set.range fun g => ((z.sol.x g).y).map (ctr ι₀)))
    (ord : IsOrd ((cpt ((z.rep !An.inP u).map ι₀) u).map PowerSeries.constantCoeff) D.h)
    (v2 : V2 ((cpt ((z.rep !An.inP u).map ι₀) u).map PowerSeries.constantCoeff) ⊤ (D.h 0 - D.h ⊤))
    (cst : ∃ J : Matrix _ _ C⟦X⟧, J.map PowerSeries.constantCoeff = 1 ∧
      ∀ g, J * cpt ((z.rep !An.inP u).map ι₀) u g = (cpt ((z.rep !An.inP u).map ι₀) u g).map (PowerSeries.C ·.constantCoeff) * J) :
    IsDisc u D.h ((z.rep !An.inP u).map ι₀) := by
  classical
  have hrep : ∀ g, ((z.rep !An.inP u).map ι₀) g =
      ArtinAllFields.Gal.toMat (ι₀ ∘ z.sol.t)
        ((cond (!An.inP u) (z.sol.x g⁻¹).yᵀ (z.sol.x g).y).map ι₀) := by
    intro g
    show (z.rep (!An.inP u) g).map ι₀ = _
    rw [rep_apply z hz.sol, toMat_map]
  refine ⟨?_, ?_, ?_, ?_, ord, v2, cst⟩
  · show 2 ≤ 2 * D.b + 1
    have := D.two_le
    omega
  · intro i j hij
    have hκ : (0 : ℤ) < D.κ := by exact_mod_cast D.κ_pos
    have hij' : (i : ℕ) < (j : ℕ) := hij
    simp only [Const.h]
    have : ((D.b : ℤ) - ((j : ℕ) : ℤ)) < (D.b : ℤ) - ((i : ℕ) : ℤ) := by omega
    exact mul_lt_mul_of_pos_left this hκ
  · intro g i k hki
    rw [hrep g]
    simp only [ArtinAllFields.Gal.toMat, Matrix.of_apply, map_mul]
    have hk : (k : ℕ) < 2 * D.b := by
      have := i.isLt
      have hN : D.N = 2 * D.b + 1 := rfl
      have : (k : ℕ) < (i : ℕ) := hki
      show (k : ℕ) < 2 * D.b
      omega
    have : PowerSeries.constantCoeff (ArtinAllFields.Gal.wt (ι₀ ∘ z.sol.t) i k) = 0 := by
      unfold ArtinAllFields.Gal.wt
      rw [map_prod]
      refine Finset.prod_eq_zero (i := ⟨k, hk⟩) (Finset.mem_univ _) ?_
      have hki' : (k : ℕ) < (i : ℕ) := hki
      rw [if_pos ⟨le_rfl, hki'⟩]
      exact h0 _
    rw [this, zero_mul]
  · have hY : ∀ a : ArtinAllFields.Gal.Mat (2 * D.b) C, a ∈ Submodule.span C (Set.range fun g : D.K.G =>
        ((cond (!An.inP u) (z.sol.x g⁻¹).yᵀ (z.sol.x g).y).map ι₀).map PowerSeries.constantCoeff) := by
      cases (!An.inP u)
      · intro a
        have hr0 : (Set.range fun g : D.K.G => (((z.sol.x g).y).map ι₀).map PowerSeries.constantCoeff) =
            Set.range fun g : D.K.G => ((z.sol.x g).y).map (ctr ι₀) := by
          congr 1
        simp only [cond_false]
        rw [hr0]
        exact hspan a
      · intro a
        have ht' := span_transpose (fun g : D.K.G => ((z.sol.x g).y).map (ctr ι₀)) hspan a
        have hr : (Set.range fun g : D.K.G => (((z.sol.x g⁻¹).yᵀ).map ι₀).map PowerSeries.constantCoeff) =
            Set.range fun g : D.K.G => (((z.sol.x g).y).map (ctr ι₀))ᵀ := by
          rw [← inv_surjective.range_comp]
          congr 1
          funext g
          simp [Matrix.map_map, Matrix.transpose_map]
        simpa only [cond_true, hr] using ht'
    obtain ⟨e, he⟩ := irr_of_span (ι₀ ∘ z.sol.t) (fun j => ht j) _ hY
    refine ⟨e, fun a => ?_⟩
    have hr : Set.range ⇑((z.rep !An.inP u).map ι₀) = Set.range fun g : D.K.G =>
        ArtinAllFields.Gal.toMat (ι₀ ∘ z.sol.t) ((cond (!An.inP u) (z.sol.x g⁻¹).yᵀ (z.sol.x g).y).map ι₀) := by
      congr 1
      funext g
      exact hrep g
    rw [hr]
    exact he a

end ArtinAllFieldsProofs.ArcExistence
