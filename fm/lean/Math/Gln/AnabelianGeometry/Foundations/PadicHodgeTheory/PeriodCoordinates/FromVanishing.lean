import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.IndependentColumns
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem period_coordinates_of_periodRelationTransfer (hBd : Bd) (hK : PeriodRelationTransfer) : H1 := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X ζ s V g w gV hSr hZt hTz hLV hfd hfr hgV hw hLi x hx
  have := hfd
  let v : Fin (g + 1) → (Fin (r + 1) × ℤ → ℂ_[l]) := fun j q => S.C.co (S.C.h (ζ (x j) - x j)) q.1 q.2
  have hv : LinearIndependent ℂ_[l] v := by
    let U : (Fin (r + 1) → ℤ → ℂ_[l]) →ₗ[ℂ_[l]] (Fin (r + 1) × ℤ → ℂ_[l]) :=
      { toFun := fun f q => f q.1 q.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hU : LinearMap.ker U = ⊥ := LinearMap.ker_eq_bot.2 fun f f' h => by
      funext j n; exact congrFun h (j, n)
    exact hx.map' U hU
  obtain ⟨q, hq⟩ := exists_linearIndependent_columns (g + 1) v hv
  have hneg : ∀ i, (q i).2 < 0 := by
    intro i
    by_contra hn'
    have hn := not_lt.1 hn'
    apply hq.ne_zero i
    funext j
    exact ((S.C.ft _).2.2.2.1 (splitting_h_h S.C _)).1 (q i).1 (q i).2 hn
  let p : Fin (g + 1) → PolarIndex r := fun i => ((q i).1, (-(q i).2 - 1).toNat)
  have hpo : ∀ j i, po (S.C.co (S.C.h (ζ (x j) - x j))) (p i) = v j (q i) := by
    intro j i
    have h1 : -(((-(q i).2 - 1).toNat : ℕ) + 1 : ℤ) = (q i).2 := by
      have := hneg i; rw [Int.toNat_of_nonneg (by omega)]; ring
    show S.C.co _ (q i).1 (-(((-(q i).2 - 1).toNat : ℕ) + 1 : ℤ)) = _
    rw [h1]
  let w' : Fin (g + 1) → V →+ R := fun i => (S.V.lg (p i)).comp V.subtype.toAddMonoidHom
  have hPe : ∀ i, P.IsPeriod₂ gV (w' i) := by
    intro i y
    have hpe := (S.V.pe (p i)).1 y.1
    refine ⟨hpe.1, fun c => hpe.2.1 c, fun σ hσ => ?_⟩
    show S.V.lg (p i) (gV σ y).1 = _
    rw [(hgV σ hσ).1 y]
    exact hpe.2.2 σ hσ
  have hθ : ∀ i y, P.θ (w' i y) = 0 := by
    intro i y
    show P.θ (S.V.lg (p i) y.1) = 0
    rw [((S.V.pe (p i)).2 y.1).2.1, hLV y.1 y.2, map_zero]
    rfl
  have hLi' : P.PeriodsIndependent w' := by
    intro c hc
    have hK' := hK l f r k ρ R Ω κ P b S F M τ X ζ s V hSr hZt hTz (g + 1) p c (fun y hy => hc ⟨y, hy⟩)
    have hcol : ∑ i, (c i : ℂ_[l]) • (fun j => v j (q i)) = 0 := funext fun j => by
      have := hK' (x j)
      simp only [hpo] at this
      simpa [Finset.sum_apply, smul_eq_mul] using this
    funext i
    exact Subtype.ext (Fintype.linearIndependent_iff.1 hq _ hcol i)
  have hbij : ∀ σ, IsIsometryFixingField k σ → Function.Bijective (gV σ) := by
    intro σ hσ
    have hdet := (hgV σ hσ).2
    have hchi : chi σ ≠ 0 := ((Units.isUnit _).map zc).ne_zero
    have hd0 : LinearMap.det (gV σ) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hdet
      exact pow_ne_zero g hchi hdet.symm
    exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd0))
  obtain ⟨-, hB⟩ := hBd l f k ρ R V (Fin (2 * g)) P gV w hbij hw hLi
  have h3 := (hB g (by rw [Fintype.card_fin, hfr]) fun σ hσ => (hgV σ hσ).2).2 (Fin (g + 1)) w'
    (fun i => ⟨hPe i, hθ i⟩) hLi'
  simp at h3
end PadicSections.G.LocalCurveModels
