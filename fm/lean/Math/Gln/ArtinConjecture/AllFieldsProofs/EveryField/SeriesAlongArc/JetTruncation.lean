import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}

theorem jet_comm_truncation (γ : Path 𝒯 t C m) (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A) (φ : ℕ → Chars 𝒯.G C → C) (hol : ∀ k, HolOn (𝒯.hyp t C m) (φ k))
    (Φ : PowerSeries (PowerSeries C) →+* PowerSeries A) (hΦ : ∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) :
    γ.jet (fun χ => q (PowerSeries.mk fun k => φ k χ)) = Φ (PowerSeries.mk fun k => γ.jet (φ k)) := by
  have hc : ∀ Q : Polynomial C, q (Q : C⟦X⟧) = Polynomial.aeval (q PowerSeries.X) Q := fun Q => by
    have h : q.comp (Polynomial.coeToPowerSeries.algHom C) = Polynomial.aeval (q PowerSeries.X) :=
      Polynomial.algHom_ext (by simp)
    simpa using DFunLike.congr_fun h Q
  obtain ⟨K, hK⟩ : ∃ K : ℕ, q PowerSeries.X ^ K = 0 := by
    obtain ⟨P, hP, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := C) (q PowerSeries.X)
    have hne : (P : C⟦X⟧) ≠ 0 := by simpa using hP
    refine ⟨(P : C⟦X⟧).order.toNat, ((PowerSeries.isUnit_divided_by_X_pow_order hne).map q).mul_left_eq_zero.1 ?_⟩
    rw [← map_pow, ← map_mul, PowerSeries.X_pow_order_mul_divXPowOrder, hc, hq]
  have hev : ∀ a : ℕ → C, q (PowerSeries.mk a) = ∑ k ∈ Finset.range K, a k • q PowerSeries.X ^ k := by
    intro a
    conv_lhs => rw [PowerSeries.eq_X_pow_mul_shift_add_trunc K (PowerSeries.mk a)]
    rw [map_add, map_mul, map_pow, hK, zero_mul, zero_add, hc, Polynomial.aeval_def,
      PowerSeries.eval₂_trunc_eq_sum_range]
    simp [Algebra.smul_def]
  apply γ.jet_eq
  have hsum := (Filter.eventually_all_finset (Finset.range K)).2 fun k _ => γ.hasSum_jet (hol k)
  filter_upwards [hsum] with x hx
  simp only [hΦ, PowerSeries.coeff_mk, hev, Finset.smul_sum, smul_smul]
  exact hasSum_sum fun k hk => by
    simpa [smul_eq_mul] using (hx k hk).smul_const (q PowerSeries.X ^ k)

end ArtinAllFieldsProofs.PowerSeriesAlongArc
