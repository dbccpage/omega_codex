import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Zeros
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.Holomorphy
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.Boundedness
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.Overconvergence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.Value
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.OverconvergentProductPreliminaries
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.HeckeFunctionApproximation
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakSum
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}

variable {θ : E.𝔸 Λ} {z ϖ : Kˣ} {ω a : Λ} {n q : ℕ} {χ : Chars G C} {m : Emb p K → ℤ}

theorem isOver_of_mul (hn : n ≠ 0) (h : (n * θ).IsOver) : θ.IsOver := by
  obtain ⟨y, hy, e⟩ := Bdry.IsOver.exists_sum h (fun _ : Unit => (n : Iwasawa Λ G)) (by
    refine Ideal.mul_mem_right _ _ ?_
    rw [← map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ))]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨(), rfl⟩))
  simp only [Finset.univ_unique, Finset.sum_singleton, map_natCast] at e
  have reg : IsSMulRegular Λ (n : Λ) := fun a b hab => nsmul_right_injective hn (by simpa [nsmul_eq_mul] using hab)
  have : y default = θ := (IsSMulRegular.of_flat (S := E.𝔸 Λ) reg) (by
    simp only [map_natCast, smul_eq_mul]; rw [e, mul_comm])
  exact this ▸ hy default

theorem Cont.of_mul {ω} {f : Chars G C → A} (hι : IsPoint ι) (hn : n ≠ 0) (h : Cont 𝔈 S s b ι l c ω (n * θ) f) : Cont 𝔈 S s b ι l c ω θ ((n : C)⁻¹ • f) := by
  have e : (n : E.𝔸 Λ) * (l * θ) = l * (n * θ) := mul_left_comm ..
  have hθ : (l * θ).IsOver := isOver_of_mul hn (e ▸ h.isOver)
  let _ : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun k => by
    rw [← map_natCast (algebraMap ℂ_[p] C), norm_algebraMap']
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] k
  refine ⟨fun m hm U hU hA => ((Chars.Approx.const ((n : C)⁻¹)).smul hA (h.hol m hm U hU hA)), fun m hm r hr => ?_, hθ, ?_⟩
  · obtain ⟨M, hM⟩ := h.bdd m hm r hr
    refine ⟨‖(n : C)⁻¹‖ * M, fun χ hχ => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM χ hχ) (norm_nonneg _)
  · have hnO : (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) n).IsOver := Bdry.isOver_algebraMap _
    have hv : ∀ᶠ χ in E.near C, E.val ι (l * (n * θ)) χ = (n : A) * E.val ι (l * θ) χ := by
      filter_upwards [E.val_mul (C := C) hι hnO hθ, E.val_algebraMap (C := C) hι] with χ h1 h2
      rw [← e, ← map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)), h1, h2, ← hι.evHom_apply, map_natCast]
    have hC : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
    filter_upwards [h.value, (hv.prod_inr (Vec.far 𝔈 K)).filter_mono (inf_le_left.trans inf_le_left)] with y h1 h2
    rw [Pi.smul_apply, h1, h2, inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 hn), Algebra.smul_def, map_natCast]
    ring

variable (hρ : P.IsSub ρ)
include hρ

theorem HasBdry.weakSum_of_hasBoundary (h : HasBdry F P ρ S Z θ) : HasAdicSumModPowers (fun α => mu F P.s S Λ (fun x => algebraMap _ _ (poleMeasure Z α (P.hk ρ 1 x))) α) θ :=
  ThetaMeasures.MeasureCoefficientBound.WeakSum.weakSum_mu_poleMeasure_of_hasBdry hρ (ThetaMeasures.MeasureCoefficientBound.exists_compactSupport_approx_heckeFunction hρ) h

variable (hι : IsPointWithWeightVariable K ι)
include hι

theorem HasBdry.cont (h : HasBdry F P ρ S Z θ) (hz : (z : K) = p) (hω : Eig F P ρ S Z (P.ctr ρ z) 1 ω) (sc : IsScal C F S P.s b ι l c (P.hiIn Λ))
    (hb : P.big ≤ b) : Cont 𝔈 S P.s b ι l c (ω • Iwasawa.of Λ (S.π z ^ N)) θ (thetaU (C := C) S ι P ρ Z) :=
  ⟨ThetaMeasures.MeasureCoefficientBound.cont_hol hρ hι h hz hω sc hb, ThetaMeasures.MeasureCoefficientBound.cont_bdd hρ hι h hz hω sc hb,
    ThetaMeasures.MeasureCoefficientBound.cont_isOver hρ hι h hz hω sc hb (HasBdry.weakSum_of_hasBoundary hρ h) (fun _ _ hn hx => isOver_of_mul hn hx), ThetaMeasures.MeasureCoefficientBound.cont_value hρ hι h hz hω (HasBdry.weakSum_of_hasBoundary hρ h) (fun _ _ hn hx => isOver_of_mul hn hx) sc hb⟩

end ArtinAllFields.EF.An
