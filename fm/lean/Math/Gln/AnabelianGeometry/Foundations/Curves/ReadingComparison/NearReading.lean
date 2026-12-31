import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.PushforwardSupport
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section ImageReadings
variable {l : ℕ} [Fact l.Prime]
theorem point_cast_add {a₁ a₂ : ℂ_[l]} (h : a₁ = a₂) (P Q : Pt a₁) : (h ▸ (P + Q) : Pt a₂) = h ▸ P + h ▸ Q := by
  subst h; rfl
theorem point_cast_zero {a₁ a₂ : ℂ_[l]} (h : a₁ = a₂) : (h ▸ (0 : Pt a₁) : Pt a₂) = 0 := by subst h; rfl
theorem co_point_cast_iff {a₁ a₂ : ℂ_[l]} (h : a₁ = a₂) (P : Pt a₁) (x y : ℂ_[l]) : HasAffineCoordinates₂ (h ▸ P : Pt a₂) x y ↔ HasAffineCoordinates₂ P x y := by
  subst h; rfl
def pointCastParamHom {a₁ a₂ : ℂ_[l]} (h : a₁ = a₂) : Pt a₁ →+ Pt a₂ where
  toFun P := h ▸ P
  map_zero' := point_cast_zero h
  map_add' := point_cast_add h
theorem pointCastParamHom_apply {a₁ a₂ : ℂ_[l]} (h : a₁ = a₂) (P : Pt a₁) : pointCastParamHom h P = h ▸ P := rfl
theorem padicComplex_norm_sub_le_max (A B C : ℂ_[l]) : ‖A - C‖ ≤ max ‖A - B‖ ‖B - C‖ := by
  have := IsUltrametricDist.norm_add_le_max (A - B) (B - C)
  rwa [sub_add_sub_cancel] at this
variable {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {N : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {r : ℕ} {S : Sv P r}
def imageReading (X : ModelInDiscsAtInfinity N τ S.C) (pJ : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (i' : Fin N.n) (Pc : Pt E.la.1)
    (V : HPlace Ω F) : Pt E.la.1 :=
  if (X.w (discCoordinate X V).1).1 = i' then pJ (discCoordinate X V).1 (b.j (discCoordinate X V).2) else Pc
theorem imageReading_psi (hM2 : M2) (X : ModelInDiscsAtInfinity N τ S.C) {i' : Fin N.n} {uJ : PtL a (N.Fb i')}
    {pJ : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {δJ : ℝ} (hNr : LiftsPointOnDiscs X E i' uJ pJ δJ) (Pc : Pt E.la.1) (D : HDiv Ω F)
    (hD : supportedOnDiscs X D) (hdeg : ∀ j, discDegree X j D = 0) :
    divisorEval (imageReading X pJ i' Pc) D = divisorEval (discPlacePoint X pJ) D := by
  have e : imageReading X pJ i' Pc = fun V => discPlacePoint X pJ V +
      (fun jj => if (X.w jj).1 = i' then pJ jj 0 else Pc) (discCoordinate X V).1 := by
    funext V
    show imageReading X pJ i' Pc V = discPlacePoint X pJ V + (if (X.w (discCoordinate X V).1).1 = i' then pJ (discCoordinate X V).1 0 else Pc)
    unfold imageReading discPlacePoint
    by_cases h : (X.w (discCoordinate X V).1).1 = i'
    · rw [if_pos h, if_pos h]; abel
    · rw [if_neg h, if_neg h, eq_zero_of_nr_of_part_ne hNr _ h]; simp
  rw [e, divisorEval_add_fun]
  have h0 := divisorEval_idx X hM2 (fun jj => if (X.w jj).1 = i' then pJ jj 0 else Pc) D hD hdeg
  beta_reduce at h0 ⊢
  rw [h0, add_zero]
theorem near_reading_of_near_values (hL1 : L1) (X : ModelInDiscsAtInfinity N τ S.C) (hE : LegendreBallCoordinates.EbC E.la.1) {x y : F}
    (hnp : ∀ j, ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) {i' : Fin N.n}
    {pJ : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {δJ : ℝ}
    (hap : ∀ j, (X.w j).1 = i' → ∀ z : ℂ_[l], ‖z‖ < 1 → ∃ x₂ y₂, HasAffineCoordinates₂ (pJ j z) x₂ y₂ ∧
      ‖x₂ - S.C.ev (X.ex x) j z‖ ≤ δJ ∧ ‖y₂ - S.C.ev (X.ex y) j z‖ ≤ δJ)
    {cx cy : b.O} {Pc : Pt E.la.1} {Yc : ℂ_[l]} (hPc : HasAffineCoordinates₂ Pc (b.j cx) Yc) {Δ δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 1)
    (hδΔ : δ ≤ Δ) (hδJΔ : δJ ≤ Δ) (hYc : ‖Yc - b.j cy‖ ≤ Δ)
    (hsm : ∀ j, (X.w j).1 ≠ i' → ∀ n, ‖S.C.co (X.ex (x - algebraMap Ω F cx)) j n‖ ≤ Δ ∧
      ‖S.C.co (X.ex (y - algebraMap Ω F cy)) j n‖ ≤ Δ)
    (j : Fin (r + 1)) (w : Ω) (hw : ‖b.j w‖ < 1) (c1 c2 : b.O) (X1 Y1 : ℂ_[l]) (P1 : Pt E.la.1)
    (hv1 : Val (X.Q j w) x c1) (hv2 : Val (X.Q j w) y c2) (hco : HasAffineCoordinates₂ P1 X1 Y1) (hd1 : ‖X1 - b.j c1‖ ≤ δ)
    (hd2 : ‖Y1 - b.j c2‖ ≤ δ) (hM2 : M2) : P1 - imageReading X pJ i' Pc (X.Q j w) ∈ NearOriginSubgroup E.la.1 Δ := by
  have e1 : b.j c1 = S.C.ev (X.ex x) j (b.j w) := (X.pt j w hw).2.2.1 x c1 (fun n hn => (hnp j n hn).1) hv1
  have e2 : b.j c2 = S.C.ev (X.ex y) j (b.j w) := (X.pt j w hw).2.2.1 y c2 (fun n hn => (hnp j n hn).2) hv2
  have hcr : discCoordinate X (X.Q j w) = (j, w) := discCoordinate_spec X hM2 hw
  have hn1 : ‖b.j (c1 : Ω)‖ ≤ 1 := (b.ok.2.2.1 _).1 c1.2
  unfold imageReading
  rw [hcr]
  by_cases hp : (X.w j).1 = i'
  · rw [if_pos hp]
    obtain ⟨X2, Y2, hco2, hd3, hd4⟩ := hap j hp (b.j w) hw
    refine sub_mem_eb_of_coords_near hE hco hco2 (u := b.j c1) (v := b.j c2) hn1 (hd1.trans hδΔ) ?_ (hd2.trans hδΔ) ?_ hΔ0 hΔ
    · rw [e1]; exact hd3.trans hδJΔ
    · rw [e2]; exact hd4.trans hδJΔ
  · rw [if_neg hp]
    have hev : ∀ (t : F) (ct : b.O), (∀ n < (0 : ℤ), S.C.co (X.ex t) j n = 0) →
        S.C.ev (X.ex (t - algebraMap Ω F ct)) j (b.j w) = S.C.ev (X.ex t) j (b.j w) - b.j ct := by
      intro t ct ht
      have htA : X.ex t ∈ noPolarPartSubring S.C.toLr j := ht
      have hcA := noPolarPartSubring_c S.C.toLr j (b.j ct)
      have e := congrArg (discEvalRingHom S.C.toLr j hL1 hw)
        (show (⟨_, sub_mem htA hcA⟩ : noPolarPartSubring S.C.toLr j) = ⟨_, htA⟩ - ⟨_, hcA⟩ from rfl)
      rw [map_sub] at e
      simp only [discEvalRingHom_apply] at e
      rw [laurentEval_const] at e
      rw [map_sub, X.xp.1]; exact e
    have ex1 : ‖b.j c1 - b.j cx‖ ≤ Δ := by
      rw [e1, ← hev x cx (fun n hn => (hnp j n hn).1)]
      exact norm_discEval_le_of_coeff_le S.C.toLr j _ hw hΔ0 (fun n => (hsm j hp n).1)
    have ey1 : ‖b.j c2 - b.j cy‖ ≤ Δ := by
      rw [e2, ← hev y cy (fun n hn => (hnp j n hn).2)]
      exact norm_discEval_le_of_coeff_le S.C.toLr j _ hw hΔ0 (fun n => (hsm j hp n).2)
    refine sub_mem_eb_of_coords_near hE hco hPc (u := b.j cx) (v := b.j cy) ((b.ok.2.2.1 _).1 cx.2) ?_ (by simpa using hΔ0) ?_ hYc hΔ0 hΔ
    · exact (padicComplex_norm_sub_le_max _ _ _).trans (max_le (hd1.trans hδΔ) ex1)
    · exact (padicComplex_norm_sub_le_max _ _ _).trans (max_le (hd2.trans hδΔ) ey1)
end ImageReadings
end PadicSections.G.LocalCurveModels
