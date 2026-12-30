import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChangeOfModel.CommonLift
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChangeOfModel.PointTransport
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.PowerMapFixedElements
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.PushforwardSupport
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

theorem norm_tsum_le_one {l : ℕ} [Fact l.Prime] {g : ℕ → ℂ_[l]} (h : ∀ n, ‖g n‖ ≤ 1) : ‖∑' n, g n‖ ≤ 1 := by
  by_cases hs : Summable g
  · have ht := hs.hasSum.tendsto_sum_nat
    refine le_of_tendsto' ht.norm (fun N => ?_)
    exact norm_sum_le_of_forall_le zero_le_one (fun i _ => h i)
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]; exact zero_le_one

theorem co_pointTransport {K : Type} [Field K] {c c' : K} (h : c = c') {p : Pt c} {x y : K} (hp : HasAffineCoordinates₂ p x y) :
    HasAffineCoordinates₂ (PointTransport₂ h p) x y := by
  subst h; exact hp

section CHSm
variable {l f' r r' : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} {ρ' : ℝ} {R' Ω κ F : Type} [NormedCommRing R']
  [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P' : HeightTwoPeriodRing k' ρ' f' R'} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K}

theorem sub_mem_nearOriginSubgroup_of_coords_near (hG1 : G1) (E' : El P' b a ε) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) {p q : Pt E'.la.1}
    {x₁ y₁ x₂ y₂ : ℂ_[l]} (hp : HasAffineCoordinates₂ p x₁ y₁) (hq : HasAffineCoordinates₂ q x₂ y₂) (hx1 : ‖x₁‖ ≤ 1) (hx : ‖x₁ - x₂‖ ≤ δ)
    (hy : ‖y₁ - y₂‖ ≤ δ) : p - q ∈ NearOriginSubgroup E'.la.1 δ := by
  obtain ⟨hla1, hla2, h2n⟩ := norm_la_and_sub_one_and_two_eq_one E'
  obtain ⟨-, -, -, -, -, hW, -⟩ := E'.ok
  have hι : E'.C.ι = (IntegerSubring₃ k').subtype := E'.V.md.1
  have hιla : E'.C.ι E'.la = E'.la.1 := by rw [hι]; rfl
  obtain ⟨-, hD⟩ := hG1 (IntegerSubring₃ k') ℂ_[l] E'.K E'.D E'.C E'.la hW inferInstance h2n (by rw [hιla]; exact hla1)
    (by rw [hιla]; exact hla2)
  rw [hιla] at hD
  exact (hD δ hδ p q x₁ y₁ x₂ y₂ hp hq hx1 hδ0).2 ⟨hx, hy⟩

theorem norm_eval_expansion_le_one (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {x : F} (hx : x ∈ M.V (X.w j).1) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    ‖C.ev (X.ex x) j z‖ ≤ 1 := by
  have hc := ((X.xp.2.2 x).2.2.2 j).1.1 hx
  apply norm_tsum_le_one
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hc n) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hz.le)

theorem exists_val_eq_ev_of_regular (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {x : F} (hreg : ∀ n < (0 : ℤ), C.co (X.ex x) j n = 0)
    {w : Ω} (hw : ‖b.j w‖ < 1) : ∃ c, Val (X.Q j w) x c ∧ b.j c = C.ev (X.ex x) j (b.j w) := by
  have : IsAlgClosed Ω := b.ok.1.1
  have hmem : x ∈ (X.Q j w).1 := ((X.xp.2.2 x).2.2.2 j).2.1.2 hreg _ (ov_Q_of_norm_lt_one X j w hw)
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex M.ff.1 (X.Q j w) hmem
  exact ⟨c, hc, (X.pt j w hw).2.2.1 x c hreg hc⟩
end CHSm

theorem norm_sub_le_max_padicComplex₂ {l : ℕ} [Fact l.Prime] (u v : ℂ_[l]) : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

theorem padicComplex_norm_add_le_max {l : ℕ} [Fact l.Prime] (u v : ℂ_[l]) : ‖u + v‖ ≤ max ‖u‖ ‖v‖ :=
  IsUltrametricDist.norm_add_le_max _ _

section CHSp
variable {l f f' r r' : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} {ρ ρ' : ℝ} {R R' Ω κ F : Type} [NormedCommRing R] [NormedCommRing R']
  [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {P' : HeightTwoPeriodRing k' ρ' f' R'} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {M M' : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {S' : Sv P' r'}

theorem pointTransport_sub_mem_Eb (hG1 : G1) (E : El P b a ε) (E' : El P' b a ε) (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ S'.C)
    {i : Fin M.n} {i' : Fin M'.n} {p : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {p' : Fin (r' + 1) → ℂ_[l] → Pt E'.la.1}
    {δ δ' : ℝ} {x y : F} (hδ : 0 ≤ δ ∧ δ < 1) (hδ' : 0 ≤ δ' ∧ δ' < 1)
    (hcl : ∀ j, (X.w j).1 = i → (∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) ∧ ∀ z, ‖z‖ < 1 →
        ∃ x' y', HasAffineCoordinates₂ (p j z) x' y' ∧ ‖x' - S.C.ev (X.ex x) j z‖ ≤ δ ∧ ‖y' - S.C.ev (X.ex y) j z‖ ≤ δ)
    (hcl' : ∀ j, (X'.w j).1 = i' → (∀ n < (0 : ℤ), S'.C.co (X'.ex x) j n = 0 ∧ S'.C.co (X'.ex y) j n = 0) ∧ ∀ z, ‖z‖ < 1 →
        ∃ x' y', HasAffineCoordinates₂ (p' j z) x' y' ∧ ‖x' - S'.C.ev (X'.ex x) j z‖ ≤ δ' ∧ ‖y' - S'.C.ev (X'.ex y) j z‖ ≤ δ')
    (hx : x ∈ M.V i) (j : Fin (r + 1)) (s' : Fin (r' + 1)) (hji : (X.w j).1 = i) (hs' : (X'.w s').1 = i')
    {w w₁ : Ω} (hw : ‖b.j w‖ < 1) (hw₁ : ‖b.j w₁‖ < 1) (hQ : X.Q j w = X'.Q s' w₁) :
    PointTransport₂ (supersingularLift_la_eq E E') (p j (b.j w)) - p' s' (b.j w₁) ∈ NearOriginSubgroup E'.la.1 (max δ δ') := by
  obtain ⟨hreg, hnear⟩ := hcl j hji
  obtain ⟨hreg', hnear'⟩ := hcl' s' hs'
  obtain ⟨cx, hvx, hjx⟩ := exists_val_eq_ev_of_regular X j (fun n hn => (hreg n hn).1) hw
  obtain ⟨cy, hvy, hjy⟩ := exists_val_eq_ev_of_regular X j (fun n hn => (hreg n hn).2) hw
  have hvx' : Val (X'.Q s' w₁) x cx := by rw [← hQ]; exact hvx
  have hvy' : Val (X'.Q s' w₁) y cy := by rw [← hQ]; exact hvy
  have hjx' := (X'.pt s' w₁ hw₁).2.2.1 x cx (fun n hn => (hreg' n hn).1) hvx'
  have hjy' := (X'.pt s' w₁ hw₁).2.2.1 y cy (fun n hn => (hreg' n hn).2) hvy'
  obtain ⟨x₁, y₁, hc₁, hx₁, hy₁⟩ := hnear (b.j w) hw
  obtain ⟨x₂, y₂, hc₂, hx₂, hy₂⟩ := hnear' (b.j w₁) hw₁
  have hev := norm_eval_expansion_le_one X j (by rw [hji]; exact hx) hw
  have h1 : ‖x₁‖ ≤ 1 := by
    have e : x₁ = (x₁ - S.C.ev (X.ex x) j (b.j w)) + S.C.ev (X.ex x) j (b.j w) := by ring
    rw [e]
    exact (padicComplex_norm_add_le_max _ _).trans (max_le (hx₁.trans hδ.2.le) hev)
  have hxx : ‖x₁ - x₂‖ ≤ max δ δ' := by
    have e : x₁ - x₂ = (x₁ - S.C.ev (X.ex x) j (b.j w)) - (x₂ - S'.C.ev (X'.ex x) s' (b.j w₁)) := by
      rw [← hjx, ← hjx']; ring
    rw [e]
    exact (norm_sub_le_max_padicComplex₂ _ _).trans (max_le_max hx₁ hx₂)
  have hyy : ‖y₁ - y₂‖ ≤ max δ δ' := by
    have e : y₁ - y₂ = (y₁ - S.C.ev (X.ex y) j (b.j w)) - (y₂ - S'.C.ev (X'.ex y) s' (b.j w₁)) := by
      rw [← hjy, ← hjy']; ring
    rw [e]
    exact (norm_sub_le_max_padicComplex₂ _ _).trans (max_le_max hy₁ hy₂)
  exact sub_mem_nearOriginSubgroup_of_coords_near hG1 E' (le_max_of_le_left hδ.1) (max_lt hδ.2 hδ'.2) (co_pointTransport _ hc₁) hc₂ h1 hxx hyy
end CHSp
end PadicSections.G.LocalCurveModels
