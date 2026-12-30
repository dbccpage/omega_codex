import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.NormOne
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV4
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {N : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {r : ℕ} {S : Sv P r} (X : ModelInDiscsAtInfinity N τ S.C)
theorem discPoint_inj (hM2 : M2) {j j' : Fin (r + 1)} {w w' : Ω} (hw : ‖b.j w‖ < 1) (hw' : ‖b.j w'‖ < 1)
    (h : X.Q j w = X.Q j' w') : j = j' ∧ w = w' := by
  have h1 := ((X.pt j w hw).1 (X.Q j w)).1 rfl
  have h2 := ((X.pt j' w' hw').1 (X.Q j w)).1 h
  have hSm : N.SameChartValues (X.w j) (X.w j') := ((((hM2 l Ω κ F b N).2.2 (X.w j)).2.1 _ _ h1.1)).1 h2.1
  have hGd := (X.pl.2.2.2.2 j).1
  have hj : j = j' := X.pl.2.2.1 (hGd.1 _ hSm).symm
  subst hj
  exact ⟨rfl, place_value_unique₄ h1.2 h2.2⟩
def IsPlaceOfDisc (j : Fin (r + 1)) (Q : HPlace Ω F) : Prop := ∃ w : Ω, ‖b.j w‖ < 1 ∧ Q = X.Q j w
def discCoordinate (Q : HPlace Ω F) : Fin (r + 1) × Ω :=
  if h : ∃ jw : Fin (r + 1) × Ω, ‖b.j jw.2‖ < 1 ∧ Q = X.Q jw.1 jw.2 then h.choose else (0, 0)
theorem discCoordinate_norm (Q : HPlace Ω F) : ‖b.j (discCoordinate X Q).2‖ < 1 := by
  unfold discCoordinate
  split_ifs with h
  · exact h.choose_spec.1
  · simp
theorem discCoordinate_Q {Q : HPlace Ω F} {j : Fin (r + 1)} (hQ : IsPlaceOfDisc X j Q) :
    X.Q (discCoordinate X Q).1 (discCoordinate X Q).2 = Q := by
  obtain ⟨w, hw, rfl⟩ := hQ
  have h : ∃ jw : Fin (r + 1) × Ω, ‖b.j jw.2‖ < 1 ∧ X.Q j w = X.Q jw.1 jw.2 := ⟨(j, w), hw, rfl⟩
  unfold discCoordinate
  rw [dif_pos h]
  exact h.choose_spec.2.symm
theorem discCoordinate_spec (hM2 : M2) {j : Fin (r + 1)} {w : Ω} (hw : ‖b.j w‖ < 1) : discCoordinate X (X.Q j w) = (j, w) := by
  have hc := discCoordinate_Q X (Q := X.Q j w) ⟨w, hw, rfl⟩
  obtain ⟨h1, h2⟩ := discPoint_inj X hM2 (discCoordinate_norm X _) hw hc
  exact Prod.ext h1 h2
theorem isPlaceOfDisc_iff (hM2 : M2) {Q : HPlace Ω F} {j j' : Fin (r + 1)} (hQ : IsPlaceOfDisc X j Q) :
    IsPlaceOfDisc X j' Q ↔ (discCoordinate X Q).1 = j' := by
  obtain ⟨w, hw, rfl⟩ := hQ
  rw [discCoordinate_spec X hM2 hw]
  constructor
  · rintro ⟨w', hw', e⟩; exact (discPoint_inj X hM2 hw hw' e).1
  · rintro rfl; exact ⟨w, hw, rfl⟩
def discPlacePoint (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (Q : HPlace Ω F) : Pt E.la.1 :=
  p (discCoordinate X Q).1 (b.j (discCoordinate X Q).2) - p (discCoordinate X Q).1 0
def divisorEval {A : Type} [AddCommGroup A] (ψ : HPlace Ω F → A) (D : HDiv Ω F) : A := D.sum fun Q n => n • ψ Q
def discDegree (j : Fin (r + 1)) (D : HDiv Ω F) : ℤ := D.sum fun Q n => if IsPlaceOfDisc X j Q then n else 0
def supportedOnDiscs (D : HDiv Ω F) : Prop := ∀ Q ∈ D.support, ∃ j, IsPlaceOfDisc X j Q
theorem sum_smul_single_discCentre_eq_zero (hM2 : M2) (D : HDiv Ω F) (hD : supportedOnDiscs X D) (hdeg : ∀ j, discDegree X j D = 0) :
    (∑ Q ∈ D.support, D Q • Finsupp.single (X.Q (discCoordinate X Q).1 0) (1 : ℤ)) = 0 := by
  ext V
  simp only [Finsupp.smul_single_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  by_cases hV : ∃ j, V = X.Q j 0
  · obtain ⟨j, rfl⟩ := hV
    have h0 : ‖b.j (0 : Ω)‖ < 1 := by simp
    have e : ∀ Q ∈ D.support, (X.Q (discCoordinate X Q).1 0 = X.Q j 0 ↔ IsPlaceOfDisc X j Q) := by
      intro Q hQ
      obtain ⟨j₀, hj₀⟩ := hD Q hQ
      rw [isPlaceOfDisc_iff X hM2 hj₀]
      exact ⟨fun h => (discPoint_inj X hM2 h0 h0 h).1, fun h => by rw [h]⟩
    rw [Finset.sum_congr rfl fun Q hQ => by rw [if_congr (e Q hQ) rfl rfl]]
    have := hdeg j
    unfold discDegree Finsupp.sum at this
    exact this
  · refine Finset.sum_eq_zero fun Q _ => ?_
    rw [if_neg]
    intro h; exact hV ⟨_, h.symm⟩
theorem exists_discPairSum_eq_divisorEval (hM2 : M2) (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (D : HDiv Ω F) (hD : supportedOnDiscs X D)
    (hdeg : ∀ j, discDegree X j D = 0) : ∃ s : Fin (r + 1) × Ω →₀ ℤ, (∀ q ∈ s.support, ‖b.j q.2‖ < 1) ∧
      (QuotientAddGroup.mk D : Pic Ω F) = discClassSum X s ∧
      (s.sum fun q m => m • (p q.1 (b.j q.2) - p q.1 0)) = divisorEval (discPlacePoint X p) D := by
  refine ⟨D.sum fun Q n => Finsupp.single (discCoordinate X Q) n, fun q hq => ?_, ?_, ?_⟩
  · obtain ⟨Q, -, hQ⟩ : ∃ Q ∈ D.support, q ∈ (Finsupp.single (discCoordinate X Q) (D Q)).support := by
      simpa using Finsupp.support_finsetSum hq
    have := Finsupp.support_single_subset hQ
    rw [Finset.mem_singleton] at this
    rw [this]; exact discCoordinate_norm X Q
  · have key := Finsupp.sum_sum_index (f := D) (g := fun Q n => Finsupp.single (discCoordinate X Q) n)
      (h := fun q m => m • df (X.Q q.1 q.2) (X.Q q.1 0)) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    rw [discClassSum, key]
    have e : ∀ Q ∈ D.support, ((Finsupp.single (discCoordinate X Q) (D Q)).sum fun q m => m • df (X.Q q.1 q.2) (X.Q q.1 0)) =
        D Q • df Q (X.Q (discCoordinate X Q).1 0) := by
      intro Q hQ
      rw [Finsupp.sum_single_index (by simp)]
      obtain ⟨j, hj⟩ := hD Q hQ
      rw [discCoordinate_Q X hj]
    rw [Finsupp.sum, Finset.sum_congr rfl e]
    have hm : ∀ x : HDiv Ω F, (QuotientAddGroup.mk x : Pic Ω F) = QuotientAddGroup.mk' _ x := fun _ => rfl
    unfold df
    simp only [hm, ← map_zsmul, ← map_sum]
    congr 1
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sum_smul_single_discCentre_eq_zero X hM2 D hD hdeg, sub_zero]
    simp_rw [Finsupp.smul_single_one]
    exact D.sum_single.symm
  · have key := Finsupp.sum_sum_index (f := D) (g := fun Q n => Finsupp.single (discCoordinate X Q) n)
      (h := fun q m => m • (p q.1 (b.j q.2) - p q.1 0)) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    rw [key]
    unfold divisorEval discPlacePoint
    refine Finsupp.sum_congr fun Q _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
theorem gamma_at_sub_divisorEval_mem_eb (hM2 : M2) {p : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {J : CoverHom E S} (hR : IsReadOnPointsBy E S p J)
    {y₁ : ℕ → Pic Ω F} {z : S.Z} (hz : X.PicardSequenceMapsTo y₁ z) :
    ∃ δ < (1 : ℝ), ∀ n (D : HDiv Ω F), supportedOnDiscs X D → (∀ j, discDegree X j D = 0) → y₁ n = QuotientAddGroup.mk D →
      E.γ (E.toSv.at (J z) n) - divisorEval (discPlacePoint X p) D ∈ NearOriginSubgroup E.la.1 δ := by
  obtain ⟨δ, hδ, hR⟩ := hR
  refine ⟨δ, hδ, fun n D hD hdeg hy => ?_⟩
  obtain ⟨s, hs, hmk, hsum⟩ := exists_discPairSum_eq_divisorEval X hM2 p D hD hdeg
  obtain ⟨hmem, hat⟩ := hz n
  have hsm : ∀ q ∈ (s.mapDomain fun q => (q.1, b.j q.2)).support, ‖q.2‖ < 1 := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
    exact hs q' hq'
  have h0 : S.at z n - S.dv (s.mapDomain fun q => (q.1, b.j q.2)) ∈ S.C.toCe.G ρ := by
    have e : X.io ⟨y₁ n, hmem⟩ = X.io ⟨discClassSum X s, discClassSum_mem X s hs⟩ := by
      congr 1; exact Subtype.ext (hy.trans hmk)
    rw [hat, e, io_discClassSum_eq_dv X s hs, sub_self]; exact zero_mem _
  have h1 := hR z n _ hsm h0
  have key := Finsupp.sum_mapDomain_index (f := fun q : Fin (r + 1) × Ω => (q.1, b.j q.2)) (s := s)
    (h := fun q m => m • (p q.1 q.2 - p q.1 0)) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  erw [key] at h1
  rw [← hsum]; exact h1
end PXsV4
end PadicSections.G.LocalCurveModels
