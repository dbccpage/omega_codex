import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.DiscPairDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.NearbyPoints
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.EqualityCriterion
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV8
theorem exists_lt_one_ge_of_fintype_lt_one {α : Type} [Fintype α] (g : α → ℝ) (c : ℝ) (hc : c < 1) (hg : ∀ x, g x < 1) :
    ∃ Δ < (1 : ℝ), c ≤ Δ ∧ ∀ x, g x ≤ Δ := by
  by_cases h : (Finset.univ : Finset α).Nonempty
  · refine ⟨max c (Finset.univ.sup' h g), max_lt hc ((Finset.sup'_lt_iff h).2 fun x _ => hg x), le_max_left _ _,
      fun x => le_max_of_le_right (Finset.le_sup' g (Finset.mem_univ x))⟩
  · refine ⟨c, hc, le_rfl, fun x => absurd ⟨x, Finset.mem_univ x⟩ h⟩
theorem divisorEval_add_fun {Ω L A : Type} [Field Ω] [Field L] [Algebra Ω L] [AddCommGroup A] (ψ₁ ψ₂ : HPlace Ω L → A)
    (D : HDiv Ω L) : divisorEval (fun Q => ψ₁ Q + ψ₂ Q) D = divisorEval ψ₁ D + divisorEval ψ₂ D := by
  unfold divisorEval; simp only [smul_add, Finsupp.sum_add]
variable {l : ℕ} [Fact l.Prime]
theorem sub_mem_eb_of_coords_near {la : ℂ_[l]} (hE : LegendreBallCoordinates.EbC la) {p₁ p₂ : Pt la} {X₁ Y₁ X₂ Y₂ u v : ℂ_[l]} {Δ : ℝ}
    (h1 : HasAffineCoordinates₂ p₁ X₁ Y₁) (h2 : HasAffineCoordinates₂ p₂ X₂ Y₂) (hu : ‖u‖ ≤ 1) (d1 : ‖X₁ - u‖ ≤ Δ) (d2 : ‖X₂ - u‖ ≤ Δ)
    (e1 : ‖Y₁ - v‖ ≤ Δ) (e2 : ‖Y₂ - v‖ ≤ Δ) (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 1) : p₁ - p₂ ∈ NearOriginSubgroup la Δ := by
  have hX : ‖X₁‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (X₁ - u) u
    rw [sub_add_cancel] at this
    exact this.trans (max_le (d1.trans hΔ.le) hu)
  refine (hE Δ hΔ p₁ p₂ X₁ Y₁ X₂ Y₂ h1 h2 hX hΔ0).2 ⟨?_, ?_⟩
  · have := IsUltrametricDist.norm_add_le_max (X₁ - u) (u - X₂)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le d1 (by rw [norm_sub_rev]; exact d2))
  · have := IsUltrametricDist.norm_add_le_max (Y₁ - v) (v - Y₂)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le e1 (by rw [norm_sub_rev]; exact e2))
variable {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R]
  {P : HeightTwoPeriodRing k ρ f R} {a : κ} {ε : ℤˣ}
theorem gamma_map_sum (E : El P b a ε) {ι : Type} (s : Finset ι) (x : ι → E.C.toCe.Q) (hx : ∀ i ∈ s, x i ∈ E.C.toCe.G 1) :
    E.γ (∑ i ∈ s, x i) = ∑ i ∈ s, E.γ (x i) := by
  obtain ⟨-, hadd, -⟩ := E.ok.2.2.2.2.2.2
  induction s using Finset.induction_on with
  | empty => simpa using gamma_map_zero E
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd _ (hx i (Finset.mem_insert_self _ _)) _
      (AddSubgroup.sum_mem _ fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]
theorem el_at_sum (E : El P b a ε) {ι : Type} (s : Finset ι) (w : ι → E.toSv.Z) (n : ℕ) :
    E.toSv.at (∑ i ∈ s, w i) n = ∑ i ∈ s, E.toSv.at (w i) n := by
  unfold Sv.at Ce.at
  simp [Finset.sum_apply]
variable {F : Type} [Field F] [Algebra Ω F] {N : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {E : El P b a ε} {r : ℕ} {S : Sv P r}
theorem eq_zero_of_nr_of_part_ne {X : ModelInDiscsAtInfinity N τ S.C} {i : Fin N.n} {u : PtL a (N.Fb i)} {p : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {δ : ℝ}
    (hN : LiftsPointOnDiscs X E i u p δ) (j : Fin (r + 1)) (hj : (X.w j).1 ≠ i) : p j = 0 := by
  obtain ⟨_, _, _, _, _, _, _, hA⟩ := hN
  exact (hA j).1 hj
theorem nonneg_and_lt_one_of_nr {X : ModelInDiscsAtInfinity N τ S.C} {i : Fin N.n} {u : PtL a (N.Fb i)} {p : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {δ : ℝ}
    (hN : LiftsPointOnDiscs X E i u p δ) : 0 ≤ δ ∧ δ < 1 :=
  ⟨(inv_nonneg.2 (Nat.cast_nonneg l)).trans (P.ul.2.2.1.trans hN.1), hN.2.1⟩
end PXsV8
section PXsV8b
theorem exists_mem_support_eq_of_ph {Ω F E : Type} [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E] (q : F →ₐ[Ω] E)
    {D' : HDiv Ω E} {D'' : HDiv Ω F} (hP : ZarhinThetaJacobians.IsDivisorPushforward q D' D'') (g : HPlace Ω E → HPlace Ω F)
    (hg : ∀ W ∈ D'.support, (g W).1 = W.1.comap q.toRingHom) : ∀ V ∈ D''.support, ∃ W ∈ D'.support, V = g W := by
  intro V hV
  rw [Finsupp.mem_support_iff, hP V, Finsupp.sum] at hV
  obtain ⟨W, hW, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hV
  refine ⟨W, hW, ?_⟩
  by_contra h
  apply hne
  rw [if_neg]
  intro h'
  exact h (Subtype.ext (h'.symm.trans (hg W hW).symm))
end PXsV8b
end PadicSections.G.LocalCurveModels
