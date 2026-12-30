import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.DivisorPoint
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section U0Z
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K)
  {a : S} {γ : C.toCe.Q → Pt a}

theorem classToPoint_zsmul (hGa : ReadsClassesAsPointsNearZero C a γ) {g : C.toCe.Q} (hg : g ∈ C.toCe.G 1) (m : ℤ) : γ (m • g) = m • γ g := by
  have hn : ∀ k : ℕ, γ (k • g) = k • γ g := by
    intro k; induction k with
    | zero => simp [classToPoint_zero C hGa]
    | succ k ih => rw [succ_nsmul, succ_nsmul, hGa.2.1 _ (nsmul_mem hg k) _ hg, ih]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using hn k
  · rw [neg_smul, neg_smul, natCast_zsmul, natCast_zsmul, ← hn k]
    have := classToPoint_sub C hGa (zero_mem _) (nsmul_mem hg k)
    rw [zero_sub, classToPoint_zero C hGa, zero_sub] at this
    exact this

theorem classToPoint_sum (hGa : ReadsClassesAsPointsNearZero C a γ) {ι : Type} (F : Finset ι) (m : ι → ℤ) (g : ι → C.toCe.Q)
    (hg : ∀ q ∈ F, g q ∈ C.toCe.G 1) : γ (∑ q ∈ F, m q • g q) = ∑ q ∈ F, m q • γ (g q) := by
  induction F using Finset.induction_on with
  | empty => simp [classToPoint_zero C hGa]
  | insert q F hq ih =>
    have hF : ∑ q ∈ F, m q • g q ∈ C.toCe.G 1 := sum_mem fun q' h' => zsmul_mem (hg q' (Finset.mem_insert_of_mem h')) _
    rw [Finset.sum_insert hq, Finset.sum_insert hq, hGa.2.1 _ (zsmul_mem (hg q (Finset.mem_insert_self q F)) _) _ hF,
      classToPoint_zsmul C hGa (hg q (Finset.mem_insert_self q F)), ih fun q' h' => hg q' (Finset.mem_insert_of_mem h')]

theorem classToPoint_class_parameter {a0 : O} (hG1 : G1) (hW : IsWeierstrassGapData D a0) (hS : IsAlgClosed S) (h2 : ‖(2 : S)‖ = 1) (ha : ‖C.ι a0‖ = 1)
    (ha1 : ‖C.ι a0 - 1‖ = 1) (e : C.ι a0 = a) (hGa : ReadsClassesAsPointsNearZero C a γ) {Q : Pt a} (hQ : Q ∈ NearOriginSubgroup a 1) :
    ‖tc Q‖ < 1 ∧ γ (C.toCe.cl (C.pt 0 (tc Q))) = Q ∧ C.toCe.cl (C.pt 0 (tc Q)) ∈ C.toCe.G 1 := by
  have hQ' : Q ∈ γ '' (C.toCe.G 1 : Set _) := by rw [hGa.2.2.1 1 zero_le_one]; exact hQ
  obtain ⟨g, hg, rfl⟩ := hQ'
  obtain ⟨hw, hge⟩ := eq_class_point_parameter_over_tilt C hG1 hW hS h2 ha ha1 e hGa hg
  exact ⟨hw, by rw [← hge], by rw [← hge]; exact hg⟩
end U0Z

section U0Rc
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem exists_uniform_bound_rd_sub_fl_coeff (U : TiltedModelCover X Y) (x : F) {ρ₂ : ℝ} (hρ₂1 : ρ₂ < 1) (hρ₂ : ρ ≤ ρ₂) : ∃ ρ₃, ρ₂ ≤ ρ₃ ∧ ρ₃ < 1 ∧
    ∀ j n, x ∈ M.V (X.w j).1 → ‖U.rd (S.C.co (X.ex x) j n) - Y.fl (S.C.co (X.ex x) j n)‖ ≤ ρ₃ := by
  have hT := Y.tt.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by have := (Fact.out : l.Prime).pos; positivity) P.ul.2.2.1
  obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
  obtain ⟨ρx, hρx, hρx1, hcx⟩ := exists_radius_lt_one_flat_sub_residue_le b hT hρ0 (lt_of_le_of_lt hρ₂ hρ₂1) U.rd U.xt.2.1 k'
  refine ⟨max ρ₂ ρx, le_max_left _ _, max_lt hρ₂1 hρx1, fun j n hx => ?_⟩
  rw [norm_sub_rev]
  exact ((hcx _ (hk' j n) ((((X.xp.2.2 x).2.2.2 j).1.1 hx) n)).1).trans (le_max_right _ _)

theorem tiltMap_read_on_points_mem_eb (hN1 : N1) (hW1 : W1) (hE2 : E2) (hG1 : G1) (hL0 : L0) (hL2 : L2) (U : TiltedModelCover X Y) {i : Fin M.n}
    {u : PtL a (M.Fb i)} (J : S.Z →+ E.toSv.Z) (hJ : ∀ z n, Y.β (J z) n = pu _ (U.up i u) (U.mu z n i))
    {c : Pt a} {p : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {δ : ℝ} (hNr : LiftsPointOnDiscs X E i (u + ct a c) p δ) :
    ∃ δ' < (1 : ℝ), ∀ z n (s : Fin (r + 1) × ℂ_[l] →₀ ℤ), (∀ q ∈ s.support, ‖q.2‖ < 1) →
      S.at z n - S.dv s ∈ S.C.toCe.G ρ →
      E.γ (E.toSv.at (J z) n) - (s.sum fun q m => m • (p q.1 q.2 - p q.1 0)) ∈ NearOriginSubgroup E.la.1 δ' := by
  obtain ⟨hρδ, hδ1, x, hx, y, hy, hco, hdisc⟩ := hNr
  have hreg : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0 :=
    fun j hj => ((hdisc j).2 hj).1
  have hT := Y.tt.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by have := (Fact.out : l.Prime).pos; positivity) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  obtain ⟨ρa, hρa, hρa1, hca⟩ := exists_radius_lt_one_flat_sub_residue_le b hT hρ0 hρ1 U.rd U.xt.2.1 k
  obtain ⟨ρx, hρxa, hρx1, hcgx⟩ := exists_uniform_bound_rd_sub_fl_coeff U x hρa1 hρa
  obtain ⟨ρ₂, hρ₂x, hρ₂1, hcgy⟩ := exists_uniform_bound_rd_sub_fl_coeff U y hρx1 (hρa.trans hρxa)
  have hρρ₂ : ρ ≤ ρ₂ := hρa.trans (hρxa.trans hρ₂x)
  have hca₂ : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ‖Y.fl c - U.rd c‖ ≤ ρ₂ ∧ ‖Y.sh (U.rd c) - c‖ ≤ ρ₂ := fun c hc hc1 =>
    ⟨((hca c hc hc1).1).trans (hρxa.trans hρ₂x), ((hca c hc hc1).2).trans (hρxa.trans hρ₂x)⟩
  obtain ⟨KB, iKB, CB, hCι, hla, h2B, hlaB1, hlaB2⟩ := exists_cover_of_lift_over_tilt hL0 hL2 Y U
  have hW := E.ok.2.2.2.2.2.1
  have hB : IsAlgClosed B := hT.ul.2.1
  obtain ⟨⟨γB, hγB⟩, hyp146⟩ := sub_mem_nearOriginSubgroup_iff_coords CB hG1 hW hB h2B hlaB1 hlaB2 hla
  obtain ⟨hln1, hln2, h2n⟩ := norm_la_and_sub_one_and_two_eq_one E
  have hEι : E.C.ι E.la = E.la.1 := by rw [E.V.md.1]; rfl
  have hEn1 : ‖E.C.ι E.la‖ = 1 := by rw [hEι]; exact hln1
  have hEn2 : ‖E.C.ι E.la - 1‖ = 1 := by rw [hEι]; exact hln2
  obtain ⟨-, hyp147⟩ := sub_mem_nearOriginSubgroup_iff_coords E.C hG1 hW inferInstance h2n hEn1 hEn2 hEι
  have hGaE : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
  have hyS := coverComparison_flat_model U hca₂ hρρ₂ hρ₂1
  obtain ⟨δ₁, hδ₁0, hδ₁1, htilt⟩ := pushforward_sub_sum_tiltDiscPoint_mem hN1 hW1 hE2 U hx hy hco hreg hyp146 hyS hρρ₂
  set θ := max (max ρ₂ δ) δ₁ with hθd
  have hθ1 : θ < 1 := max_lt (max_lt hρ₂1 hδ1) hδ₁1
  have hρθ : ρ₂ ≤ θ := (le_max_left _ _).trans (le_max_left _ _)
  have hρ'θ : ρ ≤ θ := hρρ₂.trans hρθ
  have hcaθ : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ‖Y.fl c - U.rd c‖ ≤ θ ∧ ‖Y.sh (U.rd c) - c‖ ≤ θ := fun c hc hc1 =>
    ⟨(hca₂ c hc hc1).1.trans hρθ, (hca₂ c hc hc1).2.trans hρθ⟩
  obtain ⟨hyE, hyE'⟩ := coverComparison_flat_sharp_elliptic U CB hCι hcaθ (hρρ₂.trans hρθ) hθ1
  refine ⟨θ, hθ1, fun z n s hs hzs => ?_⟩
  have hρ1le : ρ ≤ 1 := hρ1.le
  have hρθ' : ρ ≤ θ := hρρ₂.trans hρθ
  set TBt : Fin (r + 1) × ℂ_[l] → Pt (algebraMap κ B a) := fun q =>
    if (X.w q.1).1 = i then TiltDiscPoint U x y q.1 (Y.fl q.2) - TiltDiscPoint U x y q.1 0 else 0 with hTBt
  set Dt : Fin (r + 1) × ℂ_[l] → Pt E.la.1 := fun q => p q.1 q.2 - p q.1 0 with hDt
  have hq : ∀ q ∈ s.support, Dt q ∈ NearOriginSubgroup E.la.1 1 ∧ TBt q ∈ NearOriginSubgroup (algebraMap κ B a) 1 ∧
      ‖tc (TBt q) - Y.fl (tc (Dt q))‖ ≤ θ := by
    intro q hq
    by_cases hj : (X.w q.1).1 = i
    · have hxq : x ∈ M.V (X.w q.1).1 := hj ▸ hx
      have hyq : y ∈ M.V (X.w q.1).1 := hj ▸ hy
      obtain ⟨hD, hcmp⟩ := divisor_point_difference_near_tilt U hx hy hco hj (hreg q.1 hj) hρρ₂ hρ₂1 hδ1
        (fun n => (hcgx q.1 n hxq).trans hρ₂x) (fun n => hcgy q.1 n hyq) hyp147 ((hdisc q.1).2 hj).2 (hs q hq)
      have hflq : ‖Y.fl q.2‖ < 1 := by rw [norm_flat₂]; exact hs q hq
      refine ⟨hD, ?_, ?_⟩
      · simp only [hTBt, if_pos hj]
        exact nearOriginSubgroup_mono₃ _ hflq.le (tiltDiscPoint_sub_mem_nearOriginSubgroup U hx hy hco hj (hreg q.1 hj) hyp146 hflq)
      · simp only [hTBt, hDt, if_pos hj]
        exact hcmp.trans ((max_le_max le_rfl le_rfl).trans (le_max_left _ _))
    · have hp0 := (hdisc q.1).1 hj
      simp only [hTBt, hDt, if_neg hj, hp0, Pi.zero_apply, sub_self, pointParameter_zero, flat_zero₂, norm_zero]
      exact ⟨zero_mem _, zero_mem _, le_trans (le_of_lt hρ0) hρ'θ⟩
  have hTfl : IsApproximateHom Y.fl ρ := hT.ul.2.2.2.1
  have hTsh : IsApproximateHom Y.sh ρ := hT.ul.2.2.1
  have hts : ∀ w, Y.sh (Y.fl w) = w := hT.iv.2
  have hpreE := fun (Q : Pt E.la.1) (hQ : Q ∈ NearOriginSubgroup E.la.1 1) =>
    classToPoint_class_parameter E.C hG1 hW inferInstance h2n hEn1 hEn2 hEι hGaE hQ
  have hpreB := fun (Q : Pt (algebraMap κ B a)) (hQ : Q ∈ NearOriginSubgroup (algebraMap κ B a) 1) =>
    classToPoint_class_parameter CB hG1 hW hB h2B hlaB1 hlaB2 hla hγB hQ
  set gT := ∑ q ∈ s.support, s q • E.C.toCe.cl (E.C.pt 0 (tc (Dt q))) with hgT
  set X' := ∑ q ∈ s.support, s q • CB.toCe.cl (CB.pt 0 (tc (TBt q))) with hX'
  have hgTm : gT ∈ E.C.toCe.G 1 := sum_mem fun q hq' => zsmul_mem (hpreE _ (hq q hq').1).2.2 _
  have hX'm : X' ∈ CB.toCe.G 1 := sum_mem fun q hq' => zsmul_mem (hpreB _ (hq q hq').2.1).2.2 _
  have hγT : E.γ gT = s.sum fun q m => m • (p q.1 q.2 - p q.1 0) := by
    rw [hgT, classToPoint_sum E.C hGaE _ _ _ fun q hq' => (hpreE _ (hq q hq').1).2.2]
    unfold Finsupp.sum
    exact Finset.sum_congr rfl fun q hq' => by rw [(hpreE _ (hq q hq').1).2.1]
  have hγX : γB X' = s.sum fun q m => m • TBt q := by
    rw [hX', classToPoint_sum CB hγB _ _ _ fun q hq' => (hpreB _ (hq q hq').2.1).2.2]
    unfold Finsupp.sum
    exact Finset.sum_congr rfl fun q hq' => by rw [(hpreB _ (hq q hq').2.1).2.1]
  have rT := (classRelation_sum_discPoint hN1 hyE s.support (fun q => s q) (fun _ => (0 : Fin (0 + 1))) (fun q => tc (Dt q))
    (fun q => tc (TBt q)) (fun q hq' => (hpreE _ (hq q hq').1).1) (fun q hq' => (hq q hq').2.2)).1
  have hgA : E.toSv.at (J z) n ∈ E.C.toCe.G 1 := ((J z).1 n).2
  obtain ⟨hwA, hgAe⟩ := eq_class_point_parameter_over_tilt E.C hG1 hW inferInstance h2n hEn1 hEn2 hEι hGaE hgA
  have hbe := Y.be.2.2 (J z) n _ hwA hgAe
  have hβm : Y.β (J z) n ∈ NearOriginSubgroup (algebraMap κ B a) 1 := ((Y.be.2.1 (Y.β (J z))).1 ⟨J z, rfl⟩).2 n
  obtain ⟨hwβ, hβγ, hβmem⟩ := hpreB _ hβm
  have rA0 := classRelation_discPoint hN1 hyE (0 : Fin (0 + 1)) hwA (hbe.trans hρ'θ)
  rw [← hgAe] at rA0
  have ht := htilt z n s hs hzs
  rw [← hJ] at ht
  have hdiff : CB.toCe.cl (CB.pt 0 (tc (Y.β (J z) n))) - X' ∈ CB.toCe.G δ₁ := by
    rw [← classToPoint_mem_nearOriginSubgroup_iff CB hγB hδ₁0 hδ₁1.le (sub_mem hβmem hX'm), classToPoint_sub CB hγB hβmem hX'm, hβγ, hγX]
    exact ht
  have rA := isClassLift_of_sub_mem rA0 (classFiltration_mono₂ _ (le_max_right _ _) hdiff)
  have rA' := classRelation_symm_of_inverse hN1 hyE hyE' hTfl hTsh hts hρ1le hρ'θ hgA rA
  have rT' := classRelation_symm_of_inverse hN1 hyE hyE' hTfl hTsh hts hρ1le hρ'θ hgTm rT
  have hf := sub_mem_of_isClassLift hN1 hyE' hX'm rA' rT'
  have hfin := (classToPoint_mem_nearOriginSubgroup_iff E.C hGaE (le_trans (le_of_lt hρ0) hρ'θ) hθ1.le (sub_mem hgA hgTm)).2 hf
  rw [classToPoint_sub E.C hGaE hgA hgTm, hγT] at hfin
  exact hfin
end U0Rc
end PadicSections.G.LocalCurveModels
