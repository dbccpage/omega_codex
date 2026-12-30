import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.CoefficientBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.InverseRelation
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DegreeZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section U0Rd
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] [NormedField S'] [NormedCommRing K'] {D : PolarGapData r O}
  {C : PolarGapLaurentChart D S K} {C' : PolarGapLaurentChart D S' K'} {s : S → S'} {ρ : ℝ}

theorem classRelation_zsmul (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {g : C.toCe.Q} {g' : C'.toCe.Q} (hg : g ∈ C.toCe.G 1)
    (h : IsClassLift C C' s ρ g g') (m : ℤ) : IsClassLift C C' s ρ (m • g) (m • g') := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using isClassLift_nsmul hN1 hy hg h k
  · have := classRelation_neg hN1 hy (nsmul_mem hg k) (isClassLift_nsmul hN1 hy hg h k)
    simpa [neg_smul] using this

theorem classRelation_discPoint (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) (j : Fin (r + 1)) {w : S} {W : S'} (hw : ‖w‖ < 1)
    (hW : ‖W - s w‖ ≤ ρ) : IsClassLift C C' s ρ (C.toCe.cl (C.pt j w)) (C'.toCe.cl (C'.pt j W)) :=
  isClassLift_of_isCoeffLift hN1 hy (principalUnit_pt C j hw) rfl (approximateLift_discPoint hy.2.2.1 hy.1.le le_rfl j hw.le hW)
    (by rw [sub_self]; exact zero_mem _)

theorem class_discPoint_mem_filtration_one (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) {w : S} (hw : ‖w‖ < 1) : C.toCe.cl (C.pt j w) ∈ C.toCe.G 1 :=
  class_mem_of_norm_sub_one_le C.toCe (principalUnit_pt C j hw) (le_of_lt (principalUnit_pt C j hw))

theorem classRelation_sum_discPoint (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {ι : Type} (F : Finset ι) (m : ι → ℤ) (j : ι → Fin (r + 1))
    (w : ι → S) (W : ι → S') (hw : ∀ q ∈ F, ‖w q‖ < 1) (hW : ∀ q ∈ F, ‖W q - s (w q)‖ ≤ ρ) :
    IsClassLift C C' s ρ (∑ q ∈ F, m q • C.toCe.cl (C.pt (j q) (w q))) (∑ q ∈ F, m q • C'.toCe.cl (C'.pt (j q) (W q))) ∧
      ∑ q ∈ F, m q • C.toCe.cl (C.pt (j q) (w q)) ∈ C.toCe.G 1 := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨isClassLift_zero hN1 hy, zero_mem _⟩
  | insert q F hq ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun q' h' => hw q' (Finset.mem_insert_of_mem h')) (fun q' h' => hW q' (Finset.mem_insert_of_mem h'))
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq1 := hw q (Finset.mem_insert_self q F)
    have hm := class_discPoint_mem_filtration_one C (j q) hq1
    have r1 := classRelation_zsmul hN1 hy hm (classRelation_discPoint hN1 hy (j q) hq1 (hW q (Finset.mem_insert_self q F))) (m q)
    exact ⟨liftRelation_add hN1 hy (zsmul_mem hm _) ih2 r1 ih1, add_mem (zsmul_mem hm _) ih2⟩
end U0Rd

theorem le_rpow_inv_of_pow_le {N : ℕ} (hN : 0 < N) {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (h : t ^ N ≤ q) : t ≤ q ^ ((N : ℝ)⁻¹) := by
  by_contra hc
  push Not at hc
  have h1 : (q ^ ((N : ℝ)⁻¹)) ^ N < t ^ N := pow_lt_pow_left₀ hc (Real.rpow_nonneg hq _) (by omega)
  rw [Real.rpow_inv_natCast_pow hq (by omega)] at h1
  linarith

section U0S3
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem pushforward_generator_eq_ite (hE2 : E2) (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    (hreg : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0)
    (j : Fin (r + 1)) {w : B} (hw : ‖w‖ < 1) (hm : U.C.toCe.cl (U.C.pt j w) ∈ U.C.toCe.G 1) :
    pu _ (U.up i u) (U.m ⟨_, hm⟩ i) = if (X.w j).1 = i then TiltDiscPoint U x y j w - TiltDiscPoint U x y j 0 else 0 := by
  rw [(U.pt j w hw).1 hm]
  split_ifs with hj
  · exact pushforward_generator_eq_tiltDiscPoint_sub hE2 U hx hy hco hj (hreg j hj) hw
  · rw [Pi.single_eq_of_ne (Ne.symm hj), map_zero]

theorem pushforward_filtration_mem_nearOriginSubgroup (hN1 : N1) (hW1 : W1) (hE2 : E2) (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    (hreg : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0)
    (hEbC : ∀ δ < (1 : ℝ), ∀ (p p' : Pt (algebraMap κ B a)) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup (algebraMap κ B a) δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    {ρ₂ : ℝ} (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    ∃ δ₁, 0 ≤ δ₁ ∧ δ₁ < 1 ∧ ∀ e : U.C.toCe.G 1, (e : U.C.toCe.Q) ∈ U.C.toCe.G ρ₂ →
      pu _ (U.up i u) (U.m e i) ∈ NearOriginSubgroup (algebraMap κ B a) δ₁ := by
  obtain ⟨N, hN0, hW⟩ := hW1 r (IntegerSubring₃ k) S.D
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  refine ⟨ρ₂ ^ ((N : ℝ)⁻¹), Real.rpow_nonneg hρ₂0 _, Real.rpow_lt_one hρ₂0 hρ₂1 (by positivity), fun e he => ?_⟩
  obtain ⟨z', hz'h, hz'1, hz'ρ, hez⟩ := (((hN1 U.K U.C.toCe).2.2 ρ₂ hρ₂0).1 e.1).1 he
  have hF : IsAlgClosed (⊤ : Subfield B) := IsAlgClosed.of_ringEquiv B _ Subfield.topEquiv.symm
  obtain ⟨yv, hyv, hprod⟩ := hW B U.K U.C ⊤ z' hF hz'h hz'1 (fun _ _ => Subfield.mem_top _)
  have hy1 : ∀ j i', ‖yv j i'‖ ≤ ρ₂ ^ ((N : ℝ)⁻¹) := fun j i' =>
    le_rpow_inv_of_pow_le hN0 (norm_nonneg _) hρ₂0 ((hyv j i').2.trans hz'ρ)
  have hyl : ∀ j i', ‖yv j i'‖ < 1 := fun j i' => lt_of_le_of_lt (hy1 j i') (Real.rpow_lt_one hρ₂0 hρ₂1 (by positivity))
  have hunit : ∀ p : Fin (r + 1) × Fin N, IsUnit (U.C.pt p.1 (yv p.1 p.2)) := fun p =>
    (isUnit_and_exists_inv_of_oneUnit hN1 U.C.toCe (principalUnit_pt U.C p.1 (hyl p.1 p.2))).1
  have hmem : ∀ p : Fin (r + 1) × Fin N, U.C.toCe.cl (U.C.pt p.1 (yv p.1 p.2)) ∈ U.C.toCe.G 1 := fun p =>
    class_discPoint_mem_filtration_one U.C p.1 (hyl p.1 p.2)
  have hpp : ∏ j, ∏ i', U.C.pt j (yv j i') = ∏ p : Fin (r + 1) × Fin N, U.C.pt p.1 (yv p.1 p.2) :=
    (Fintype.prod_prod_type (fun p : Fin (r + 1) × Fin N => U.C.pt p.1 (yv p.1 p.2))).symm
  have hsum : (e : U.C.toCe.Q) = ∑ p : Fin (r + 1) × Fin N, U.C.toCe.cl (U.C.pt p.1 (yv p.1 p.2)) := by
    rw [hez, hprod, hpp, unitClass_prod hN1 U.C.toCe _ _ hunit]
  have he' : e = ∑ p : Fin (r + 1) × Fin N, (⟨_, hmem p⟩ : U.C.toCe.G 1) := by
    apply Subtype.ext; rw [hsum, AddSubmonoidClass.coe_finsetSum]
  rw [he', map_sum, Finset.sum_apply, map_sum]
  refine sum_mem fun p _ => ?_
  rw [pushforward_generator_eq_ite hE2 U hx hy hco hreg p.1 (hyl p.1 p.2) (hmem p)]
  split_ifs with hj
  · exact nearOriginSubgroup_mono₃ _ (hy1 p.1 p.2) (tiltDiscPoint_sub_mem_nearOriginSubgroup U hx hy hco hj (hreg p.1 hj) hEbC (hyl p.1 p.2))
  · exact zero_mem _

theorem norm_flat₂ (Y : TiltedEllipticCover E B) (z : ℂ_[l]) : ‖Y.fl z‖ = ‖z‖ := by
  rw [← (Y.tt.1.iv.1 (Y.fl z)).1, Y.tt.1.iv.2 z]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pushforward_sub_sum_tiltDiscPoint_mem (hN1 : N1) (hW1 : W1) (hE2 : E2) (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    (hreg : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0)
    (hEbC : ∀ δ < (1 : ℝ), ∀ (p p' : Pt (algebraMap κ B a)) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup (algebraMap κ B a) δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    {ρ₂ : ℝ} (hy2 : IsCompatibleApproximateHom S.C U.C Y.fl ρ₂) (hρ₂ : ρ ≤ ρ₂) :
    ∃ δ₁, 0 ≤ δ₁ ∧ δ₁ < 1 ∧ ∀ z n (s : Fin (r + 1) × ℂ_[l] →₀ ℤ), (∀ q ∈ s.support, ‖q.2‖ < 1) →
      S.at z n - S.dv s ∈ S.C.toCe.G ρ →
      pu _ (U.up i u) (U.mu z n i) - s.sum (fun q m => m • (if (X.w q.1).1 = i then
        TiltDiscPoint U x y q.1 (Y.fl q.2) - TiltDiscPoint U x y q.1 0 else 0)) ∈ NearOriginSubgroup (algebraMap κ B a) δ₁ := by
  obtain ⟨δ₁, h0, h1, herr⟩ := pushforward_filtration_mem_nearOriginSubgroup hN1 hW1 hE2 U hx hy hco hreg hEbC hy2.1.le hy2.2.1
  refine ⟨δ₁, h0, h1, fun z n s hs hzs => ?_⟩
  have hfl : IsApproximateHom Y.fl ρ := Y.tt.1.ul.2.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by have := (Fact.out : l.Prime).pos; positivity) P.ul.2.2.1
  have r0 := (lift_iff_forall_isClassLift U.ψ).1 U.xt.2.2.2.1 z n
  have r1 := classRelation_mono hN1 hy2 hρ₂ hfl hρ0 (z.1 n).2 r0
  have hw : ∀ q ∈ s.support, ‖Y.fl q.2‖ < 1 := fun q hq => by rw [norm_flat₂]; exact hs q hq
  obtain ⟨rdv, hdvmem⟩ := classRelation_sum_discPoint hN1 hy2 s.support (fun q => s q) (fun q => q.1) (fun q => q.2) (fun q => Y.fl q.2) hs
    (fun q _ => by rw [sub_self, norm_zero]; exact hy2.1.le)
  have hdv : S.dv s = ∑ q ∈ s.support, s q • S.C.toCe.cl (S.C.pt q.1 q.2) := rfl
  have rsm := classRelation_zero_of_mem_filtration hN1 hy2 (classFiltration_mono₂ _ hρ₂ hzs)
  rw [← hdv] at rdv hdvmem
  have rr := liftRelation_add hN1 hy2 hdvmem (sub_mem (z.1 n).2 hdvmem) rdv rsm
  rw [add_sub_cancel, add_zero] at rr
  have hf := sub_mem_of_isClassLift hN1 hy2 (z.1 n).2 r1 rr
  set gU : U.C.toCe.G 1 := ∑ q ∈ s.support.attach, s q.1 • (⟨_, class_discPoint_mem_filtration_one U.C q.1.1 (hw q.1 q.2)⟩ : U.C.toCe.G 1)
    with hgUd
  have hgU : (gU : U.C.toCe.Q) = ∑ q ∈ s.support, s q • U.C.toCe.cl (U.C.pt q.1 (Y.fl q.2)) := by
    rw [hgUd, AddSubmonoidClass.coe_finsetSum]
    simp only [AddSubgroup.coe_zsmul]
    exact Finset.sum_attach s.support (fun q => s q • U.C.toCe.cl (U.C.pt q.1 (Y.fl q.2)))
  set g := (U.ψ z).1 n with hg
  have he : ((g - gU : U.C.toCe.G 1) : U.C.toCe.Q) ∈ U.C.toCe.G ρ₂ := by
    rw [AddSubgroup.coe_sub, hgU]; exact hf
  have hmu : U.mu z n = U.m gU + U.m (g - gU) := by unfold TiltedModelCover.mu; rw [← map_add, add_sub_cancel]
  rw [hmu, Pi.add_apply, map_add]
  have hsum : pu _ (U.up i u) (U.m gU i) = s.sum (fun q m => m • (if (X.w q.1).1 = i then
      TiltDiscPoint U x y q.1 (Y.fl q.2) - TiltDiscPoint U x y q.1 0 else 0)) := by
    rw [hgUd, map_sum, Finset.sum_apply, map_sum]
    unfold Finsupp.sum
    rw [← Finset.sum_attach s.support]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_zsmul, Pi.smul_apply, map_zsmul, pushforward_generator_eq_ite hE2 U hx hy hco hreg q.1.1 (hw q.1 q.2)]
  rw [hsum, add_sub_cancel_left]
  exact herr _ he
end U0S3
end PadicSections.G.LocalCurveModels
