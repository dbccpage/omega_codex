import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.GeneratorImage
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.Compactness
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section U0S1
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

theorem summable_norm_tsum_le_of_coeff_le_one (f : ℕ → S) (hf : ∀ n, ‖f n‖ ≤ 1) {w : S} (hw : ‖w‖ < 1) :
    Summable (fun n => f n * w ^ n) ∧ ‖(∑' n, f n * w ^ n) - f 0‖ ≤ ‖w‖ ∧ ‖∑' n, f n * w ^ n‖ ≤ 1 := by
  have ht : Tendsto (fun n => f n * w ^ n) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have h1 : Tendsto (fun n => w ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw
    rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf n))
  have hs : Summable (fun n => f n * w ^ n) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ht
  refine ⟨hs, ?_, ?_⟩
  · have h0 : HasSum (fun n => if n = 0 then f 0 else 0) (f 0) := hasSum_ite_eq 0 (f 0)
    have hd := hs.hasSum.sub h0
    rw [← hd.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_one_ne_zero, if_false, sub_zero, norm_mul, norm_pow]
      have hp : ‖w‖ ^ (n + 1) ≤ ‖w‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hw.le (by omega)
      rw [pow_one] at hp
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hf _)).trans hp
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun n => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hf n) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hw.le)
end U0S1

section U0S2
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem norm_tiltReduction_le_one (U : TiltedModelCover X Y) (k' : FinitePadicSubfield l) {c : ℂ_[l]} (hc : c ∈ k'.1) (hc1 : ‖c‖ ≤ 1) : ‖U.rd c‖ ≤ 1 := by
  have hT := Y.tt.1
  obtain ⟨c0, rfl⟩ := exists_integer_eq_of_norm_le_one b k' hc hc1
  rw [U.xt.2.1 c0, ← (hT.iv.1 _).1]
  have e : Y.sh (algebraMap κ B (b.r c0)) = (Y.sh (algebraMap κ B (b.r c0)) - b.j c0) + b.j c0 := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hT.ul.2.2.2.2 c0).1.le hc1)

theorem norm_tiltReduction_coeff_le_one (U : TiltedModelCover X Y) {x : F} {j : Fin (r + 1)} (hx : x ∈ M.V (X.w j).1) (n : ℕ) :
    ‖U.rd (S.C.co (X.ex x) j n)‖ ≤ 1 := by
  obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
  exact norm_tiltReduction_le_one U k' (hk' j n) ((((X.xp.2.2 x).2.2.2 j).1.1 hx) n)

theorem tiltDiscPoint_eq_some (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    {j : Fin (r + 1)} (hj : (X.w j).1 = i)
    (hreg : ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0) {w : B} (hw : ‖w‖ < 1) :
    ∃ h', TiltDiscPoint U x y j w = .some (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * w ^ n)
      (∑' n : ℕ, U.rd (S.C.co (X.ex y) j n) * w ^ n) h' := by
  subst hj
  have hOk := (ok_algebraMap_and_norms_eq_one Y).1
  have hc : ∀ c, algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (algebraMap κ (M.Fb (X.w j).1) c) =
      algebraMap B (U.L (X.w j).1) (algebraMap κ B c) := (U.xt.1 (X.w j).1).2.2.2.2.2.2.2.2
  obtain ⟨hn, -⟩ := hco
  obtain ⟨h2, -⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) (hc a) hn
  have hneg : ∀ a', (∀ n < (0 : ℤ), S.C.co (X.ex a') j n = 0) →
      ∀ n < (0 : ℤ), ‖S.C.co (X.ex a') j n‖ < 1 := fun a' h n hn => by rw [h n hn, norm_zero]; exact zero_lt_one
  have vx := (U.pt j w hw).2 x hx (hneg x fun n hn => (hreg n hn).1)
  have vy := (U.pt j w hw).2 y hy (hneg y fun n hn => (hreg n hn).2)
  obtain ⟨h', -⟩ := valueAtPlace_some (algebraMap κ B a) hOk (U.Q j w) h2 vx vy
  exact ⟨h', by unfold TiltDiscPoint; rw [dif_pos h']⟩

theorem tiltDiscPoint_sub_mem_nearOriginSubgroup (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    {j : Fin (r + 1)} (hj : (X.w j).1 = i)
    (hreg : ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0)
    (hEbC : ∀ δ < (1 : ℝ), ∀ (p p' : Pt (algebraMap κ B a)) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup (algebraMap κ B a) δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    {w : B} (hw : ‖w‖ < 1) : TiltDiscPoint U x y j w - TiltDiscPoint U x y j 0 ∈ NearOriginSubgroup (algebraMap κ B a) ‖w‖ := by
  have : IsUltrametricDist B := Y.tt.1.ul.1.1
  have : CompleteSpace B := Y.tt.1.ul.1.2.1
  have h0 : ‖(0 : B)‖ < 1 := by rw [norm_zero]; exact zero_lt_one
  obtain ⟨hw1, ew⟩ := tiltDiscPoint_eq_some U hx hy hco hj hreg hw
  obtain ⟨h01, e0⟩ := tiltDiscPoint_eq_some U hx hy hco hj hreg h0
  have hxj : x ∈ M.V (X.w j).1 := hj ▸ hx
  have hyj : y ∈ M.V (X.w j).1 := hj ▸ hy
  obtain ⟨-, sx, bx⟩ := summable_norm_tsum_le_of_coeff_le_one _ (norm_tiltReduction_coeff_le_one U hxj) hw
  obtain ⟨-, sx0, -⟩ := summable_norm_tsum_le_of_coeff_le_one _ (norm_tiltReduction_coeff_le_one U hxj) h0
  obtain ⟨-, sy, -⟩ := summable_norm_tsum_le_of_coeff_le_one _ (norm_tiltReduction_coeff_le_one U hyj) hw
  obtain ⟨-, sy0, -⟩ := summable_norm_tsum_le_of_coeff_le_one _ (norm_tiltReduction_coeff_le_one U hyj) h0
  rw [norm_zero] at sx0 sy0
  rw [ew, e0]
  refine (hEbC ‖w‖ hw _ _ _ _ _ _ ⟨hw1, rfl⟩ ⟨h01, rfl⟩ bx (norm_nonneg _)).2 ⟨?_, ?_⟩
  · rw [show (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * w ^ n) - (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * 0 ^ n) =
      ((∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * w ^ n) - U.rd (S.C.co (X.ex x) j 0)) -
      ((∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * 0 ^ n) - U.rd (S.C.co (X.ex x) j 0)) by ring]
    exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le sx (sx0.trans (norm_nonneg _)))
  · rw [show (∑' n : ℕ, U.rd (S.C.co (X.ex y) j n) * w ^ n) - (∑' n : ℕ, U.rd (S.C.co (X.ex y) j n) * 0 ^ n) =
      ((∑' n : ℕ, U.rd (S.C.co (X.ex y) j n) * w ^ n) - U.rd (S.C.co (X.ex y) j 0)) -
      ((∑' n : ℕ, U.rd (S.C.co (X.ex y) j n) * 0 ^ n) - U.rd (S.C.co (X.ex y) j 0)) by ring]
    exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le sy (sy0.trans (norm_nonneg _)))
end U0S2
end PadicSections.G.LocalCurveModels
