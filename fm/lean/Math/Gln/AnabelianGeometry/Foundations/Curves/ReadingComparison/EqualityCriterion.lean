import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Reduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsA
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem norm_prime_lt_one_of_laurentRing {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K) : ‖(l : K)‖ < 1 := by
  have hl : ‖(l : ℂ_[l])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have e : (l : K) = L.c (l : ℂ_[l]) := (map_natCast L.c l).symm
  have hle : ‖(l : K)‖ ≤ ‖(l : ℂ_[l])‖ := by
    rw [e, L.nr _ _ (norm_nonneg _)]
    intro j i
    rw [L.cs]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  exact lt_of_le_of_lt hle hl

theorem G_mono_radius {K : Type} [NormedCommRing K] (C : Ce K) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : C.G ρ₁ ≤ C.G ρ₂ :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

theorem eq_zero_of_forall_gamma_at_mem_eb (hN2 : N2) (E : El P b a ε) (w : E.toSv.Z) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ n, E.γ (E.toSv.at w n) ∈ NearOriginSubgroup E.la.1 δ) : w = 0 := by
  obtain ⟨hinj, -, himg, -⟩ := E.ok.2.2.2.2.2.2
  have hG : ∀ n, E.toSv.at w n ∈ E.C.toCe.G (max δ 0) := by
    intro n
    have hp : E.γ (E.toSv.at w n) ∈ NearOriginSubgroup E.la.1 (max δ 0) := nearOriginSubgroup_mono₃ _ (le_max_left _ _) (h n)
    obtain ⟨g, hg, hgeq⟩ : E.γ (E.toSv.at w n) ∈ E.γ '' (E.C.toCe.G (max δ 0) : Set _) := by
      rw [himg _ (le_max_right _ _)]; exact hp
    have hg1 : g ∈ E.C.toCe.G 1 := G_mono_radius _ (max_le hδ.le zero_le_one) hg
    have hw1 : E.toSv.at w n ∈ E.C.toCe.G 1 := (w.1 n).2
    rw [← hinj hg1 hw1 hgeq]; exact hg
  have hl := norm_prime_lt_one_of_laurentRing E.C.toLr
  obtain ⟨y, -, huniq⟩ := hN2 l E.toSv.K E.C.toCe (max δ 0) (fun _ => 0) Fact.out hl (le_max_right _ _)
    (max_lt hδ zero_lt_one) (fun n => ⟨zero_mem _, by simp⟩)
  have h1 : w = y := huniq w (fun n => by simpa using hG n)
  have h0 : (0 : E.toSv.Z) = y := huniq 0 (fun n => by
    show ((0 : E.toSv.Z).1 n).1 - 0 ∈ _
    simp)
  rw [h1, ← h0]
theorem el_at_sub (E : El P b a ε) (x y : E.toSv.Z) (n : ℕ) :
    E.toSv.at (x - y) n = E.toSv.at x n - E.toSv.at y n := rfl
theorem el_at_zsmul (E : El P b a ε) (N : ℤ) (x : E.toSv.Z) (n : ℕ) :
    E.toSv.at (N • x) n = N • E.toSv.at x n := rfl
theorem el_at_mem_G_one (E : El P b a ε) (x : E.toSv.Z) (n : ℕ) : E.toSv.at x n ∈ E.C.toCe.G 1 := (x.1 n).2
theorem gamma_map_zero (E : El P b a ε) : E.γ 0 = 0 := by
  obtain ⟨-, hadd, -⟩ := E.ok.2.2.2.2.2.2
  have h := hadd 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h
  exact left_eq_add.mp h |>.symm ▸ rfl
theorem el_gamma_sub (E : El P b a ε) {x y : E.C.toCe.Q} (hx : x ∈ E.C.toCe.G 1) (hy : y ∈ E.C.toCe.G 1) :
    E.γ (x - y) = E.γ x - E.γ y := by
  obtain ⟨-, hadd, -⟩ := E.ok.2.2.2.2.2.2
  have h := hadd (x - y) (sub_mem hx hy) y hy
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]
theorem gamma_map_zsmul (E : El P b a ε) (N : ℤ) {x : E.C.toCe.Q} (hx : x ∈ E.C.toCe.G 1) :
    E.γ (N • x) = N • E.γ x := by
  obtain ⟨-, hadd, -⟩ := E.ok.2.2.2.2.2.2
  induction N using Int.induction_on with
  | zero => rw [zero_smul, zero_smul]; exact gamma_map_zero E
  | succ n ih =>
    rw [add_smul, one_smul, hadd _ (zsmul_mem hx _) _ hx, ih, add_smul, one_smul]
  | pred n ih =>
    rw [sub_smul, one_smul, el_gamma_sub E (zsmul_mem hx _) hx, ih, sub_smul, one_smul]
theorem eq_zsmul_of_forall_gamma_at_sub_mem_eb (hN2 : N2) (E : El P b a ε) (A B : E.toSv.Z) (N : ℤ) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ n, E.γ (E.toSv.at A n) - N • E.γ (E.toSv.at B n) ∈ NearOriginSubgroup E.la.1 δ) : A = N • B := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_gamma_at_mem_eb hN2 E _ hδ
  intro n
  rw [el_at_sub, el_at_zsmul, el_gamma_sub E (el_at_mem_G_one E A n) (zsmul_mem (el_at_mem_G_one E B n) N),
    gamma_map_zsmul E N (el_at_mem_G_one E B n)]
  exact h n
end PXsA
end PadicSections.G.LocalCurveModels
