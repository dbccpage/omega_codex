import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DegreeZero
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.Separatedness
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.InertiaInvariants
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U0Un
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem exists_dv_eq_of_mem_G_one (hW1 : W1) (hN1 : N1) (g : S.C.toCe.Q) (hg : g ∈ S.C.toCe.G 1) :
    ∃ s : Fin (r + 1) × ℂ_[l] →₀ ℤ, (∀ q ∈ s.support, ‖q.2‖ < 1) ∧ S.dv s = g := by
  have hsp := G1_span hW1 hN1 (inferInstance : IsAlgClosed ℂ_[l]) S.C ⟨g, hg⟩
  suffices h : ∀ x : S.C.toCe.G 1, x ∈ AddSubgroup.closure {x : S.C.toCe.G 1 | ∃ j z, ‖z‖ < 1 ∧ (x : S.C.toCe.Q) = S.C.toCe.cl (S.C.pt j z)} →
      ∃ s : Fin (r + 1) × ℂ_[l] →₀ ℤ, (∀ q ∈ s.support, ‖q.2‖ < 1) ∧ S.dv s = (x : S.C.toCe.Q) from h _ hsp
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, z, hz, hxz⟩ := hx
    refine ⟨Finsupp.single (j, z) 1, fun q hq => ?_, ?_⟩
    · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hq
      subst hq; exact hz
    · rw [hxz]; unfold Sv.dv; rw [Finsupp.sum_single_index (by simp)]; simp
  | zero => exact ⟨0, by simp, by simp [Sv.dv]⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hs'⟩ := hx
    obtain ⟨t, ht, ht'⟩ := hy
    refine ⟨s + t, fun q hq => ?_, ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
      · exact hs q h
      · exact ht q h
    · unfold Sv.dv at hs' ht' ⊢
      rw [Finsupp.sum_add_index' (by simp) (by intros; exact add_smul _ _ _), hs', ht']; rfl
  | neg x _ hx =>
    obtain ⟨s, hs, hs'⟩ := hx
    refine ⟨-s, fun q hq => hs q (by rwa [Finsupp.support_neg] at hq), ?_⟩
    unfold Sv.dv at hs' ⊢
    rw [Finsupp.sum_neg_index (by simp)]
    simp only [neg_smul]
    unfold Finsupp.sum at hs' ⊢
    rw [Finset.sum_neg_distrib, hs']; rfl


theorem isInducedByPoint_unique (hW1 : W1) (hN1 : N1) (hN2 : N2) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
    (u : PtL a (M.Fb i)) (hex : ∃ c p δ, LiftsPointOnDiscs X E i (u + ct a c) p δ) (J J' : CoverHom E S)
    (hJ : IsInducedByPoint X E i u J) (hJ' : IsInducedByPoint X E i u J') : J = J' := by
  obtain ⟨c, p, δ, hn⟩ := hex
  obtain ⟨δ1, hδ1, h1⟩ := hJ c p δ hn
  obtain ⟨δ2, hδ2, h2⟩ := hJ' c p δ hn
  have hGa : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
  set δm := max (max δ1 δ2) 0 with hδm
  have hδm0 : 0 ≤ δm := le_max_right _ _
  have hδm1 : δm < 1 := max_lt (max_lt hδ1 hδ2) one_pos
  have hl := (Fact.out : l.Prime)
  have hlK := ck_norm_prime_lt_one E.C
  refine LinearMap.ext fun z => ?_
  refine compatibleSeq_eq_of_sub_mem_filtration hN2 E.C.toCe hl hlK hδm0 hδm1 (J z) (J' z) fun n => ?_
  obtain ⟨s, hs, hsd⟩ := exists_dv_eq_of_mem_G_one hW1 hN1 (S.at z n) (z.1 n).2
  have hz0 : S.at z n - S.dv s ∈ S.C.toCe.G ρ := by rw [hsd, sub_self]; exact zero_mem _
  have e1 := nearOriginSubgroup_mono₃ E.la.1 (show δ1 ≤ δm from le_trans (le_max_left _ _) (le_max_left _ _)) (h1 z n s hs hz0)
  have e2 := nearOriginSubgroup_mono₃ E.la.1 (show δ2 ≤ δm from le_trans (le_max_right _ _) (le_max_left _ _)) (h2 z n s hs hz0)
  have hd := sub_mem e1 e2
  rw [sub_sub_sub_cancel_right] at hd
  have hA : E.C.toCe.at (J z) n ∈ E.C.toCe.G 1 := ((J z).1 n).2
  have hA' : E.C.toCe.at (J' z) n ∈ E.C.toCe.G 1 := ((J' z).1 n).2
  have hD : E.C.toCe.at (J z) n - E.C.toCe.at (J' z) n ∈ E.C.toCe.G 1 := sub_mem hA hA'
  have hadd := hGa.2.1 _ hD _ hA'
  rw [sub_add_cancel] at hadd
  have hγ : E.γ (E.C.toCe.at (J z) n - E.C.toCe.at (J' z) n) ∈ NearOriginSubgroup E.la.1 δm := by
    rw [eq_sub_of_add_eq hadd.symm]; exact hd
  have hγ' : E.γ (E.C.toCe.at (J z) n - E.C.toCe.at (J' z) n) ∈ E.γ '' (E.C.toCe.G δm : Set _) := by
    rw [hGa.2.2.1 δm hδm0]; exact hγ
  obtain ⟨g, hg, hgγ⟩ := hγ'
  have hgle : E.C.toCe.G δm ≤ E.C.toCe.G 1 := AddSubgroup.closure_mono (Set.image_mono fun u hu => ⟨hu.1, le_trans hu.2 hδm1.le⟩)
  have := hGa.1 (hgle hg) hD hgγ
  rw [← this]; exact hg
end U0Un
end PadicSections.G.LocalCurveModels
