import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.DivisorSums
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
section D
variable {l f r r' : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  {F : Type} [Field F] [Algebra Ω F] {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}

theorem LtL_OPb_key (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ' S'.C) {m : ℕ} (T : Fin m → Tm E S S') (φ : Pic Ω F →+ Pic Ω F')
    (N₀ : ℤ) (T0 : Set Ω) (δ : ℝ)
    (hg : ∀ j, ∀ z ∉ T0, ∀ z' ∉ T0, ‖b.j z‖ < 1 → ‖b.j z'‖ < 1 → ∃ h : φ (df (X.Q j z) (X.Q j z')) ∈ M'.SameDiscClasses,
      X'.io ⟨_, h⟩ - N₀ • ∑ i, ((T i).ep j (b.j z) - (T i).ep j (b.j z')) ∈ S'.C.toCe.G δ) :
    ∀ x ∈ AddSubgroup.closure {x | ∃ j, ∃ z ∉ T0, ∃ z' ∉ T0, ‖b.j z‖ < 1 ∧ ‖b.j z'‖ < 1 ∧ x = df (X.Q j z) (X.Q j z')},
      ∃ hx : x ∈ M.SameDiscClasses, ∃ hφ : φ x ∈ M'.SameDiscClasses, ∃ s : Fin (r + 1) × ℂ_[l] →₀ ℤ, (∀ q ∈ s.support, ‖q.2‖ < 1) ∧
        X.io ⟨x, hx⟩ = S.dv s ∧ X'.io ⟨φ x, hφ⟩ - N₀ • (∑ i, s.sum fun q m => m • (T i).ep q.1 q.2) ∈ S'.C.toCe.G δ := by
  obtain ⟨hdva, hdvn, hdv1, hdv0⟩ := divisorClass_add_neg_single_zero S
  obtain ⟨hEsa, hEsn, hEs1, hEs0⟩ := patchedCorrespondence_divisor_sum T
  beta_reduce at hEsa hEsn hEs1 hEs0
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, z, hz, z', hz', hs, hs', rfl⟩ := hx
    have h0 : ∀ u, ‖b.j u‖ < 1 → df (X.Q j u) (X.Q j 0) ∈ M.SameDiscClasses := fun u hu => by
      rw [X.cls.2]; exact AddSubgroup.subset_closure ⟨j, u, hu, rfl⟩
    have hx : df (X.Q j z) (X.Q j z') ∈ M.SameDiscClasses := by
      rw [placeDifference_eq_sub_placeDifference _ _ (X.Q j 0)]; exact sub_mem (h0 z hs) (h0 z' hs')
    obtain ⟨hφ, happ⟩ := hg j z hz z' hz' hs hs'
    refine ⟨hx, hφ, Finsupp.single (j, b.j z) 1 - Finsupp.single (j, b.j z') 1, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_union.1 (Finsupp.support_sub hq) with h | h
      · rw [Finsupp.mem_support_single] at h; rw [h.1]; exact hs
      · rw [Finsupp.mem_support_single] at h; rw [h.1]; exact hs'
    · have e : (⟨df (X.Q j z) (X.Q j z'), hx⟩ : M.SameDiscClasses) = ⟨_, h0 z hs⟩ - ⟨_, h0 z' hs'⟩ := Subtype.ext (placeDifference_eq_sub_placeDifference _ _ _)
      rw [e, map_sub, (X.pt j z hs).2.2.2, (X.pt j z' hs').2.2.2,
        sub_eq_add_neg (Finsupp.single _ _ : Fin (r + 1) × ℂ_[l] →₀ ℤ), hdva, hdvn, hdv1, hdv1, ← sub_eq_add_neg]
    · rw [sub_eq_add_neg (Finsupp.single _ _ : Fin (r + 1) × ℂ_[l] →₀ ℤ), hEsa, hEsn, hEs1, hEs1, ← sub_eq_add_neg,
        ← Finset.sum_sub_distrib]
      exact happ
  | zero =>
    refine ⟨zero_mem _, by rw [map_zero]; exact zero_mem _, 0, by simp, ?_, ?_⟩
    · rw [show (⟨0, zero_mem _⟩ : M.SameDiscClasses) = 0 from rfl, map_zero, hdv0]
    · rw [show (⟨φ 0, _⟩ : M'.SameDiscClasses) = 0 from Subtype.ext (map_zero φ), map_zero, hEs0, smul_zero, sub_zero]
      exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hφ1, s, hs1, hio1, hap1⟩ := hx
    obtain ⟨hx2, hφ2, t, hs2, hio2, hap2⟩ := hy
    refine ⟨add_mem hx1 hx2, by rw [map_add]; exact add_mem hφ1 hφ2, s + t, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
      exacts [hs1 q h, hs2 q h]
    · rw [show (⟨x + y, add_mem hx1 hx2⟩ : M.SameDiscClasses) = ⟨x, hx1⟩ + ⟨y, hx2⟩ from rfl, map_add, hio1, hio2, hdva]
    · rw [show (⟨φ (x + y), _⟩ : M'.SameDiscClasses) = ⟨φ x, hφ1⟩ + ⟨φ y, hφ2⟩ from Subtype.ext (map_add φ x y), map_add, hEsa, smul_add]
      convert add_mem hap1 hap2 using 1
      abel
  | neg x _ hx =>
    obtain ⟨hx1, hφ1, s, hs1, hio1, hap1⟩ := hx
    refine ⟨neg_mem hx1, by rw [map_neg]; exact neg_mem hφ1, -s, ?_, ?_, ?_⟩
    · intro q hq
      rw [Finsupp.support_neg] at hq
      exact hs1 q hq
    · rw [show (⟨-x, neg_mem hx1⟩ : M.SameDiscClasses) = -⟨x, hx1⟩ from rfl, map_neg, hio1, hdvn]
    · rw [show (⟨φ (-x), _⟩ : M'.SameDiscClasses) = -⟨φ x, hφ1⟩ from Subtype.ext (map_neg φ x), map_neg, hEsn, smul_neg]
      convert neg_mem hap1 using 1
      abel

end D
end PadicSections.G.LocalCurveModels
