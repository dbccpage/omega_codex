import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.UnitBall
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsG
variable {l : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} {ρ ρ' : ℝ} {f f' r r' : ℕ} {R R' Ω κ F : Type} [NormedCommRing R] [NormedCommRing R']
  [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {P' : HeightTwoPeriodRing k' ρ' f' R'} {b : ConstantFieldWithResidueMap l Ω κ} {M N : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {S' : Sv P' r'}
theorem exists_in_larger_chart (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity N τ S'.C) (hPf : M.SameDiscClasses ≤ N.SameDiscClasses) {y₁ : ℕ → Pic Ω F} {z : S.Z} (hz : X.PicardSequenceMapsTo y₁ z) :
    ∃ z' : S'.Z, X'.PicardSequenceMapsTo y₁ z' := by
  choose hm he using hz
  have hrel : ∀ n, l • y₁ (n + 1) = y₁ n := by
    intro n
    have h2 := congrFun (AddMonoidHom.mem_ker.mp z.2) n
    have h3 : (l • (z.1 (n + 1)) : S.C.toCe.G 1) = z.1 n := by
      have : (l • z.1 (n + 1) - z.1 n : S.C.toCe.G 1) = 0 := by simpa [LinearMap.funLeft] using h2
      exact sub_eq_zero.mp this
    have h4 := congrArg Subtype.val h3
    simp only [AddSubgroup.coe_nsmul] at h4
    change l • S.at z (n + 1) = S.at z n at h4
    rw [he, he] at h4
    have h5 : X.io (l • ⟨y₁ (n + 1), hm (n + 1)⟩) = X.io ⟨y₁ n, hm n⟩ := by rw [map_nsmul]; exact h4
    exact congrArg Subtype.val (X.cls.1 h5)
  refine ⟨⟨fun n => ⟨X'.io ⟨y₁ n, hPf (hm n)⟩, cover_inclusion_mem_filtration_one X' _⟩, ?_⟩, fun n => ⟨hPf (hm n), rfl⟩⟩
  refine AddMonoidHom.mem_ker.mpr (funext fun n => ?_)
  apply Subtype.ext
  have e1 : (l • (⟨y₁ (n + 1), hPf (hm (n + 1))⟩ : N.SameDiscClasses)) = ⟨y₁ n, hPf (hm n)⟩ := Subtype.ext (by simpa using hrel n)
  have e2 : l • X'.io ⟨y₁ (n + 1), hPf (hm (n + 1))⟩ = X'.io ⟨y₁ n, hPf (hm n)⟩ := by rw [← map_nsmul, e1]
  simp [LinearMap.funLeft, e2]
def discPairSubgroup (X' : ModelInDiscsAtInfinity N τ S'.C) (Dsc : Set (Fin (r' + 1))) : AddSubgroup (Pic Ω F) where
  carrier := {Y | ∃ s : Fin (r' + 1) × Ω →₀ ℤ, (∀ q ∈ s.support, ‖b.j q.2‖ < 1 ∧ q.1 ∈ Dsc) ∧ Y = discClassSum X' s}
  zero_mem' := ⟨0, by simp, by simp [discClassSum]⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
    refine ⟨s + s', fun q hq => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
      · exact hs q h
      · exact hs' q h
    · rw [discClassSum, discClassSum, discClassSum, Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)]
  neg_mem' := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨-s, fun q hq => hs q (by rwa [Finsupp.support_neg] at hq), ?_⟩
    rw [discClassSum, discClassSum]
    simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, neg_smul, Finset.sum_neg_distrib]
theorem discClassSum_single_one (X' : ModelInDiscsAtInfinity N τ S'.C) (j : Fin (r' + 1)) (z : Ω) :
    discClassSum X' (Finsupp.single (j, z) 1) = df (X'.Q j z) (X'.Q j 0) := by
  rw [discClassSum, Finsupp.sum_single_index (by simp), one_smul]
theorem df_eq_df_sub_df (A B C : HPlace Ω F) : df A B = df A C - df B C := by
  unfold df
  rw [← QuotientAddGroup.mk_sub]
  congr 1
  abel
theorem df_discPoints_mem_discPairSubgroup (X' : ModelInDiscsAtInfinity N τ S'.C) (Dsc : Set (Fin (r' + 1))) {j : Fin (r' + 1)} (hj : j ∈ Dsc) {z₁ z₂ : Ω}
    (h₁ : ‖b.j z₁‖ < 1) (h₂ : ‖b.j z₂‖ < 1) : df (X'.Q j z₁) (X'.Q j z₂) ∈ discPairSubgroup X' Dsc := by
  rw [df_eq_df_sub_df _ _ (X'.Q j 0), ← discClassSum_single_one, ← discClassSum_single_one]
  refine sub_mem ⟨_, fun q hq => ?_, rfl⟩ ⟨_, fun q hq => ?_, rfl⟩
  · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hq
    split_ifs at hq with h
    · rw [← h]; exact ⟨h₁, hj⟩
    · exact absurd rfl hq
  · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hq
    split_ifs at hq with h
    · rw [← h]; exact ⟨h₂, hj⟩
    · exact absurd rfl hq
theorem comparison_g_rep (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity N τ S'.C) (Dsc : Set (Fin (r' + 1)))
    (hemb : ∀ j, ∃ j' ∈ Dsc, ∀ z, ‖b.j z‖ < 1 → ∃ z', ‖b.j z'‖ < 1 ∧ X.Q j z = X'.Q j' z')
    {Y : Pic Ω F} (hY : Y ∈ M.SameDiscClasses) : ∃ s : Fin (r' + 1) × Ω →₀ ℤ, (∀ q ∈ s.support, ‖b.j q.2‖ < 1 ∧ q.1 ∈ Dsc) ∧ Y = discClassSum X' s := by
  have key : M.SameDiscClasses ≤ discPairSubgroup X' Dsc := by
    rw [X.cls.2]
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro _ ⟨j, z, hz, rfl⟩
    obtain ⟨j', hj', hz'⟩ := hemb j
    obtain ⟨z₁, h₁, e₁⟩ := hz' z hz
    obtain ⟨z₂, h₂, e₂⟩ := hz' 0 (by simp)
    rw [e₁, e₂]
    exact df_discPoints_mem_discPairSubgroup X' Dsc hj' h₁ h₂
  exact key hY
end PXsG
end PadicSections.G.LocalCurveModels
