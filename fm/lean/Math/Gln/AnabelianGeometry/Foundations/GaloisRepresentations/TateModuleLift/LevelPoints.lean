import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.UnitBall
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem radius_filtration_zero_eq_bot {K : Type} [NormedCommRing K] (C : Ce K) : C.G 0 = ⊥ := by
  unfold Ce.G
  rw [AddSubgroup.closure_eq_bot_iff]
  rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
  have h1 : u = 1 := sub_eq_zero.1 (norm_le_zero_iff.1 hu)
  subst h1
  have h2 : (isUnit_one : IsUnit (1 : K)).unit = 1 := Units.ext rfl
  simp only [Ce.cl, dif_pos isUnit_one, h2, ofMul_one, QuotientAddGroup.mk_zero, Set.mem_singleton_iff]

section L
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ]
  [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}

def LevelPointSequence (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (hV : ∀ v ∈ V, T.b v ∈ M.SameDiscClasses)
    (v : V) (n : ℕ) : S.C.toCe.G 1 :=
  ⟨X.io ⟨T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1), hV _ (V.smul_mem _ v.2)⟩, cover_inclusion_mem_filtration_one X _⟩

theorem levelPointSequence_mem_compatible (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (hV : ∀ v ∈ V, T.b v ∈ M.SameDiscClasses)
    (v : V) : LevelPointSequence X T V hV v ∈ CompatibleDivisionSequences l (S.C.toCe.G 1) := by
  unfold CompatibleDivisionSequences
  rw [AddMonoidHom.mem_ker]
  funext n
  apply Subtype.ext
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply,
    AddMonoidHom.id_apply, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul,
    AddSubgroup.coe_zero, LevelPointSequence]
  rw [sub_eq_zero, ← map_nsmul]
  congr 1
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul]
  congr 2
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  rw [pow_succ]
  field_simp

theorem cover_point_ext_of_levels (x y : S.Z) (h : ∀ n, S.at x n = S.at y n) : x = y :=
  Subtype.ext (funext fun n => Subtype.ext (h n))

theorem cover_inclusion_eq_zero_of_eq_zero (X : ModelInDiscsAtInfinity M τ S.C) (x : Pic Ω F) (hx : x ∈ M.SameDiscClasses) (h0 : x = 0) : X.io ⟨x, hx⟩ = 0 := by
  subst h0
  exact map_zero X.io

def TateLiftAddHom (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (hV : ∀ v ∈ V, T.b v ∈ M.SameDiscClasses) :
    V →+ S.Z where
  toFun v := ⟨LevelPointSequence X T V hV v, levelPointSequence_mem_compatible X T V hV v⟩
  map_zero' := cover_point_ext_of_levels _ _ fun n => by
    show X.io _ = 0
    exact cover_inclusion_eq_zero_of_eq_zero X _ _ (by simp)
  map_add' v w := cover_point_ext_of_levels _ _ fun n => by
    show X.io _ = X.io _ + X.io _
    rw [← map_add]
    congr 1
    apply Subtype.ext
    simp [smul_add]

theorem tateLiftAddHom_at_level (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (hV : ∀ v ∈ V, T.b v ∈ M.SameDiscClasses)
    (v : V) (n : ℕ) : S.at (TateLiftAddHom X T V hV v) n = X.io ⟨T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1), hV _ (V.smul_mem _ v.2)⟩ := rfl

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
theorem tateLiftAddHom_smul (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (hV : ∀ v ∈ V, T.b v ∈ M.SameDiscClasses)
    (c : ℚ_[l]) (v : V) : TateLiftAddHom X T V hV (c • v) = c • TateLiftAddHom X T V hV v := by
  set z := TateLiftAddHom X T V hV with hzdef
  apply cover_point_ext_of_levels
  intro n
  have hat : ∀ x y : S.Z, S.at (x + y) n = S.at x n + S.at y n := fun _ _ => rfl
  have hlne : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hl1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have hl0 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 hlne
  set A := ‖(((l : ℚ_[l]) ^ n)⁻¹)‖ * ‖(v : Fin T.w → ℚ_[l])‖ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (A + 1) by positivity) hl1
  have hKA : ‖(l : ℚ_[l])‖ ^ K * A ≤ 1 := by
    have h1 : ‖(l : ℚ_[l])‖ ^ K * (A + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hK
    nlinarith [pow_nonneg hl0.le K]
  have hKl : ‖((l : ℚ_[l]) ^ K)‖ = ‖(l : ℚ_[l])‖ ^ K := norm_pow _ _
  have hbd : ∀ a : ℚ_[l], ‖a‖ ≤ ‖(l : ℚ_[l])‖ ^ K →
      ∀ i, ‖((((l : ℚ_[l]) ^ n)⁻¹ • (a • (v : Fin T.w → ℚ_[l]))) i)‖ ≤ 1 := by
    intro a ha i
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    have hvi := norm_le_pi_norm (v : Fin T.w → ℚ_[l]) i
    calc ‖((l : ℚ_[l]) ^ n)⁻¹‖ * (‖a‖ * ‖(v : Fin T.w → ℚ_[l]) i‖)
        ≤ ‖((l : ℚ_[l]) ^ n)⁻¹‖ * (‖(l : ℚ_[l])‖ ^ K * ‖(v : Fin T.w → ℚ_[l])‖) := by gcongr
      _ = ‖(l : ℚ_[l])‖ ^ K * A := by rw [hA]; ring
      _ ≤ 1 := hKA
  have hz0 : ∀ a : ℚ_[l], ‖a‖ ≤ ‖(l : ℚ_[l])‖ ^ K → S.at (z (a • v)) n = 0 := by
    intro a ha
    rw [hzdef, tateLiftAddHom_at_level]
    apply cover_inclusion_eq_zero_of_eq_zero
    exact (T.ker _).2 (hbd a ha)
  obtain ⟨q, hq⟩ := Padic.rat_dense l c (pow_pos hl0 K)
  have hw0 : S.at ((c - (q : ℚ_[l])) • z v) n = 0 := by
    have hlK : ((l : ℚ_[l]) ^ K) ≠ 0 := pow_ne_zero _ hlne
    have hw' : ‖(c - (q : ℚ_[l])) / (l : ℚ_[l]) ^ K‖ ≤ 1 := by
      rw [norm_div, hKl, div_le_one (pow_pos hl0 K)]
      exact hq.le
    have hsplit : (c - (q : ℚ_[l])) • z v = ((c - (q : ℚ_[l])) / (l : ℚ_[l]) ^ K) • z (((l : ℚ_[l]) ^ K) • v) := by
      have e1 := map_natCast_smul z ℚ_[l] ℚ_[l] (l ^ K) v
      push_cast at e1
      rw [e1, smul_smul, div_mul_cancel₀ _ hlK]
    have hy : S.at (z (((l : ℚ_[l]) ^ K) • v)) n = 0 := hz0 _ hKl.le
    have hmd := S.V.md.2.1 ((c - (q : ℚ_[l])) / (l : ℚ_[l]) ^ K) (z (((l : ℚ_[l]) ^ K) • v)) n 0 hw'
      (by change S.at _ n ∈ _; rw [hy]; exact zero_mem _)
    rw [radius_filtration_zero_eq_bot] at hmd
    rw [hsplit]
    exact (AddSubgroup.mem_bot).1 hmd
  have hc : c = (q : ℚ_[l]) + (c - (q : ℚ_[l])) := by ring
  rw [hc, add_smul, add_smul, map_add, hat, hat, ← map_ratCast_smul z ℚ_[l] ℚ_[l] q v, hw0]
  rw [hz0 _ hq.le]

def TateLiftLinearMap (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (hV : ∀ v ∈ V, T.b v ∈ M.SameDiscClasses) :
    V →ₗ[ℚ_[l]] S.Z :=
  { TateLiftAddHom X T V hV with map_smul' := tateLiftAddHom_smul X T V hV }

theorem tateLiftLinearMap_coverInclusionCondition (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (hV : ∀ v ∈ V, T.b v ∈ M.SameDiscClasses) :
    CoverInclusionCondition X T (TateLiftLinearMap X T V hV) := fun v _ => ⟨hV _ (V.smul_mem _ v.2), rfl⟩
end L
end PadicSections.G.LocalCurveModels
