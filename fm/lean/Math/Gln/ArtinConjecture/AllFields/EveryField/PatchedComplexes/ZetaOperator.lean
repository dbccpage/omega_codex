import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical
namespace ArtinAllFields.EF.Sh
open Ch ExactFreeChains _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']
  {X : Side p K} {S S' T : Set (Pl K)} {c : Ker N N K R} {la la' : (Af K)ˣ → R}

theorem ExactFreeChains.isStdZ_map (h : X.IsStdZ T c la) (φ : R →+* R') : X.IsStdZ T (φ ∘ c ·) (φ ∘ la) := by
  refine Side.isStdZ h.lev (by simpa using h.nil.map φ) ⟨⟨by simp [h.ker.nil], fun s a => (h.ker.dist s a).map φ.toAddMonoidHom,
    fun s U a t d => by simp [h.ker.supp s U a t d], ?_⟩, fun s l => by simp [h.ker.deg s l],
    fun s U a t => by simpa [ArtinSoluble.Z.K.map_cob] using congrArg φ (h.ker.closed s U a t)⟩
    ⟨h.cls.smooth.comp φ, by simp [h.cls.princ], by simp +contextual [h.cls.unram]⟩
  rintro _ ⟨γ, rfl⟩ s U a t
  simpa [Tr.ringHom_map_ori_of_isNilpotent h.nil] using congrArg φ (h.ker.sym _ ⟨γ, rfl⟩ s U a t)

theorem ExactFreeChains.isStdZ_shift (h : X.IsStdZ T c la) (t) : X.IsStdZ T c fun x => la (x * t) := Side.isStdZ h.lev h.nil h.ker
  ⟨h.cls.smooth.comp_continuous (continuous_mul_const t), fun x u => by rw [mul_right_comm, h.cls.princ], fun x u m => by rw [mul_right_comm, h.cls.unram _ _ m]⟩

theorem ExactFreeChains.isStdZ_mono (h : X.IsStdZ S c la) (le : S ⊆ T) (fin : T.Finite) : X.IsStdZ T c la :=
  Side.isStdZ ⟨fin, h.lev.wild.trans le⟩ h.nil h.ker ⟨h.cls.smooth, h.cls.princ, fun x u m => by
    have := h.cls.unram x (part Tᶜ u) fun v _ => by rw [Lc.valuation_part]; split_ifs with n; exacts [m v n, rfl]
    rwa [part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 le)] at this⟩

theorem ExactFreeChains.isOrd (le : S ⊆ T) (lev : IsLev p T) (C : X.Coef N R S) : X.IsOrd T (sy C) := (Side.IsPair.sys C.π C.A C.supp).mono le lev.finite isLv_congruence_group

namespace Oper
theorem chainMap_zeta_of_isStd (h : X.IsStdZ T c la) (le : S ⊆ T) : (Oper.zeta X S T c la).ch = fun C => X.zeta T c la (sy C) :=
  chainMap_of (fun C => h.isHom (isOrd le h.lev C)) fun C C' _ => h.natural (isOrd le h.lev C) (isOrd le h.lev C') le

theorem zeta_apply (h : X.IsStdZ T c la) (le : S ⊆ T) (C) : (Oper.zeta X S T c la).1 C = IsDifferentialGraded.toHom _ _ (X.zeta T c la _) := by
  rw [← toHom_chainMap, chainMap_zeta_of_isStd h le]

theorem zeta_linear (h : X.IsStdZ T c la) (h' : X.IsStdZ T c la') (le : S ⊆ T) (r : R) :
    Oper.zeta X S T c (r • la + la') = r • Oper.zeta X S T c la + Oper.zeta X S T c la' := injective_operator_ch <| by
  have k : X.IsStdZ T c (r • la + la') := Side.isStdZ h.lev h.nil h.ker
    ⟨(h.cls.smooth.comp (r * ·)).add h'.cls.smooth, by simp [h.cls.princ, h'.cls.princ], by simp +contextual [h.cls.unram, h'.cls.unram]⟩
  rw [map_add, map_smul, chainMap_zeta_of_isStd h le, chainMap_zeta_of_isStd h' le, chainMap_zeta_of_isStd k le]
  exact funext fun C => (h.linear h' (isOrd le h.lev C) r).1

theorem zeta_push (h : X.IsStdZ T c la) (le : S ⊆ T) (φ : R →+* R') (le' : S' ⊆ S) :
    (Oper.zeta X S T c la).push φ S' = Oper.zeta X S' T (φ ∘ c ·) (φ ∘ la) := push_eq φ le' _ fun C C' w k x => by
  rw [chainMap_zeta_of_isStd h le, chainMap_zeta_of_isStd (isStdZ_map h φ) (le'.trans le)]
  have := h.change (isOrd le h.lev C) (isOrd (le'.trans le) h.lev C') k k x
  rwa [show φ ∘ (stdTest : Mat K N N → R) = stdTest by ext; simp [stdTest]] at this

theorem hecke_zeta (h : X.IsStdZ S c la) (v i) : (Oper.hecke X S v i * Oper.zeta X S S c la - Oper.zeta X S S c la * Oper.hecke X S v i).Null := by
  by_cases hv : v ∈ S; · simp [Oper.hecke, hv, null_zero]
  rw [null_sub, map_mul, map_mul, chainMap_zeta_of_isStd h le_rfl, ch_hecke_eq_hecke_sy h.lev hv]
  exact Side.hecke_zeta_nat h hv i

theorem euler (h : X.IsStdZ S c la) {v} (hv : v ∉ S) :
    (Oper.zeta X S (insert v S) c la - ∑ i ∈ Finset.range (N + 1), Oper.zeta X S S c (fun x => la (x * unif v ^ i)) * Oper.hecke X S v i).Null := by
  rw [null_sub, map_sum, chainMap_zeta_of_isStd (isStdZ_mono h (S.subset_insert v) (h.lev.finite.insert v)) (S.subset_insert v), Finset.sum_fn]
  simp only [map_mul, chainMap_zeta_of_isStd (isStdZ_shift h _) le_rfl, ch_hecke_eq_hecke_sy h.lev hv]
  exact Side.euler_nat h hv

theorem euler_le (h : X.IsStdZ T c la) (lev : IsLev p S) (le : S ⊆ T) {v} (hv : v ∉ T) :
    (Oper.zeta X S (insert v T) c la - ∑ i ∈ Finset.range (N + 1), Oper.zeta X S T c (fun x => la (x * unif v ^ i)) * Oper.hecke X S v i).Null := by
  have e (Z : Oper N R X T) : pushHom (.id R) le Z = Z.push (.id R) S := rfl
  have := push_null (.id R) le _ (euler h hv)
  simp only [← e, map_sub, map_sum, map_mul] at this
  simp only [e, push_hecke _ le h.lev lev v hv, zeta_push (isStdZ_shift h _) le_rfl _ le,
    zeta_push (isStdZ_mono h (T.subset_insert v) (h.lev.finite.insert v)) (T.subset_insert v) _ le] at this
  exact this

theorem hecke_zeta_le (h : X.IsStdZ T c la) (lev : IsLev p S) (le : S ⊆ T) (v i) :
    (Oper.hecke X S v i * Oper.zeta X S T c la - Oper.zeta X S T c la * Oper.hecke X S v i).Null := by
  by_cases hS : v ∈ S; · simp [Oper.hecke, hS, null_zero]
  by_cases hv : v ∈ T
  · convert null_zero (N := N) (R := R) (X := X) (S := S) using 1
    refine sub_eq_zero.2 (injective_operator_ch (funext fun C => ?_))
    have k := X.isMap_hecke (π := C.π) lev hS C.supp i
    have e : locOp T (heckeP v i · 1) = heckeP (N := N) (W := C.W) v i := by
      ext f a
      simp only [locOp, heckeP, Pi.smul_apply, HeckeOperators.heckeT_out, one_mul]
      refine congrArg _ (Finset.sum_congr rfl fun Z _ => ?_)
      obtain ⟨⟨_, u, _, rfl⟩, q⟩ := QuotientGroup.mk_out_eq_mul ((cong 1 K N).map (part {v})) (HeckeOperators.put v (HeckeOperators.Dvr.rep Z))
      simp [q, HeckeOperators.part_singleAt₂, part_part, hv]
    rw [← e] at k
    have := h.natural (isOrd le h.lev C) (isOrd le h.lev C) le_rfl k k
    rw [e] at this
    rw [map_mul, map_mul, chainMap_zeta_of_isStd h le, ch_hecke_eq_hecke_sy lev hS]
    exact this.symm
  have e (Z : Oper N R X T) : pushHom (.id R) le Z = Z.push (.id R) S := rfl
  have := push_null (.id R) le _ (hecke_zeta h v i)
  rwa [← e, map_sub, map_mul, map_mul, e, e, push_hecke _ le h.lev lev v hv, zeta_push h le_rfl _ le] at this
end ArtinAllFields.EF.Sh.Oper
