import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.Centralisers.BasisElementCentraliser

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.C
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem quotient_finite_isPGroup {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (hP : ProP l F) (U : Subgroup F) (hU : IsOpen (U : Set F)) [U.Normal] :
    Finite (F ⧸ U) ∧ IsPGroup l (F ⧸ U) ∧ IsLocallyConstant (QuotientGroup.mk' U) := by
  obtain ⟨n, hn⟩ := hP U hU inferInstance
  have hfi : U.FiniteIndex := ⟨by rw [hn]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  refine ⟨Subgroup.finite_quotient_of_finiteIndex, IsPGroup.of_card (n := n) hn, ?_⟩
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    have : (QuotientGroup.mk' U) ⁻¹' {(g : F ⧸ U)} = (fun h => g⁻¹ * h) ⁻¹' (U : Set F) := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply,
        SetLike.mem_coe]
      rw [eq_comm, QuotientGroup.eq]
    rw [this]
    exact hU.preimage (continuous_const.mul continuous_id)

theorem mem_zpowers_quotient_of_commute {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {r : ℕ}
    {b : Fin r → F} (hF : Fre l b) (i : Fin r) (U : Subgroup F) (hU : IsOpen (U : Set F)) [U.Normal]
    {g : F} (hg : g * b i = b i * g) : (g : F ⧸ U) ∈ Subgroup.zpowers (b i : F ⧸ U) := by
  classical
  obtain ⟨hfin, hpP, hlc⟩ := quotient_finite_isPGroup hF.1 U hU
  set P := F ⧸ U
  have := hfin
  have : Fintype P := Fintype.ofFinite P
  have := zmodWreathProduct_finite (p := l) P
  obtain ⟨f, ⟨hflc, hfb⟩, -⟩ := hF.2 (zmodWreathProduct l P) (zmodWreathProduct_pGroup P hpP)
    (fun j => if j = i then (⟨zmodIndicatorOne P, (b i : P)⟩ : zmodWreathProduct l P) else SemidirectProduct.inr (b j : P))
  obtain ⟨q0, -, hq0⟩ := hF.2 P hpP (fun j => (b j : P))
  have hright : (SemidirectProduct.rightHom).comp f = QuotientGroup.mk' U := by
    rw [hq0 ((SemidirectProduct.rightHom).comp f) ⟨by exact hflc.comp (fun w => SemidirectProduct.rightHom w),
      fun j => ?_⟩]
    · exact (hq0 (QuotientGroup.mk' U) ⟨hlc, fun j => rfl⟩).symm
    · simp only [MonoidHom.comp_apply, hfb]
      split_ifs with h
      · subst h; rfl
      · simp
  have hr : ∀ u : F, (f u).right = (u : P) := fun u => by
    have := congrArg (fun φ => φ u) hright
    exact this
  have hfy : f (b i) = ⟨zmodIndicatorOne P, (b i : P)⟩ := by rw [hfb]; simp
  set ybar : P := (b i : P)
  set gbar : P := (g : P)
  set D : P → ZMod l := fun q => Multiplicative.toAdd ((f g).left q)
  have hpt : ∀ q : P, D q + (if gbar⁻¹ * q = 1 then (1 : ZMod l) else 0) =
      (if q = 1 then (1 : ZMod l) else 0) + D (ybar⁻¹ * q) := by
    intro q
    have h1 := congrArg (fun w => Multiplicative.toAdd ((SemidirectProduct.left w) q))
      (congrArg f hg)
    simp only [map_mul, SemidirectProduct.mul_left, hr, hfy, Pi.mul_apply, leftTranslationAut_apply,
      toAdd_mul] at h1
    simpa [D, zmodIndicatorOne, ybar, gbar] using h1
  set Z := Subgroup.zpowers ybar
  have : Fintype Z := Fintype.ofFinite Z
  have hsum := Finset.sum_congr rfl (fun (q : Z) (_ : q ∈ Finset.univ) => hpt (q : P))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hshift : (∑ q : Z, D (ybar⁻¹ * (q : P))) = ∑ q : Z, D (q : P) := by
    have hy : ybar ∈ Z := Subgroup.mem_zpowers ybar
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨ybar, hy⟩⁻¹ : Z)) _ _ (fun q => by simp)
  rw [hshift, add_comm (∑ q : Z, (if (q : P) = 1 then (1 : ZMod l) else 0)), add_left_cancel_iff]
    at hsum
  have hone : (∑ q : Z, (if (q : P) = 1 then (1 : ZMod l) else 0)) = 1 := by
    rw [Fintype.sum_eq_single (1 : Z)]
    · simp
    · intro q hq
      rw [if_neg]
      intro h
      exact hq (Subtype.ext h)
  by_contra hgZ
  have hzero : (∑ q : Z, (if gbar⁻¹ * (q : P) = 1 then (1 : ZMod l) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg]
    intro h
    apply hgZ
    have : (q : P) = gbar := (inv_mul_eq_one.mp h).symm
    rw [← this]; exact q.2
  rw [hzero, hone] at hsum
  exact zero_ne_one hsum

theorem eq_padic_power_of_commute_basis {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {r : ℕ} {b : Fin r → F} (hF : Fre l b)
    (i : Fin r) (e : Multiplicative ℤ_[l] →* F) (he : Continuous e)
    (he1 : e (Multiplicative.ofAdd 1) = b i)
    {g : F} (hg : g * b i = b i * g) : ∃ a : ℤ_[l], g = e (Multiplicative.ofAdd a) := by
  by_contra hno
  push Not at hno
  set K := Set.range (fun a : ℤ_[l] => e (Multiplicative.ofAdd a))
  have hKc : IsClosed K := (isCompact_range (he.comp continuous_ofAdd)).isClosed
  have hW : IsOpen ((fun h => g * h) ⁻¹' Kᶜ) :=
    hKc.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : F) ∈ (fun h => g * h) ⁻¹' Kᶜ := by
    simp only [Set.mem_preimage, mul_one, Set.mem_compl_iff, K, Set.mem_range, not_exists]
    exact fun a h => hno a h.symm
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  have hn := H.isNormal'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (mem_zpowers_quotient_of_commute hF i (H.toOpenSubgroup : Subgroup F) H.toOpenSubgroup.isOpen' hg)
  have hu : (b i ^ k)⁻¹ * g ∈ (H.toOpenSubgroup : Subgroup F) :=
    QuotientGroup.eq.1 (by rw [QuotientGroup.mk_zpow]; exact hk)
  have hu' : g⁻¹ * b i ^ k ∈ (H.toOpenSubgroup : Subgroup F) := by
    have := Subgroup.inv_mem _ hu
    rwa [mul_inv_rev, inv_inv] at this
  have hK : g * (g⁻¹ * b i ^ k) ∈ K := by
    refine ⟨(k : ℤ_[l]), ?_⟩
    simp only [mul_inv_cancel_left]
    rw [← he1, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  exact hH hu' hK

end
end AbsoluteGrothendieck.GenusZeroProLGluing
