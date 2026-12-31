import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.InertiaRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CuspStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.ConjugateTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.LatticeAlgebraicityScaling

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chainOpenNormalCofinal_of_in (h : In p) : ChainOpenNormalCofinal p := by
  intro X A V
  refine ⟨fun W hV hW => isOpen_le_normal_of_kernelChain hV hW, fun M z hMV hF hL hA N hN => ?_⟩
  let S := {q : (M : Mod X) × Pt M // q.1.IsFull ∧ q.2.Level ∧ (L0.GaussPoint₂.Alg q.2) A}
  have key : ∀ q : S, ∃ q' : S, q.1.1.IsModPowerKernel 1 q'.1.1.V := by
    rintro ⟨⟨M0, z0⟩, hF0, hL0, hA0⟩
    obtain ⟨M', z', s, hk, hM', hz', -⟩ := h.h.stepEx X A M0 z0 hA0 1
    obtain ⟨N0, hN0⟩ := ((h.h.step X M0 M' z0 z' s).2.2 hL0).exists
    exact ⟨⟨⟨M', s.pt N0⟩, hM', hN0, AbsoluteGrothendieck.WeakMarkings.U.W77.Sc.sc_alg_scale z' _ N0 hz'⟩, by
      have h1 := s.hV
      rw [hk] at h1
      exact h1⟩
  choose nxt hnxt using key
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℕ → S, q 0 = ⟨⟨M, z⟩, hF, hL, hA⟩ ∧ ∀ j, q (j + 1) = nxt (q j) :=
    ⟨fun j => nxt^[j] ⟨⟨M, z⟩, hF, hL, hA⟩, rfl, fun j => Function.iterate_succ_apply' nxt j _⟩
  have hstep : ∀ j, (q j).1.1.IsModPowerKernel 1 (q (j + 1)).1.1.V := fun j => by
    rw [hq]
    exact hnxt (q j)
  obtain ⟨j, hj⟩ := h.cof X (fun j => (q j).1.1) (fun _ => 1)
    (fun j => ⟨(q j).2.1, ⟨(q j).1.2, (q j).2.2.1⟩, le_rfl, hstep j⟩) N hN
  have hchn : ∀ j, IsKernelChain V (q j).1.1.V := by
    intro j
    induction j with
    | zero =>
      rw [hq0]
      show IsKernelChain V M.V
      rw [hMV]
      exact Chn.refl
    | succ j ih => exact Chn.step (q j).1.1 1 _ ih (q j).2.1 (hstep j)
  exact ⟨_, hchn j, hj⟩

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.Md
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weightOneFormsAlgebraicAtCusps_of_in (_h : In p) : WeightOneFormsAlgebraicAtCusps p := by
  intro X A V hV w hw y hyV hy
  obtain ⟨hwc, hwa, U, hU, hwU⟩ := hw
  obtain ⟨c, t, hyc⟩ := hy
  obtain ⟨e, he, he1, -⟩ := A.marked c
  rw [← he1] at hyc
  obtain ⟨b, rfl⟩ := exists_eq_conj_of_mem_cyc e he t y hyc
  have : Finite (X.F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNV : V.normalCore ≤ V := V.normalCore_le
  have hNn : V.normalCore.Normal := Subgroup.normalCore_normal V
  have hm0 : V.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hmem : ∀ (s : X.F) (a : ℤ_[p]),
      s * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * a)) * s⁻¹ ∈ V.normalCore := by
    intro s a
    have h1 : e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * a)) =
        (e (Multiplicative.ofAdd a)) ^ V.normalCore.index := by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    rw [h1, ← conj_pow]
    exact Subgroup.pow_index_mem _ _
  let φ : X.F → ℂ_[p] := fun s =>
    w (s * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * 1)) * s⁻¹)
  have hlin : ∀ s a, w (s * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * a)) * s⁻¹) =
      GaussFieldAbelConverse.zc p a * φ s := by
    intro s a
    have hc : Continuous fun a : ℤ_[p] =>
        s * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * a)) * s⁻¹ :=
      (continuous_const.mul (he.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))).mul
        continuous_const
    exact AbsoluteGrothendieck.WeakMarkings.U.W80.Ind.ind_lin (AddMonoidHom.mk' (fun a : ℤ_[p] =>
        w (s * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * a)) * s⁻¹)) fun a a' => by
          rw [← hwa _ (hNV (hmem s a)) _ (hNV (hmem s a')), mul_add, ofAdd_add, map_mul]
          congr 1
          group)
      (hwc.comp_continuous hc fun a => hNV (hmem s a)) a
  obtain ⟨r, hr⟩ : ∃ r : Qb p, φ t = A.per * algebraMap (Qb p) ℂ_[p] r := by
    have hg : t * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * 1)) * t⁻¹ =
        (t * X.x c * t⁻¹) ^ V.normalCore.index := by
      rw [conj_pow, ← he1, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    have hgV : (t * X.x c * t⁻¹) ^ V.normalCore.index ∈ V := hg ▸ hNV (hmem t 1)
    obtain ⟨U1, hU1⟩ := CP.exists_openSubgroup_forall_of_eventually_nhds_one p A.G1 A.G1_open _ (CP.galois_eventually_hom_act_cusp_pow_eq_mul p X A V hV c t _ hgV)
    obtain ⟨k, ⟨U2, hU2⟩, hk⟩ := CP.exists_eq_period_mul_fixed p X A (w ((t * X.x c * t⁻¹) ^ V.normalCore.index))
      ⟨U ⊓ U1, hU.inter U1.isOpen, fun σ hσ => (hwU σ hσ.1 _ hgV).2.symm.trans (hU1 σ hσ.2 w hwc hwa)⟩
    obtain ⟨r, hr⟩ := AbsoluteGrothendieck.CrossedProductTowers.OM.exists_algebraMap_eq_of_fixed_by_open U2 U2.isOpen k hU2
    exact ⟨r, by rw [hr, ← hk, ← hg]⟩
  have hpow : (V.normalCore.index : ℂ_[p]) * w (t * e (Multiplicative.ofAdd b) * t⁻¹) = GaussFieldAbelConverse.zc p b * φ t := by
    rw [← hlin t b]
    have h5 : t * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * b)) * t⁻¹ =
        (t * e (Multiplicative.ofAdd b) * t⁻¹) ^ V.normalCore.index := by
      rw [conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    rw [h5, additive_on_subgroup_map_pow₂ hwa hyV]
  have hm : (V.normalCore.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hm0
  refine ⟨algebraMap ℚ_[p] (Qb p) (b : ℚ_[p]) * r / V.normalCore.index, ?_⟩
  have hb : algebraMap (Qb p) ℂ_[p] (algebraMap ℚ_[p] (Qb p) (b : ℚ_[p])) = GaussFieldAbelConverse.zc p b := by
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) ℂ_[p]]
    rfl
  rw [map_div₀, map_mul, hb, map_natCast, ← mul_div_assoc, eq_div_iff hm, mul_comm, hpow, hr]
  ring

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.Md
end
