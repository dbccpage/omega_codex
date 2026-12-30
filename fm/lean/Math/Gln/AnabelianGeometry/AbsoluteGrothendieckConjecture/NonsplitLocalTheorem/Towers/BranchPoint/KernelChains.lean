import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.InertiaRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ConjugateTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.LatticeScaling

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chainOpenNormalCofinal_of_in₂ (h : In p) : ChainOpenNormalCofinal p := by
  intro X A V
  refine ⟨fun W hV hW => isOpen_le_normal_of_kernelChain hV hW, fun M z hMV hF hL hA N hN => ?_⟩
  let S := {q : (M : Mod X) × Pt M // q.1.IsFull ∧ q.2.Level ∧ (L0.Pt.Alg q.2) A}
  have key : ∀ q : S, ∃ q' : S, q.1.1.IsModPowerKernel 1 q'.1.1.V := by
    rintro ⟨⟨M0, z0⟩, hF0, hL0, hA0⟩
    obtain ⟨M', z', s, hk, hM', hz', -⟩ := h.h.stepEx X A M0 z0 hA0 1
    obtain ⟨N0, hN0⟩ := ((h.h.step X M0 M' z0 z' s).2.2 hL0).exists
    exact ⟨⟨⟨M', s.pt N0⟩, hM', hN0, AbsoluteGrothendieck.CrossedProductExtension.W77.Sc.sc_alg_scale z' _ N0 hz'⟩, by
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
end AbsoluteGrothendieck.CrossedProductExtension.W82.Md
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weightOneFormsAlgebraicAtCusps_of_in₂ (_h : In p) : WeightOneFormsAlgebraicAtCusps p := by
  intro X A V hV w hw y hyV hy
  obtain ⟨hwc, hwa, U, hU, hwU⟩ := hw
  obtain ⟨c, t, hyc⟩ := hy
  obtain ⟨e, he, he1, hes⟩ := A.marked c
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
    exact AbsoluteGrothendieck.CrossedProductExtension.W80.Ind.ind_lin (AddMonoidHom.mk' (fun a : ℤ_[p] =>
        w (s * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * a)) * s⁻¹)) fun a a' => by
          rw [← hwa _ (hNV (hmem s a)) _ (hNV (hmem s a')), mul_add, ofAdd_add, map_mul]
          congr 1
          group)
      (hwc.comp_continuous hc fun a => hNV (hmem s a)) a
  have hwt : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ s, ∃ s', (u : padicAbsGaloisGroup p) • φ s = φ s' := by
    intro u hu s
    obtain ⟨tu, htu⟩ := hes u
    have hρc : Continuous (A.ρ1 u) := A.cont.comp (continuous_const.prodMk continuous_id)
    have hact := apply_ofAdd_eq_conj_ofAdd_mul e he (A.ρ1 u) hρc tu ((padicCyclotomicChar (u : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])
      (by rw [he1]; exact htu)
    have h1 := (hwU u hu _ (hNV (hmem s 1))).2
    have h2 : A.ρ1 u (s * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * 1)) * s⁻¹) =
        (A.ρ1 u s * tu) * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) *
          ((padicCyclotomicChar (u : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))) * (A.ρ1 u s * tu)⁻¹ := by
      rw [map_mul, map_mul, map_inv, hact]
      have h3 : ((padicCyclotomicChar (u : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) * ((V.normalCore.index : ℤ_[p]) * 1) =
          (V.normalCore.index : ℤ_[p]) * ((padicCyclotomicChar (u : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) := by ring
      rw [h3]
      group
    rw [h2, hlin] at h1
    have hz : GaussFieldAbelConverse.zc p ((padicCyclotomicChar (u : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) ≠ 0 :=
      ((padicCyclotomicChar (u : padicAbsGaloisGroup p)).isUnit.map (GaussFieldAbelConverse.zc p)).ne_zero
    exact ⟨_, (mul_left_cancel₀ hz h1).symm⟩
  have hfin : (Set.range φ).Finite := by
    refine (Set.finite_range (fun q : X.F ⧸ V.normalCore => φ q.out)).subset ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul V.normalCore s
    refine ⟨QuotientGroup.mk s, ?_⟩
    show φ (QuotientGroup.mk s : X.F ⧸ V.normalCore).out = φ s
    rw [hn]
    show w (s * (n : X.F) * _ * (s * (n : X.F))⁻¹) = w (s * _ * s⁻¹)
    have h4 : ∀ E : X.F, s * (n : X.F) * E * (s * (n : X.F))⁻¹ =
        (s * (n : X.F) * s⁻¹) * (s * E * s⁻¹) * (s * (n : X.F) * s⁻¹)⁻¹ := fun E => by group
    rw [h4]
    exact additive_on_subgroup_map_conj hwa (hNV (hNn.conj_mem _ n.2 s)) (hNV (hmem s 1))
  obtain ⟨r, hr⟩ : ∃ r : Qb p, algebraMap (Qb p) ℂ_[p] r = φ t := by
    refine mem_range_algebraMap_of_open_smul_mem _ hfin (φ t) (U ⊓ A.G1) (hU.inter A.G1_open) fun σ hσ => ?_
    obtain ⟨s', hs'⟩ := hwt ⟨σ, (Subgroup.mem_inf.1 hσ).2⟩ (Subgroup.mem_inf.1 hσ).1 t
    exact ⟨s', hs'.symm⟩
  have hpow : (V.normalCore.index : ℂ_[p]) * w (t * e (Multiplicative.ofAdd b) * t⁻¹) = GaussFieldAbelConverse.zc p b * φ t := by
    rw [← hlin t b]
    have h5 : t * e (Multiplicative.ofAdd ((V.normalCore.index : ℤ_[p]) * b)) * t⁻¹ =
        (t * e (Multiplicative.ofAdd b) * t⁻¹) ^ V.normalCore.index := by
      rw [conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    rw [h5, additive_on_subgroup_map_pow₂ hwa hyV]
  have hm : (V.normalCore.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hm0
  refine ⟨algebraMap ℚ_[p] (Qb p) (b : ℚ_[p]) * r / V.normalCore.index, ?_⟩
  rw [map_div₀, map_mul, hr, map_natCast, eq_div_iff hm, mul_comm, hpow,
    ← IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) ℂ_[p]]
  rfl

end
end AbsoluteGrothendieck.CrossedProductExtension.W82.Md
end
