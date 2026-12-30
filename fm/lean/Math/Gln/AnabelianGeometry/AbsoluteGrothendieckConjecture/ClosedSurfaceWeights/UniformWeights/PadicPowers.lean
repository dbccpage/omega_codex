import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Basic

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def intRangePadicInt : Set ℤ_[p] := Set.range (Int.cast : ℤ → ℤ_[p])

theorem denseRange_intRangePadicInt : DenseRange (Subtype.val : intRangePadicInt p → ℤ_[p]) := by
  have h := PadicInt.denseRange_intCast (p := p)
  unfold DenseRange at h ⊢
  rw [Subtype.range_coe]
  exact h

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem u0_pow_index_mem (N : Subgroup F) [N.Normal] (c : F) : c ^ N.index ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_card_eq_one'

theorem u0_ext (hP : ProP p F) (c : F) :
    ∃ ψ : ℤ_[p] → F, Continuous ψ ∧ ∀ n : ℤ, ψ (n : ℤ_[p]) = c ^ n := by
  let _ : UniformSpace F := IsTopologicalGroup.rightUniformSpace F
  have : CompleteSpace F := complete_of_compact
  let f : intRangePadicInt p → F := fun a => c ^ (a.2.choose)
  have hfv : ∀ a : intRangePadicInt p, ((a.2.choose : ℤ) : ℤ_[p]) = a := fun a => a.2.choose_spec
  have hf : UniformContinuous f := by
    rw [UniformContinuous, uniformity_eq_comap_nhds_one' F, tendsto_comap_iff,
      Metric.uniformity_basis_dist.tendsto_left_iff]
    intro U hU
    obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1V
    let N' : Subgroup F := N.toOpenSubgroup.toSubgroup
    have hNo : IsOpen (N' : Set F) := N.toOpenSubgroup.isOpen'
    have hNn : N'.Normal := N.isNormal'
    have hNU : ∀ x ∈ N', x ∈ U := fun x hx => hVU (hN hx)
    obtain ⟨m, hm⟩ := hP N' hNo hNn
    have hcN : c ^ (p ^ m) ∈ N' := hm ▸ u0_pow_index_mem N' c
    refine ⟨(p : ℝ) ^ (-(m : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, ?_⟩
    rintro ⟨a, b⟩ hab
    simp only [Set.mem_ofPred_eq] at hab
    apply hNU
    show f b * (f a)⁻¹ ∈ N'
    simp only [f]
    rw [← zpow_sub]
    have hd : (p ^ m : ℤ) ∣ (b.2.choose - a.2.choose) := by
      apply PadicInt.norm_int_le_pow_iff_dvd.mp
      push_cast
      rw [hfv, hfv, ← dist_eq_norm, dist_comm]
      exact le_of_lt hab
    obtain ⟨j, hj⟩ := hd
    rw [hj, zpow_mul]
    apply Subgroup.zpow_mem
    have : c ^ ((p : ℤ) ^ m) = c ^ (p ^ m) := by
      rw [show ((p : ℤ) ^ m) = ((p ^ m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [this]
    exact hcN
  refine ⟨(IsUniformInducing.isDenseInducing (isUniformInducing_val (intRangePadicInt p)) (denseRange_intRangePadicInt p)).extend f,
    (uniformContinuous_uniformly_extend (isUniformInducing_val (intRangePadicInt p)) (denseRange_intRangePadicInt p) hf).continuous,
    ?_⟩
  intro n
  have h := uniformly_extend_of_ind (isUniformInducing_val (intRangePadicInt p)) (denseRange_intRangePadicInt p) hf
    ⟨(n : ℤ_[p]), n, rfl⟩
  refine h.trans ?_
  show c ^ (Exists.choose _) = c ^ n
  have hi := (⟨(n : ℤ_[p]), n, rfl⟩ : intRangePadicInt p).2.choose_spec
  rw [Int.cast_inj.mp hi]

theorem exists_padic_power_hom_injective (hP : ProP p F) (hS : Surf p (⊤ : Subgroup F)) (c : F) :
    ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = c ∧
      (∀ x, x ∈ Cyc c ↔ ∃ u, e u = x) ∧ (c ≠ 1 → Function.Injective e) := by
  obtain ⟨ψ, hψc, hψn⟩ := u0_ext p hP c
  have hd := PadicInt.denseRange_intCast (p := p)
  have hadd : ∀ x y : ℤ_[p], ψ (x + y) = ψ x * ψ y := by
    intro x y
    refine hd.induction_on₂ (p := fun x y => ψ (x + y) = ψ x * ψ y) ?_ ?_ x y
    · exact isClosed_eq (hψc.comp (continuous_fst.add continuous_snd))
        ((hψc.comp continuous_fst).mul (hψc.comp continuous_snd))
    · intro a b
      show ψ ((a : ℤ_[p]) + (b : ℤ_[p])) = ψ a * ψ b
      rw [← Int.cast_add, hψn, hψn, hψn, zpow_add]
  have h0 : ψ 0 = 1 := by simpa using hψn 0
  let e : Multiplicative ℤ_[p] →* F :=
    { toFun := fun u => ψ (Multiplicative.toAdd u)
      map_one' := by simp only [toAdd_one]; exact h0
      map_mul' := fun u v => by simp only [toAdd_mul]; exact hadd _ _ }
  have he : ∀ u, e u = ψ (Multiplicative.toAdd u) := fun u => rfl
  refine ⟨e, hψc.comp continuous_toAdd, ?_, ?_, ?_⟩
  · rw [he, toAdd_ofAdd]
    simpa using hψn 1
  · intro x
    constructor
    · intro hx
      have hK : IsClosed (Set.range ψ) := (isCompact_range hψc).isClosed
      have hsub : ((Subgroup.zpowers c : Subgroup F) : Set F) ⊆ Set.range ψ := by
        intro y hy
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        exact ⟨n, hψn n⟩
      have hx' : x ∈ closure ((Subgroup.zpowers c : Subgroup F) : Set F) := by
        rw [← Subgroup.topologicalClosure_coe]
        exact hx
      obtain ⟨u, rfl⟩ := (hK.closure_subset_iff.mpr hsub) hx'
      exact ⟨Multiplicative.ofAdd u, rfl⟩
    · rintro ⟨u, rfl⟩
      rw [he]
      refine hd.induction_on (p := fun y => ψ y ∈ Cyc c) _ ?_ ?_
      · exact (Subgroup.isClosed_topologicalClosure (Subgroup.zpowers c)).preimage hψc
      · intro n
        show ψ n ∈ Cyc c
        rw [hψn]
        exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers c n)
  · intro hc1
    rw [injective_iff_map_eq_one]
    intro u hu
    by_contra hu1
    set w := Multiplicative.toAdd u with hw
    have hw0 : w ≠ 0 := by
      intro h
      apply hu1
      rw [← ofAdd_toAdd u, ← hw, h, ofAdd_zero]
    have hψw : ψ w = 1 := hu
    have hzw : ∀ x : ℤ_[p], ψ (x * w) = 1 := by
      intro x
      refine hd.induction_on (p := fun x => ψ (x * w) = 1) x ?_ ?_
      · exact isClosed_eq (hψc.comp (continuous_id.mul continuous_const)) continuous_const
      · intro n
        show ψ ((n : ℤ_[p]) * w) = 1
        have h1 : ψ ((n : ℤ_[p]) * w) = e (Multiplicative.ofAdd w ^ n) := by
          rw [← ofAdd_zsmul, zsmul_eq_mul]
          rfl
        rw [h1, map_zpow, he, toAdd_ofAdd, hψw, one_zpow]
    have hmul : (((PadicInt.unitCoeff hw0)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w = (p : ℤ_[p]) ^ w.valuation := by
      have h := PadicInt.unitCoeff_spec hw0
      calc (((PadicInt.unitCoeff hw0)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w
          = (((PadicInt.unitCoeff hw0)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
              (((PadicInt.unitCoeff hw0 : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ w.valuation) :=
            congrArg (fun t => (((PadicInt.unitCoeff hw0)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * t) h
        _ = (p : ℤ_[p]) ^ w.valuation := by rw [← mul_assoc, Units.inv_mul, one_mul]
    have hcp : c ^ (p ^ w.valuation) = 1 := by
      have h3 := hψn ((p ^ w.valuation : ℕ) : ℤ)
      rw [zpow_natCast] at h3
      rw [← h3]
      have h2 : (((p ^ w.valuation : ℕ) : ℤ) : ℤ_[p]) = (p : ℤ_[p]) ^ w.valuation := by push_cast; ring
      rw [h2, ← hmul]
      exact hzw _
    obtain ⟨g, a, b, hSS⟩ := hS
    exact hc1 (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.torsion_eq_one_of_pow_eq_one_of_surfSys p hP hSS c _
      (pow_pos (Fact.out : p.Prime).pos _) hcp)

end

theorem existsPadicPowerHom_holds : existsPadicPowerHom p := by
  intro F _ _ _ _ _ _ hP hS c
  exact exists_padic_power_hom_injective p hP hS c

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
