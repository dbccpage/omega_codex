import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Unconditional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ValueGroup

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.GaussFieldBase Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem gl_isAlg {CC : Type} [Field CC] (K : Subfield CC) (s : CC) :
    isAlgebraicOverSubfield K s ↔ IsAlgebraic K s := by
  constructor
  · rintro ⟨q, h0, h1, h2⟩
    obtain ⟨Q, hQ⟩ := (mem_lifts (f := algebraMap K CC) q).1
      ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, h1 n⟩, rfl⟩)
    refine ⟨Q, ?_, ?_⟩
    · rintro rfl
      exact h0 (by rw [← hQ, Polynomial.map_zero])
    · rw [aeval_def, ← eval_map, hQ, h2]
  · rintro ⟨Q, h0, h1⟩
    refine ⟨Q.map (algebraMap K CC), (Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 h0,
      fun n => ?_, ?_⟩
    · rw [coeff_map]; exact (Q.coeff n).2
    · rw [eval_map, ← aeval_def, h1]

theorem gl_val {g : ℕ} (G : GaussField₂ p g) (t : G.CC) : ∃ z : ℂ_[p], ‖z‖ = ‖t‖ := by
  by_cases ht : t = 0
  · exact ⟨0, by rw [ht, norm_zero, norm_zero]⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hcl : t ∈ closure {s : G.CC | isAlgebraicOverSubfield G.FF s} := by rw [G.dense]; trivial
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 hcl ‖t‖ (norm_pos_iff.2 ht)
  rw [dist_eq_norm] at hab
  have hba : ‖b‖ = ‖t‖ := by
    have h1 : ‖b - t‖ ≠ ‖t‖ := by rw [norm_sub_rev]; exact hab.ne
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
    rw [sub_add_cancel, max_eq_right (by rw [norm_sub_rev]; exact hab.le)] at this
    exact this
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero] at hba; exact ht (norm_eq_zero.1 hba.symm)
  obtain ⟨c, hc, e⟩ := exists_norm_eq_of_mem_adjoin_simple G.FF (gaussField_isClosed_FF G)
    ⟨(p : G.CC)⁻¹, G.FF.inv_mem (natCast_mem _ p), by rw [norm_inv, G.norm_p, inv_inv]; exact hp1⟩
    b ((gl_isAlg _ _).1 hb).isIntegral G.C' G.C'_alg
    (fun a ha ha0 => exists_norm_eq_constant_of_mem_FF0 (gaussFieldSettingZero G) ha ha0) b
    (IntermediateField.mem_adjoin_simple_self _ b) hb0
  obtain ⟨z, rfl⟩ := (G.memIffMemRangeEmbedding c).1 hc
  exact ⟨z, by rw [← hba, e, G.io_norm]⟩

theorem gl_root_dist {m : ℕ} (hm : ¬ p ∣ m) {ζ : ℂ_[p]} (h : ζ ^ m = 1) (h1 : ζ ≠ 1) : ‖ζ - 1‖ = 1 := by
  have hm0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  have hn : ‖ζ‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0).1 this
  have hle : ‖ζ - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [hn, norm_neg, norm_one, max_self])
  refine le_antisymm hle ?_
  have hs : ∑ i ∈ Finset.range m, ζ ^ i = 0 := by
    have := geom_sum_mul ζ m
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have hm1 : ‖(m : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm
  have e : (m : ℂ_[p]) = ∑ i ∈ Finset.range m, (1 - ζ ^ i) := by
    rw [Finset.sum_sub_distrib, hs]; simp
  rw [← hm1, e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [norm_sub_rev, ← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_pow, hn, one_pow]

theorem gl_units (n : ℕ) : ∃ T : Finset ℂ_[p], T.card = n ∧ ∀ x ∈ T, ‖x‖ = 1 ∧
    (∀ u : padicInertiaSubgroup p, (u : padicAbsGaloisGroup p) • x = x) ∧ ∀ y ∈ T, x ≠ y → ‖x - y‖ = 1 := by
  classical
  have hp : p.Prime := Fact.out
  set m := p * n + 1 with hmdef
  have hm : ¬ p ∣ m := fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right p n)).1 h))
  have hm0 : 0 < m := Nat.succ_pos _
  have hnm : n ≤ m := by rw [hmdef]; nlinarith [hp.one_lt]
  have : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  have hζ' : IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] ζ) m :=
    hζ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  set z := algebraMap (PadicAlgCl p) ℂ_[p] ζ with hz
  have hn : ‖z‖ = 1 := by
    have := congrArg norm hζ'.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0.ne').1 this
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨(Finset.range n).image fun i => z ^ i, ?_, fun x hx => ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact hζ'.pow_inj ((Finset.mem_range.1 hi).trans_le hnm) ((Finset.mem_range.1 hj).trans_le hnm) e
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨by rw [norm_pow, hn, one_pow], fun u => ?_, fun y hy hne => ?_⟩
    · rw [padicAbsGalois_smul_def, map_pow]
      congr 1
      show (u : padicAbsGaloisGroup p) • ((ζ : PadicAlgCl p) : ℂ_[p]) = (ζ : ℂ_[p])
      rw [padicAbsGalois_smul_coe, padicInertiaSubgroup_fix_K0 u ζ
        (IntermediateField.subset_adjoin _ _ ⟨m, hm0, hm, hζ.pow_eq_one⟩)]
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have hj0 : z ^ j ≠ 0 := pow_ne_zero _ hz0
      have e : z ^ i - z ^ j = (z ^ i / z ^ j - 1) * z ^ j := by field_simp
      rw [e, norm_mul, norm_pow, hn, one_pow, mul_one]
      refine gl_root_dist hm ?_ fun h => hne ((div_eq_one_iff_eq hj0).1 h)
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul, hζ'.pow_eq_one]
      simp

theorem gl_map_open {Γ W : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [T2Space W] (f : Γ →* W) (hf : Continuous f)
    (hr : IsOpen ((f.range : Subgroup W) : Set W)) (H : Subgroup Γ) (hH : IsOpen (H : Set Γ)) :
    IsOpen ((H.map f : Subgroup W) : Set W) := by
  have hfin : Finite (Γ ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have hHi : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hc : IsClosed ((H.map f : Subgroup W) : Set W) := by
    rw [Subgroup.coe_map]
    exact ((H.isClosed_of_isOpen hH).isCompact.image hf).isClosed
  have h1 : ((H.map f).subgroupOf f.range).FiniteIndex := by
    refine ⟨?_⟩
    have h2 : (H.map f).relIndex f.range ≠ 0 := by
      rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]
      exact (Subgroup.finiteIndex_of_le (le_sup_left : H ≤ H ⊔ f.ker)).index_ne_zero
    exact h2
  have h3 : IsClosed (((H.map f).subgroupOf f.range : Subgroup f.range) : Set f.range) := by
    rw [Subgroup.coe_subgroupOf]
    exact hc.preimage continuous_subtype_val
  have h4 := Subgroup.isOpen_of_isClosed_of_finiteIndex _ h3
  have h5 := hr.isOpenMap_subtype_val _ h4
  convert h5 using 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨f x, x, rfl⟩, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem gl_faith (u : padicInertiaSubgroup p) (h : ∀ x : ℂ_[p], (u : padicAbsGaloisGroup p) • x = x) : u = 1 := by
  refine Subtype.ext (AlgEquiv.ext fun a => ?_)
  have h1 := h (a : ℂ_[p])
  rw [padicAbsGalois_smul_coe] at h1
  exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective h1

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
