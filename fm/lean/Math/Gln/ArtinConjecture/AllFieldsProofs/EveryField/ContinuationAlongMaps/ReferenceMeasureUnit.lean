import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA ArtinAllFields.EF IsLocalRing

section
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : PField p} [FiniteDimensional ℚ_[p] K]
  {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]
  [Algebra (Loc.Z2 p) Λ]

theorem isCont_referenceFunction_maximalIdeal (w : Fin N → ℤ) : Op.IsCont (maximalIdeal Λ) (An.ref (K := K) Λ w) := by
  classical
  have open_iw : IsOpen (An.iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) := An.isOpen_iwahori₇
  have isClosed_iwasawaFunctions : IsClosed (An.iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) := (An.iwahoriSubgroup₈ K N).isClosed_of_isOpen open_iw
  have cpt : IsCompact (Vec.cpt K N) := by
    obtain ⟨U, -, -, h⟩ := Vec.exists_subgroup_cpt (K := K) (N := N)
    exact h
  refine ⟨HasCompactSupport.of_support_subset_isCompact cpt fun x hx => ?_, fun e => ?_⟩
  · by_contra hc
    apply hx
    have : x ∉ An.iwahoriSubgroup₈ K N := fun m => hc (An.Circ.iw_le_cptG m)
    simp [An.ref, this]
  have cyc_cont : ∀ z : K, z ≠ 0 → ContinuousAt (fun z : K => Op.cyc z) z := by
    intro z hz
    have hn : Algebra.norm ℚ_[p] z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
    have hc : Continuous (fun z : K => Algebra.norm ℚ_[p] z) := by
      have b := Module.finBasis ℚ_[p] K
      simp_rw [Algebra.norm_eq_matrix_det b]
      exact (LinearMap.continuous_of_finiteDimensional (Algebra.leftMulMatrix b).toLinearMap).matrix_det
    have key : ∀ y : K, Algebra.norm ℚ_[p] y ≠ 0 →
        ((Op.cyc y : ℤ_[p]) : ℚ_[p]) = Algebra.norm ℚ_[p] y / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] y).valuation := by
      intro y hy
      refine Function.invFun_eq (f := fun z : ℤ_[p] => (z : ℚ_[p])) ⟨⟨_, ?_⟩, rfl⟩
      rw [norm_div, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hy]
      exact div_le_one_of_le₀ le_rfl (by positivity)
    have hv : ∀ᶠ y in nhds z, (Algebra.norm ℚ_[p] y).valuation = (Algebra.norm ℚ_[p] z).valuation ∧ Algebra.norm ℚ_[p] y ≠ 0 := by
      filter_upwards [Metric.tendsto_nhds.1 hc.continuousAt ‖Algebra.norm ℚ_[p] z‖ (norm_pos_iff.2 hn)] with y hy
      rw [dist_eq_norm] at hy
      have hh := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne
      rw [sub_add_cancel, max_eq_right hy.le] at hh
      have hy0 : Algebra.norm ℚ_[p] y ≠ 0 := norm_ne_zero_iff.1 (hh.trans_ne (norm_ne_zero_iff.2 hn))
      rw [Padic.norm_eq_zpow_neg_valuation hy0, Padic.norm_eq_zpow_neg_valuation hn] at hh
      have := zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one) hh
      exact ⟨neg_injective this, hy0⟩
    have hcoe : Topology.IsEmbedding (fun z : ℤ_[p] => (z : ℚ_[p])) := Topology.IsEmbedding.subtypeVal
    refine (hcoe.isInducing.tendsto_nhds_iff).2 ?_
    have ev : (fun y : K => Algebra.norm ℚ_[p] y / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] z).valuation)
        =ᶠ[nhds z] fun y => ((Op.cyc y : ℤ_[p]) : ℚ_[p]) := by
      filter_upwards [hv] with y hy
      rw [key y hy.2, hy.1]
    exact ((hc.div_const _).continuousAt.congr ev).tendsto
  have minor : ∀ x ∈ An.iwahoriSubgroup₈ K N, ∀ i : Fin N,
      ((x⁻¹ : GL (Fin N) K).1.submatrix (Fin.castLE (i.2 : i.1 + 1 ≤ N)) (Fin.castLE (i.2 : i.1 + 1 ≤ N))).det ≠ 0 := by
    intro x hx i
    have hy := (An.iwahoriSubgroup₈ K N).inv_mem hx
    have := An.mem_iwahori_iff₆.1 hy
    have hdiag := fun j => An.norm_diag hy j
    have : IsUltrametricDist K := Vec.CoefficientExtension₂.ultra K
    set A := (x⁻¹ : GL (Fin N) K).1.submatrix (Fin.castLE (i.2 : i.1 + 1 ≤ N)) (Fin.castLE (i.2 : i.1 + 1 ≤ N)) with hA
    have le : ∀ a b, ‖A a b‖ ≤ 1 := fun a b => (An.mem_iwahori_iff₆.1 hy).1.1 _ _
    have d : ∀ a, ‖A a a‖ = 1 := fun a => hdiag _
    have lt : ∀ a b, b < a → ‖A a b‖ < 1 := fun a b h => (An.mem_iwahori_iff₆.1 hy).2 _ _ (by simpa using h)
    have others : ∀ σ : Equiv.Perm (Fin (i.1 + 1)), σ ≠ 1 → ∏ a, ‖A (σ a) a‖ < 1 := by
      intro σ hσ
      obtain ⟨a, ha⟩ : ∃ a, a < σ a := by
        by_contra h
        push Not at h
        apply hσ
        ext a
        induction a using WellFoundedLT.induction with
        | _ a ih =>
          rcases (h a).lt_or_eq with l | l
          · exact absurd (σ.injective (Fin.ext (ih _ l))) l.ne
          · simp [l]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (lt _ _ ha) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => le _ _)
    intro h0
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin (i.1 + 1))))] at h0
    have h1 : ‖∏ a, A a a‖ = 1 := by simp [norm_prod, d]
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply] at h0
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at h1
    obtain ⟨σ, hσ, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le
      ((Finset.univ : Finset (Equiv.Perm (Fin (i.1 + 1)))).erase 1) fun σ => Equiv.Perm.sign σ • ∏ a, A (σ a) a
    rcases ((Finset.univ : Finset (Equiv.Perm (Fin (i.1 + 1)))).erase 1).eq_empty_or_nonempty with h | h
    · simp [h] at h1
    · have := others σ (Finset.ne_of_mem_erase (hσ h))
      rw [h1] at hle
      have hs : ‖Equiv.Perm.sign σ • ∏ a, A (σ a) a‖ = ∏ a, ‖A (σ a) a‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s <;> simp [s, norm_prod]
      linarith
  have pm : (p : Λ) ∈ maximalIdeal Λ := PComplete.mem_maximalIdeal p Λ
  set φ : ℤ_[p] →+* Λ ⧸ maximalIdeal Λ ^ e :=
    (Ideal.Quotient.mk _).comp ((algebraMap (Loc.Z2 p) Λ).comp Vec.toUnramifiedQuadraticIntegers) with hφ
  have φnear : ∀ a : ℤ_[p], ∀ᶠ b in nhds a, φ b = φ a := by
    intro a
    filter_upwards [Metric.ball_mem_nhds a (ε := (p : ℝ) ^ (-e : ℤ)) (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)] with b hb
    rw [Metric.mem_ball, dist_eq_norm] at hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 hb.le)
    refine sub_eq_zero.1 ?_
    rw [← map_sub, ← hc, hφ]
    simp only [RingHom.comp_apply, map_mul, map_pow, map_natCast]
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal Λ ^ e)) p, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow pm e), mul_zero]
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases hx : x ∈ An.iwahoriSubgroup₈ K N
  swap
  · filter_upwards [isClosed_iwasawaFunctions.isOpen_compl.mem_nhds hx] with y hy
    have hy' : y ∉ An.iwahoriSubgroup₈ K N := hy
    simp [An.ref, hx, hy']
  have each : ∀ i : Fin N, ∀ k : ℤ, ∀ᶠ y in nhds x,
      φ (Op.cyc (((y⁻¹ : GL (Fin N) K).1.submatrix (Fin.castLE (i.2 : i.1 + 1 ≤ N)) (Fin.castLE (i.2 : i.1 + 1 ≤ N))).det ^ k)) =
      φ (Op.cyc (((x⁻¹ : GL (Fin N) K).1.submatrix (Fin.castLE (i.2 : i.1 + 1 ≤ N)) (Fin.castLE (i.2 : i.1 + 1 ≤ N))).det ^ k)) := by
    intro i k
    have hm := minor x hx i
    have hd : ContinuousAt (fun y : GL (Fin N) K =>
        ((y⁻¹ : GL (Fin N) K).1.submatrix (Fin.castLE (i.2 : i.1 + 1 ≤ N)) (Fin.castLE (i.2 : i.1 + 1 ≤ N))).det) x :=
      (Units.continuous_coe_inv.matrix_submatrix _ _).matrix_det.continuousAt
    exact ((cyc_cont _ (zpow_ne_zero k hm)).tendsto.comp (hd.zpow₀ k (.inl hm)).tendsto).eventually (φnear _)
  filter_upwards [open_iw.mem_nhds hx, Filter.eventually_all.2 fun i : Fin N => each i (w i + i - if h : i.1 + 1 < N then w ⟨_, h⟩ + i + 1 else 0)] with y hy he
  simp only [Function.comp_apply, An.ref, if_pos hx, if_pos (show y ∈ An.iwahoriSubgroup₈ K N from hy), map_prod]
  exact Finset.prod_congr rfl fun i _ => he i
end

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : PField p} [FiniteDimensional ℚ_[p] K] {Λ : Type} [CommRing Λ] [Algebra (Loc.Z2 p) Λ]

theorem referenceFunction_support (w : Fin N → ℤ) : Function.support (An.ref (K := K) Λ w) ⊆ Vec.cpt K N := by
  intro x hx
  by_contra hc
  apply hx
  have : x ∉ An.iwahoriSubgroup₈ K N := fun m => hc (An.Circ.iw_le_cptG m)
  simp [An.ref, this]

omit [FiniteDimensional ℚ_[p] K] [Algebra (Loc.Z2 p) Λ] in
theorem cyc_one : Op.cyc (1 : K) = 1 := by
  have e : (Algebra.norm ℚ_[p]) (1 : K) / (p : ℚ_[p]) ^ ((Algebra.norm ℚ_[p]) (1 : K)).valuation = ((1 : ℤ_[p]) : ℚ_[p]) := by
    simp
  unfold Op.cyc
  rw [e]
  exact Function.leftInverse_invFun (fun a b h => PadicInt.ext h) 1

omit [NeZero N] [FiniteDimensional ℚ_[p] K] in
theorem referenceFunction_apply_one (w : Fin N → ℤ) : An.ref (K := K) Λ w 1 = 1 := by
  simp only [An.ref, one_mem, if_true, inv_one, Units.val_one]
  rw [Finset.prod_eq_one, map_one]
  intro i _
  rw [Matrix.submatrix_one _ (Fin.castLE_injective _), Matrix.det_one]
  simp [An.cycPow, cyc_one]

theorem exists_isUnit_mu_referenceFunction [Fact (7 ≤ p)] {𝔈 : Loc.Curve p} [IsLocalRing Λ]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] (F : Loc.Model 𝔈 K) (s : Bool) {G : Type}
    [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Vec.Site K E) (w : Fin N → ℤ) :
    ∃ α, IsUnit (Op.mu F s S Λ (algebraMap Λ (E.𝔸 Λ) ∘ An.ref Λ w) α) :=
  An.mu_unit (isCont_referenceFunction_maximalIdeal w) (referenceFunction_support w) (x := 1) (by rw [referenceFunction_apply_one]; exact isUnit_one)

end ArtinAllFieldsProofs.OverconvergentValueMap
