import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.FinitePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
section
open Set Filter Topology Polynomial
set_option linter.unusedSectionVars false
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
theorem schur_gen {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) (hs : Smooth π)
    (hi : Irred π) (T : Module.End ℂ V) (hT : ∀ h, T * π h = π h * T) : ∃ c : ℂ, T = c • 1 := by
  classical
  by_contra hc
  push Not at hc
  have := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have cm : ∀ (c : ℂ) h y, (T - c • 1) (π h y) = π h ((T - c • 1) y) := fun c h y => by
    have := LinearMap.congr_fun (hT h) y
    simp only [Module.End.mul_apply] at this
    simp [this]
  have inj : ∀ c : ℂ, Function.Injective (T - c • 1 : Module.End ℂ V) := fun c => by
    rcases hi.2 (LinearMap.ker (T - c • 1)) (fun h y hy => by
      rw [LinearMap.mem_ker] at hy ⊢; rw [cm, hy, map_zero]) with h | h
    · exact LinearMap.ker_eq_bot.1 h
    · exact absurd (sub_eq_zero.1 (LinearMap.ker_eq_top.1 h)) (hc c)
  have sur : ∀ c : ℂ, Function.Surjective (T - c • 1 : Module.End ℂ V) := fun c => by
    rcases hi.2 (LinearMap.range (T - c • 1)) (fun h y hy => by
      obtain ⟨z, rfl⟩ := hy; exact ⟨_, cm c h z⟩) with h | h
    · exact absurd (sub_eq_zero.1 (LinearMap.range_eq_bot.1 h)) (hc c)
    · exact LinearMap.range_eq_top.1 h
  have lin : ∀ c : ℂ, aeval T (X - C c) = T - c • 1 := fun c => by
    simp [Algebra.algebraMap_eq_smul_one]
  have pinj : ∀ p : ℂ[X], p ≠ 0 → Function.Injective (aeval T p) := by
    intro p
    induction h : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ k ih =>
      intro hp
      by_cases h0 : p.degree = 0
      · rw [eq_C_of_degree_eq_zero h0] at hp ⊢
        intro a b e
        simpa [Algebra.algebraMap_eq_smul_one, smul_right_inj (C_ne_zero.1 hp)] using e
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p h0
        obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hc
        have hq : q ≠ 0 := right_ne_zero_of_mul hp
        rw [map_mul, lin]
        refine (inj c).comp (ih q.natDegree ?_ q rfl hq)
        rw [← h, natDegree_mul (X_sub_C_ne_zero c) hq, natDegree_X_sub_C]; omega
  choose y hy using fun c => sur c x
  have li : LinearIndependent ℂ y := by
    refine linearIndependent_iff'.2 fun s m hm i hi => ?_
    let p : ℂ[X] := ∑ i ∈ s, C (m i) * ∏ j ∈ s.erase i, (X - C j)
    have h1 : aeval T p x = aeval T (∏ j ∈ s, (X - C j)) (∑ i ∈ s, m i • y i) := by
      simp only [p, map_sum, LinearMap.sum_apply, map_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← s.prod_erase_mul _ hi, map_mul, map_mul, lin, Module.End.mul_apply, Module.End.mul_apply, hy]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hm, map_zero] at h1
    have p0 : p = 0 := by
      by_contra h; exact hx (pinj p h (by rw [h1, map_zero]))
    have := congrArg (eval i) p0
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at this
    rw [Finset.sum_eq_single i (fun j hj hji => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, hi⟩) (sub_self i), mul_zero])
      (fun h => absurd hi h)] at this
    exact (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (Finset.ne_of_mem_erase hj).symm)
  have cnt : (range fun h => π h x).Countable := by
    obtain ⟨s, s1, s2⟩ := TopologicalSpace.countable_cover_nhds (f := fun h => {k | π k x = π h x})
      fun h => by
        have c : Continuous fun k : H => h⁻¹ * k := by fun_prop
        filter_upwards [c.continuousAt.preimage_mem_nhds ((hs x).mem_nhds (by simp))] with k hk
        have hk : π (h⁻¹ * k) x = x := hk
        conv_rhs => rw [← hk, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    refine (s1.image fun h => π h x).mono ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨h, hh, e⟩ := mem_iUnion₂.1 (s2.symm ▸ mem_univ k)
    exact ⟨h, hh, e.symm⟩
  have sp : Submodule.span ℂ (range fun h => π h x) = ⊤ := by
    rcases hi.2 (Submodule.span ℂ (range fun h => π h x)) (fun h z hz => by
      refine (Submodule.span_le (p := Submodule.comap (π h) (Submodule.span ℂ (range fun h => π h x)))).2 ?_ hz
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨h * k, by simp⟩) with h | h
    · exact absurd ((Submodule.eq_bot_iff _).1 h x (Submodule.subset_span ⟨1, by simp⟩)) hx
    · exact h
  have r1 := li.cardinal_le_rank
  have r2 := rank_span_le (R := ℂ) (range fun h => π h x)
  rw [sp, rank_top] at r2
  have r3 := (r1.trans r2).trans (Cardinal.mk_le_aleph0_iff.2 cnt.to_subtype)
  rw [Cardinal.mk_complex] at r3
  exact absurd r3 (not_le.2 Cardinal.aleph0_lt_continuum)
theorem inSchur (F : Type) [Field F] [NumberField F] : InSchur F := fun _ _ _ _ δ g hg =>
  schur_gen δ.π δ.smooth δ.irr _ fun h => by rw [← map_mul, ← map_mul, hg]
end WhittakerFunctionals
end
section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
theorem inBruhat : InBruhat := by
  intro H _ _ _ _ _ _ _ _ N hN ν hν hr
  have := locallyCompactSpace_closed_subgroup hN
  let K := compactCovering H
  have hf : ∀ k, ∃ f : C(H, ℝ), EqOn f 1 (K k) ∧ EqOn f 0 ∅ ∧ HasCompactSupport f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
    fun k => exists_continuous_one_zero_of_isCompact (isCompact_compactCovering H k) isClosed_empty
      (disjoint_empty _)
  choose f f1 _f2 fc f01 using hf
  let F : ℕ → H → ℝ := fun k x => ∫ a : N, f k (a.1 * x) ∂ν
  have cs : ∀ k x, HasCompactSupport fun a : N => f k (a.1 * x) := fun k x =>
    (fc k).comp_isClosedEmbedding ((Homeomorph.mulRight x).isClosedEmbedding.comp
      hN.isClosedEmbedding_subtypeVal)
  have ct : ∀ k x, Continuous fun a : N => f k (a.1 * x) := fun k x => by fun_prop
  have Fc : ∀ k, Continuous (F k) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨s, hs, hx⟩ := exists_compact_mem_nhds x
    refine (continuousOn_integral_of_compact_support (μ := ν) (f := fun x (a : N) => f k (a.1 * x)) (s := s)
      (hN.isClosedEmbedding_subtypeVal.isCompact_preimage ((fc k).isCompact.mul hs.inv))
      (Continuous.continuousOn (by fun_prop)) fun p a hp ha => ?_).continuousAt hx
    by_contra h
    exact ha ⟨_, subset_tsupport _ h, p⁻¹, by simpa using hp, by simp⟩
  have Fi : ∀ k (a : N) x, F k (a.1 * x) = F k x := fun k a x => by
    simpa [F, mul_assoc] using integral_mul_right_eq_self (μ := ν) (fun b : N => f k (b.1 * x)) a
  have F0 : ∀ k x, 0 ≤ F k x := fun k x => integral_nonneg fun a => (f01 k _).1
  have Fb : ∀ k, ∃ M, 1 ≤ M ∧ ∀ x, F k x ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := ((fc k).isCompact.image (Fc k)).bddAbove
    refine ⟨max 1 M, le_max_left _ _, fun x => ?_⟩
    by_cases h : ∃ a : N, f k (a.1 * x) ≠ 0
    · obtain ⟨a, ha⟩ := h
      rw [← Fi k a]
      exact (hM ⟨_, subset_tsupport _ ha, rfl⟩).trans (le_max_right _ _)
    · push Not at h
      simp [F, h]
  choose M M1 M2 using Fb
  let c : ℕ → ℝ := fun k => (1 / 2) ^ k / M k
  have Mp : ∀ k, 0 < M k := fun k => one_pos.trans_le (M1 k)
  have cp : ∀ k, 0 < c k := fun k => div_pos (by positivity) (Mp k)
  have b1 : ∀ k y, 0 ≤ y → y ≤ M k → ‖c k * y‖ ≤ (1 / 2) ^ k := fun k y h0 h1 => by
    rw [Real.norm_of_nonneg (mul_nonneg (cp k).le h0)]
    calc c k * y ≤ c k * M k := mul_le_mul_of_nonneg_left h1 (cp k).le
      _ = _ := div_mul_cancel₀ _ (Mp k).ne'
  have bf : ∀ k x, ‖c k * f k x‖ ≤ (1 / 2) ^ k := fun k x => b1 k _ (f01 k x).1 ((f01 k x).2.trans (M1 k))
  have bF : ∀ k x, ‖c k * F k x‖ ≤ (1 / 2) ^ k := fun k x => b1 k _ (F0 k x) (M2 k x)
  have sg := summable_geometric_two
  let g : H → ℝ := fun x => ∑' k, c k * f k x
  let G : H → ℝ := fun x => ∑' k, c k * F k x
  have gc : Continuous g := continuous_tsum (fun k => by fun_prop) sg bf
  have Gc : Continuous G := continuous_tsum (fun k => continuous_const.mul (Fc k)) sg bF
  have g0 : ∀ x, 0 ≤ g x := fun x => tsum_nonneg fun k => mul_nonneg (cp k).le (f01 k x).1
  have sF : ∀ x, Summable fun k => c k * F k x := fun x => .of_norm_bounded sg (bF · x)
  have Gp : ∀ x, 0 < G x := fun x => by
    obtain ⟨k, hk⟩ := exists_mem_compactCovering x
    refine (sF x).tsum_pos (fun k => mul_nonneg (cp k).le (F0 k x)) k (mul_pos (cp k) ?_)
    exact (ct k x).integral_pos_of_hasCompactSupport_nonneg_nonzero (cs k x) (fun a => (f01 k _).1)
      (x := 1) (by simp [f1 k hk])
  refine ⟨fun x => (g x / G x).toNNReal, continuous_real_toNNReal.comp (gc.div Gc fun x => (Gp x).ne'),
    fun x => ?_⟩
  have Gi : ∀ a : N, G (a.1 * x) = G x := fun a => by simp only [G, Fi]
  have e : ∀ a : N, (((g (a.1 * x) / G (a.1 * x)).toNNReal : ℝ≥0) : ℝ≥0∞) =
      (∑' k, ENNReal.ofReal (c k * f k (a.1 * x))) * (ENNReal.ofReal (G x))⁻¹ := fun a => by
    rw [Gi, ← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (cp k).le (f01 k _).1)
      (.of_norm_bounded sg (bf · _)), ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (Gp x)]
    rfl
  have mk : ∀ k, Measurable fun a : N => ENNReal.ofReal (c k * f k (a.1 * x)) := fun k =>
    (continuous_const.mul (ct k x)).measurable.ennreal_ofReal
  simp only [e]
  rw [lintegral_mul_const _ (Measurable.ennreal_tsum mk), lintegral_tsum fun k => (mk k).aemeasurable]
  have : ∀ k, ∫⁻ a : N, ENNReal.ofReal (c k * f k (a.1 * x)) ∂ν = ENNReal.ofReal (c k * F k x) := fun k => by
    rw [← ofReal_integral_eq_lintegral_ofReal (((ct k x).integrable_of_hasCompactSupport (cs k x)).const_mul _)
      (ae_of_all _ fun a => mul_nonneg (cp k).le (f01 k _).1), integral_const_mul]
  simp only [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (cp k).le (F0 k x)) (sF x)]
  exact ENNReal.mul_inv_cancel (by simpa using Gp x) ENNReal.ofReal_ne_top
end WhittakerFunctionals
end
section
open NumberField IsDedekindDomain Matrix Set MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
theorem mem_of_siegelParabolic_weyl_mem {K : Type} [Field K] {n : ℕ} (S : Subgroup (Sp n K)) (hm : ∀ a, mS a ∈ S) (hn : ∀ b, nS b ∈ S)
    (hw : wSp n K ∈ S) (g : Sp n K) : g ∈ S := by
  classical
  obtain ⟨L, L', D, e⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal g.val.toBlocks₂₁
  let a : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero _ (by rw [TransvectionStruct.det_toMatrix_prod L]; exact one_ne_zero)
  let b : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero _ (by rw [TransvectionStruct.det_toMatrix_prod L']; exact one_ne_zero)
  suffices h : mS (invTranspose a) * g * mS b ∈ S by
    rwa [S.mul_mem_cancel_right (hm _), S.mul_mem_cancel_left (hm _)] at h
  have hc : (mS (invTranspose a) * g * mS b).val.toBlocks₂₁ = diagonal D := by
    rw [← e, Submonoid.coe_mul, Submonoid.coe_mul, ← fromBlocks_toBlocks g.val, siegelLevi_val, siegelLevi_val]
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    have : ((invTranspose a)⁻¹).valᵀ = a.val := transpose_transpose _
    rw [this]; simp [a, b]
  generalize mS (invTranspose a) * g * mS b = h at hc
  obtain ⟨h, hh⟩ := h
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, h = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks h).symm⟩
  obtain rfl : c = diagonal D := hc
  have sy : diagonal D * dᵀ = d * diagonal D := by
    have := SymplecticGroup.mem_iff.1 hh
    simp only [J, fromBlocks_transpose, fromBlocks_multiply, diagonal_transpose] at this
    have := (fromBlocks_inj.1 this).2.2.2
    simpa [add_neg_eq_zero, eq_comm, -diagonal_neg, neg_add_eq_zero] using this
  let β : Sym n K := ⟨diagonal fun i => if D i = 0 then 1 else 0, isSymm_diagonal _⟩
  have u : IsUnit (d * β.1 - diagonal D) := by
    rw [← vecMul_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (vecMulLinear _)).2 fun x hx => ?_
    have hx : ∀ j, (x ᵥ* d) j * (if D j = 0 then 1 else 0) - x j * D j = 0 := fun j => by
      have := congrFun hx j
      simpa [vecMul_sub, ← vecMul_vecMul, β, vecMul_diagonal] using this
    have x0 : ∀ j, D j ≠ 0 → x j = 0 := fun j hj => by simpa [hj] using hx j
    have xc : x ᵥ* diagonal D = 0 := funext fun j => by
      by_cases hj : D j = 0 <;> simp [hj, x0, vecMul_diagonal]
    have xd : x ᵥ* d = 0 := funext fun j => by
      by_cases hj : D j = 0
      · simpa [hj] using hx j
      · change ∑ i, x i * d i j = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : D i = 0
        · have := congrFun (congrFun sy i) j
          simp only [diagonal_mul, mul_diagonal, hi, zero_mul] at this
          simp [(mul_eq_zero.1 this.symm).resolve_right hj]
        · simp [x0 i hi]
    have iu : IsUnit (fromBlocks a b (diagonal D) d) :=
      (isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det hh)
    have := vecMul_injective_iff_isUnit.2 iu (a₁ := Sum.elim 0 x) (a₂ := 0) (by
      simp [vecMul_fromBlocks, xc, xd])
    exact funext fun i => congrFun this (.inr i)
  obtain ⟨a', b', β', e⟩ := exists_bigcell (g := ⟨_, hh⟩ * wSp n K * nS β * wSp n K) (by
    convert u using 1
    simp [wSp_val, siegelUnipotent_val, fromBlocks_multiply, sub_eq_add_neg, add_comm])
  have : (⟨_, hh⟩ : Sp n K) * wSp n K * nS β * wSp n K ∈ S :=
    e ▸ S.mul_mem (S.mul_mem (S.mul_mem (hm _) (hn _)) hw) (hn _)
  rwa [S.mul_mem_cancel_right hw, S.mul_mem_cancel_right (hn _), S.mul_mem_cancel_right hw] at this
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem heis_loc {v : Pl F} {χ : AddChar (Fv F v) Circle} (hc : Continuous χ) (M : Mp n v χ) (x : M.G) :
    ∀ (Φ Φ' : SchwartzBruhatSpace n v) a, Φ'.1 = localHeisenbergAction χ a Φ.1 →
      (M.ω x Φ').1 = localHeisenbergAction χ (a ᵥ* ((M.pr x)⁻¹).val) (M.ω x Φ).1 := by
  let _ : Invertible (2 : Fv F v) := invertibleOfNonzero two_ne_zero
  have eh : ∀ a (Φ : (Fin n → Fv F v) → ℂ), CellEstimates.heis χ a Φ = localHeisenbergAction χ a Φ := fun a Φ => by
    funext x
    rw [CellEstimates.heis, localHeisenbergAction, invOf_eq_inv, inv_mul_eq_div]; rfl
  let P : M.G → Prop := fun x => ∀ (Φ Φ' : SchwartzBruhatSpace n v) a, Φ'.1 = localHeisenbergAction χ a Φ.1 →
      (M.ω x Φ').1 = localHeisenbergAction χ (a ᵥ* ((M.pr x)⁻¹).val) (M.ω x Φ).1
  let T : Subgroup M.G :=
    { carrier := {x | P x}
      one_mem' := fun Φ Φ' a h => by simpa using h
      mul_mem' := fun {x y} hx hy Φ Φ' a h => by
        have := hx _ _ _ (hy Φ Φ' a h)
        simpa only [map_mul, Module.End.mul_apply, _root_.mul_inv_rev, Submonoid.coe_mul, vecMul_vecMul] using this
      inv_mem' := fun {x} hx Φ Φ' a h => by
        let Ψ : SchwartzBruhatSpace n v := ⟨_, GlobalWeilRepresentation.heisenberg_mem_schwartzBruhat hc (a ᵥ* (M.pr x).val) (M.ω x⁻¹ Φ)⟩
        have h1 := hx (M.ω x⁻¹ Φ) Ψ _ rfl
        rw [vecMul_vecMul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, vecMul_one,
          ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, ← h] at h1
        rw [← Subtype.ext h1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_inv, inv_inv]
        rfl }
  have hz : M.zz ∈ T := fun Φ Φ' a h => by
    rw [M.weilRep_central_eq_neg, M.weilRep_central_eq_neg, M.metaplectic_pr_zz_eq_one]
    funext y
    simp [h, localHeisenbergAction]
  have : M.pr x ∈ T.map M.pr := by
    refine mem_of_siegelParabolic_weyl_mem (T.map M.pr) (fun a => ⟨M.mt a, fun Φ Φ' r h => ?_, M.proj_auxMap_eq a⟩)
      (fun b => ⟨M.nt b, fun Φ Φ' r h => ?_, M.proj_unipotentLift b⟩) ⟨M.wt, fun Φ Φ' r h => ?_, M.proj_weylLift⟩ _
    · have k := CellEstimates.weilLevi_heisenberg χ ((M.γψ a.val.det)⁻¹ * (‖a.val.det‖ ^ (1 / 2 : ℝ) : ℝ)) a.val (a⁻¹).val
        (by simp) Φ.1 r
      rw [eh, eh, ← h] at k
      rw [M.proj_auxMap_eq, ← siegelLevi_inv, siegelLevi_val, inv_inv, funext (M.ω_m a Φ'), funext (M.ω_m a Φ)]
      exact k
    · have k := CellEstimates.weilUnipotent_heisenberg χ b.1 b.2 Φ.1 r
      rw [eh, eh, ← h] at k
      have o : ∀ Ψ : SchwartzBruhatSpace n v, (M.ω (M.nt b) Ψ).1 = CellEstimates.omN χ b.1 Ψ.1 := fun Ψ => funext fun y => by
        rw [M.ω_n, CellEstimates.omN, invOf_eq_inv, inv_mul_eq_div, dotProduct_mulVec]
      rw [M.proj_unipotentLift, ← siegelUnipotent_neg₂, siegelUnipotent_val, o, o]
      exact k
    · have k := CellEstimates.weilWeylElement_heisenberg (integralVectorHaar n v) χ M.γ0 Φ.1 r
      rw [eh, eh, ← h] at k
      rw [M.proj_weylLift, wSp_inv_val, funext (M.ω_w Φ'), funext (M.ω_w Φ)]
      exact k
  obtain ⟨y, hy, e⟩ := this
  rcases M.eq_or_eq_central_mul_of_proj_eq e.symm with rfl | rfl
  · exact hy
  · exact T.mul_mem hz hy
theorem inHeis (ψ : GlobalAddCharacter F S0) (n : ℕ) : InHeis ψ n := fun M v x => heis_loc (ψ.loc_cont v) (M v) x
end WhittakerFunctionals
end
end
