import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace LatticeLemmas
open scoped Classical
open Polynomial Filter Topology

namespace LatticeOfBounded

variable {l : ℕ} [Fact l.Prime]

theorem mem_adjoin_algebraic (x : PadicAlgCl l) :
    ∃ y : PadicAlgCl l, IsAlgebraic ℚ y ∧ x ∈ IntermediateField.adjoin ℚ_[l] ({y} : Set (PadicAlgCl l)) := by
  have hx : IsIntegral ℚ_[l] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfm := minpoly.monic hx
  have hd : (minpoly ℚ_[l] x).natDegree ≠ 0 := (minpoly.natDegree_pos hx).ne'
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x' : PadicAlgCl l, IsConjRoot ℚ_[l] x x' → x ≠ x' →
      δ ≤ ‖x - x'‖ := by
    let s := (((minpoly ℚ_[l] x).aroots (PadicAlgCl l)).toFinset.erase x).image fun x' => ‖x - x'‖
    refine ⟨(insert 1 s).min' (Finset.insert_nonempty _ _), ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact one_pos
      · obtain ⟨x', h', rfl⟩ := Finset.mem_image.1 hr
        exact norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_erase.1 h').1.symm)
    · intro x' hc hne
      refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x', ?_, rfl⟩))
      exact Finset.mem_erase.2 ⟨hne.symm, Multiset.mem_toFinset.2
        ((isConjRoot_iff_mem_minpoly_aroots hx).1 hc)⟩
  set d := (minpoly ℚ_[l] x).natDegree
  set r : ℝ := δ / max ‖x‖ 1 with hr
  have hm : (0 : ℝ) < max ‖x‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hr0 : 0 < r := div_pos hδ hm
  have hε : 0 < r ^ d / ((d : ℝ) + 1) := by positivity
  have hQ : DenseRange (algebraMap ℚ ℚ_[l]) := by
    convert Padic.denseRange_ratCast l using 1
    exact funext fun q => eq_ratCast _ q
  obtain ⟨g, hgm, hgd, hg⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hQ hfm hε
  obtain ⟨b, hb, hxb⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (L := PadicAlgCl l) hε
    (minpoly.aeval ℚ_[l] x) hfm (hgm.map (algebraMap ℚ ℚ_[l])) (by simpa using hgd.symm) hg
    (IsAlgClosed.splits _)
  refine ⟨b, ⟨g, hgm.ne_zero, ?_⟩, ?_⟩
  · have := (mem_aroots.1 hb).2
    rwa [aeval_map_algebraMap] at this
  · refine IsKrasner.krasner (minpoly.irreducible hx).separable (IsAlgClosed.splits _)
      (Algebra.IsAlgebraic.isAlgebraic b).isIntegral fun x' hc hne => ?_
    refine lt_of_lt_of_le (hxb.trans_le (le_of_eq ?_)) (hsep x' hc hne)
    rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast hr0.le hd, hr,
      div_mul_cancel₀ _ hm.ne']


theorem exists_finite_field {N : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (τ : G →* GL (Fin N) (PadicAlgCl l))
    (hτ : Continuous fun σ => (τ σ).val) :
    ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧
      ∀ σ a b, (τ σ).val a b ∈ E := by
  let A : Set (PadicAlgCl l) := {y | IsAlgebraic ℚ y}
  have hA : A.Countable := Algebraic.countable ℚ (PadicAlgCl l)
  have : Countable A := hA.to_subtype
  let K : Finset A → IntermediateField ℚ_[l] (PadicAlgCl l) := fun S =>
    IntermediateField.adjoin ℚ_[l] (Subtype.val '' (S : Set A))
  have hfin : ∀ s : Set (PadicAlgCl l), s.Finite →
      FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] s) := fun s hs => by
    have := hs.to_subtype
    exact IntermediateField.finiteDimensional_adjoin
      fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let H : Finset A → Set G := fun S => {σ | ∀ a b, (τ σ).val a b ∈ K S}
  have hcl : ∀ S, IsClosed (H S) := fun S => by
    have : FiniteDimensional ℚ_[l] (K S).toSubalgebra.toSubmodule := hfin _ (S.finite_toSet.image _)
    have hE := Submodule.closed_of_finiteDimensional (K S).toSubalgebra.toSubmodule
    simp only [H, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      hE.preimage ((continuous_apply b).comp ((continuous_apply a).comp hτ))
  have hU : (⋃ S, H S) = Set.univ := by
    refine Set.eq_univ_of_forall fun σ => Set.mem_iUnion.2 ?_
    choose y hy hxy using fun q : Fin N × Fin N => mem_adjoin_algebraic ((τ σ).val q.1 q.2)
    refine ⟨Finset.univ.image fun q => (⟨y q, hy q⟩ : A), fun a b => ?_⟩
    refine IntermediateField.adjoin.mono _ _ _ ?_ (hxy (a, b))
    simp
  obtain ⟨S, hS⟩ := nonempty_interior_of_iUnion_of_closed hcl hU
  obtain ⟨u, hu⟩ := hS
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g : G => (g * ·) '' interior (H S))
    (fun g => isOpenMap_mul_left g _ isOpen_interior)
    (fun σ _ => Set.mem_iUnion.2 ⟨σ * u⁻¹, u, hu, inv_mul_cancel_right σ u⟩)
  let X : Set (PadicAlgCl l) := Subtype.val '' (S : Set A) ∪
    ⋃ g ∈ t, Set.range fun q : Fin N × Fin N => (τ g).val q.1 q.2
  refine ⟨IntermediateField.adjoin ℚ_[l] X, hfin X ((S.finite_toSet.image _).union
    (t.finite_toSet.biUnion fun g _ => Set.finite_range _)), fun σ a b => ?_⟩
  obtain ⟨g, hg, v, hv, rfl⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ σ))
  rw [map_mul, Units.val_mul, Matrix.mul_apply]
  refine sum_mem fun c _ => mul_mem (IntermediateField.subset_adjoin _ _ (Or.inr ?_))
    (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left (interior_subset hv c b))
  exact Set.mem_iUnion₂.2 ⟨g, hg, (a, c), rfl⟩

theorem lattice_of_bounded {X : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[l] X] [Module ℤ_[l] X]
    [IsScalarTower ℤ_[l] ℚ_[l] X] (T : Set X) (R : ℝ) (hR : ∀ x ∈ T, ‖x‖ ≤ R)
    [FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] T)] :
    Module.Finite ℤ_[l] (Submodule.span ℤ_[l] T) ∧ ∀ n : ℕ, ∃ δ > (0 : ℝ),
      ∀ v ∈ Submodule.span ℚ_[l] T, ‖v‖ < δ →
        ∃ u ∈ Submodule.span ℤ_[l] T, v = (l : ℤ_[l]) ^ n • u := by
  obtain ⟨s, hsT, hspan, hli⟩ := exists_linearIndependent ℚ_[l] T
  let B : Module.Basis s ℚ_[l] (Submodule.span ℚ_[l] T) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, hspan]))
  have hB : ∀ i, (B i : X) = i.1 := fun i => by simp [B, Module.Basis.span_apply]
  have : Fintype s := FiniteDimensional.fintypeBasisIndex B
  let c := LinearMap.toContinuousLinearMap B.equivFun.toLinearMap
  have hc : ∀ v : Submodule.span ℚ_[l] T, (v : X) = ∑ i, c v i • (i.1 : X) := fun v => by
    have h := congrArg Subtype.val (B.sum_equivFun v)
    rw [Submodule.coe_sum] at h
    simpa [c, hB] using h.symm
  have hbd : ∀ (v : Submodule.span ℚ_[l] T) i, ‖c v i‖ ≤ ‖c‖ * ‖v‖ := fun v i =>
    (norm_le_pi_norm (c v) i).trans (c.le_opNorm v)
  refine ⟨?_, fun n => ?_⟩
  · obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[l] (max (‖c‖ * R) 0)
    have ha0 : a ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (le_max_right _ _) ha)
    let L := Submodule.span ℤ_[l] (Set.range fun i : s => a • (i.1 : X))
    have : Module.Finite ℤ_[l] L := Module.Finite.span_of_finite _ (Set.finite_range _)
    have : IsNoetherian ℤ_[l] L := inferInstance
    have hle : Submodule.span ℤ_[l] T ≤ L := by
      refine Submodule.span_le.2 fun x hx => ?_
      have h := hc ⟨x, Submodule.subset_span hx⟩
      simp only at h
      rw [h]
      refine Submodule.sum_mem _ fun i _ => ?_
      have h1 : ‖c ⟨x, Submodule.subset_span hx⟩ i / a‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.2 ha0)]
        refine ((hbd _ i).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg c))).trans ?_
        exact (le_max_left _ _).trans ha.le
      let z : ℤ_[l] := ⟨_, h1⟩
      have hz : z • a • (i.1 : X) = c ⟨x, Submodule.subset_span hx⟩ i • (i.1 : X) := by
        rw [← IsScalarTower.algebraMap_smul ℚ_[l] z (a • (i.1 : X)), PadicInt.algebraMap_apply,
          smul_smul, div_mul_cancel₀ _ ha0]
      exact hz ▸ L.smul_mem z (Submodule.subset_span ⟨i, rfl⟩)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · have hl : (l : ℚ_[l]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
    refine ⟨‖(l : ℚ_[l]) ^ n‖ / (‖c‖ + 1), div_pos (norm_pos_iff.2 hl) (by positivity),
      fun v hv hδ => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hδ
    have h1 : ∀ i, ‖c ⟨v, hv⟩ i / (l : ℚ_[l]) ^ n‖ ≤ 1 := fun i => by
      rw [norm_div, div_le_one (norm_pos_iff.2 hl)]
      refine (hbd _ i).trans (le_trans ?_ hδ.le)
      rw [Submodule.coe_norm, mul_comm ‖v‖]
      gcongr
      linarith
    let z : s → ℤ_[l] := fun i => ⟨_, h1 i⟩
    refine ⟨∑ i, z i • (i.1 : X), Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hsT i.2)), ?_⟩
    have h := hc ⟨v, hv⟩
    simp only at h
    rw [Finset.smul_sum, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← IsScalarTower.algebraMap_smul ℚ_[l] (_ * _ : ℤ_[l]), PadicInt.algebraMap_apply,
      PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    exact congrArg (· • (i.1 : X)) (mul_div_cancel₀ _ hl).symm

end LatticeOfBounded

open LatticeOfBounded in

theorem exists_lattice {l N : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (τ : G →* GL (Fin N) (PadicAlgCl l))
    (hτ : Continuous fun σ => (τ σ).val) :
    ∃ Λ : Submodule ℤ_[l] (Fin N → PadicAlgCl l), Module.Finite ℤ_[l] Λ ∧ Module.Free ℤ_[l] Λ ∧
      (∀ i, Pi.single i 1 ∈ Λ) ∧ (∀ σ, ∀ x ∈ Λ, (τ σ).val.mulVec x ∈ Λ) ∧
      ∀ n : ℕ, {σ | ∀ x ∈ Λ, ∃ u ∈ Λ, (τ σ).val.mulVec x - x = (l : ℤ_[l]) ^ n • u} ∈ 𝓝 (1 : G) := by
  obtain ⟨E, hE, hent⟩ := exists_finite_field τ hτ
  let T : Set (Fin N → PadicAlgCl l) :=
    Set.range fun p : G × Fin N => (τ p.1).val.mulVec (Pi.single p.2 1)
  let Λ := Submodule.span ℤ_[l] T
  let W : Submodule ℚ_[l] (Fin N → PadicAlgCl l) := Submodule.span ℚ_[l] T
  have : FiniteDimensional ℚ_[l] E.toSubalgebra.toSubmodule := hE
  have : FiniteDimensional ℚ_[l] W := by
    let P : (Fin N → E.toSubalgebra.toSubmodule) →ₗ[ℚ_[l]] (Fin N → PadicAlgCl l) :=
      LinearMap.pi fun a => (Submodule.subtype _).comp (LinearMap.proj a)
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range P) (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨σ, i⟩, rfl⟩
    exact ⟨fun a => ⟨(τ σ).val a i, hent σ a i⟩, funext fun a => by simp [P]
                                                                    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))⟩
  obtain ⟨R, hR⟩ := (isCompact_range (f := fun σ => ((fun i a => (τ σ).val a i) :
    Fin N → Fin N → PadicAlgCl l)) (continuous_pi fun i => continuous_pi fun a =>
      (continuous_apply i).comp ((continuous_apply a).comp hτ))).isBounded.exists_norm_le
  obtain ⟨hfin, hsmall⟩ := lattice_of_bounded (l := l) T R (by
    rintro _ ⟨⟨σ, i⟩, rfl⟩
    refine le_trans ?_ ((norm_le_pi_norm (fun j a => (τ σ).val a j) i).trans (hR _ ⟨σ, rfl⟩))
    simp [Matrix.col_def]
    rfl)
  have hst : ∀ σ, ∀ x ∈ Λ, (τ σ).val.mulVec x ∈ Λ := by
    intro σ x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨ρ, i⟩, rfl⟩ := hx
      refine Submodule.subset_span ⟨(σ * ρ, i), ?_⟩
      simp only [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
    | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
  have hΛW : ∀ x ∈ Λ, x ∈ W := fun x hx =>
    Submodule.span_le_restrictScalars ℤ_[l] ℚ_[l] T hx
  have : Module.IsTorsionFree ℤ_[l] Λ := Module.IsTorsionFree.of_smul_eq_zero fun z x h => by
    have h' : z • (x : Fin N → PadicAlgCl l) = 0 := congrArg Subtype.val h
    rw [← IsScalarTower.algebraMap_smul ℚ_[l]] at h'
    rcases smul_eq_zero.1 h' with h' | h'
    · exact Or.inl (Subtype.ext h')
    · exact Or.inr (Subtype.ext h')
  refine ⟨Λ, hfin, Module.free_of_finite_type_torsion_free', fun i => ?_, hst, fun n => ?_⟩
  · exact Submodule.subset_span ⟨(1, i), by simp only [map_one, Units.val_one, Matrix.one_mulVec]⟩
  · obtain ⟨δ, hδ, hdiv⟩ := hsmall n
    obtain ⟨F, hF⟩ := Module.Finite.iff_fg.1 hfin
    have hev : ∀ᶠ σ in 𝓝 (1 : G), ∀ x ∈ F, ‖(τ σ).val.mulVec x - x‖ < δ := by
      rw [eventually_all_finset]
      intro x _
      have hc : Continuous fun σ => ‖(τ σ).val.mulVec x - x‖ :=
        ((hτ.matrix_mulVec continuous_const).sub continuous_const).norm
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
    refine mem_of_superset hev fun σ hσ x hx => ?_
    have hx' : x ∈ Submodule.span ℤ_[l] (F : Set (Fin N → PadicAlgCl l)) := hF.symm ▸ hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      have hxΛ : x ∈ Λ := hF.le (Submodule.subset_span hx)
      exact hdiv _ (hΛW _ (sub_mem (hst σ x hxΛ) hxΛ)) (hσ x hx)
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, hu'⟩ := hx
      obtain ⟨w, hw, hw'⟩ := hy
      exact ⟨u + w, add_mem hu hw, by rw [Matrix.mulVec_add, smul_add, ← hu', ← hw']; abel⟩
    | smul c x _ hx =>
      obtain ⟨u, hu, hu'⟩ := hx
      exact ⟨c • u, Submodule.smul_mem _ _ hu, by rw [Matrix.mulVec_smul, ← smul_sub, hu', smul_comm]⟩

end LatticeLemmas
