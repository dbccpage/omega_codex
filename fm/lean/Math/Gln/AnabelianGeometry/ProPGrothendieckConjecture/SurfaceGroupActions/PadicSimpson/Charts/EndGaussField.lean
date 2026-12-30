import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.GaussFieldStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence AbsoluteGrothendieck.GaussFields.HyodoTheorem
open scoped Pointwise
theorem exists_algClosed_completion_isometry (L : Type) [NormedField L] [IsUltrametricDist L] [CharZero L] [IsAlgClosed L] (nt : ∃ x : L, x ≠ 0 ∧ ‖x‖ ≠ 1) :
    ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : CharZero C) (_ : IsAlgClosed C) (ι : L →+* C),
      (∀ f, ‖ι f‖ = ‖f‖) ∧ DenseRange ι := by
  obtain ⟨x, x0, x1⟩ := nt
  let : NontriviallyNormedField (UniformSpace.Completion L) := .ofNormNeOne ⟨(x : UniformSpace.Completion L), by
    rw [← norm_ne_zero_iff, UniformSpace.Completion.norm_coe]; simpa, by rwa [UniformSpace.Completion.norm_coe]⟩
  have : IsUltrametricDist (UniformSpace.Completion L) := by
    apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (continuous_fst.add continuous_snd).norm (continuous_fst.norm.max continuous_snd.norm)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact IsUltrametricDist.norm_add_le_max a b
  have : CharZero (UniformSpace.Completion L) := (RingHom.charZero_iff (UniformSpace.Completion.coeRingHom : L →+* _).injective).mp inferInstance
  exact ⟨UniformSpace.Completion L, inferInstance, inferInstance, inferInstance, inferInstance,
    IsAlgClosed.of_denseRange (K := L) UniformSpace.Completion.denseRange_coe, UniformSpace.Completion.coeRingHom,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.denseRange_coe⟩
theorem exists_algClosed_completion_of_valuation (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : Valuation L NNReal) (nt : ∃ x : L, x ≠ 0 ∧ w x ≠ 1) :
    ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : CharZero C) (_ : IsAlgClosed C) (ι : L →+* C),
      (∀ f, ‖ι f‖ = w f) ∧ DenseRange ι := by
  have u : ∀ x y, (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := fun x y => by exact_mod_cast w.map_add x y
  let v : AbsoluteValue L ℝ :=
    { toFun := fun x => w x
      map_mul' := fun x y => by simp
      nonneg' := fun x => (w x).2
      eq_zero' := fun x => by simp
      add_le' := fun x y => (u x y).trans (max_le_add_of_nonneg (w x).2 (w y).2) }
  let : NormedField L := v.toNormedField
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm u
  obtain ⟨x, x0, x1⟩ := nt
  exact exists_algClosed_completion_isometry L ⟨x, x0, fun h => x1 (NNReal.eq h)⟩
section
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
theorem isAlgClosed_topologicalClosure_fieldRange [CompleteSpace C] [CharZero C] {K : Type} [Field K] [IsAlgClosed K] (j : K →+* C) (nt : ∃ x : K, x ≠ 0 ∧ ‖j x‖ ≠ 1) :
    IsAlgClosed j.fieldRange.topologicalClosure := by
  obtain ⟨x, x0, x1⟩ := nt
  let D := j.fieldRange.topologicalClosure
  let i : K →+* D := j.codRestrict D fun a => j.fieldRange.le_topologicalClosure ⟨a, rfl⟩
  let : NontriviallyNormedField D := .ofNormNeOne ⟨i x, (map_ne_zero i).2 x0, x1⟩
  have : CompleteSpace D := j.fieldRange.isClosed_topologicalClosure.completeSpace_coe
  let : Algebra K D := i.toAlgebra
  refine IsAlgClosed.of_denseRange (K := K) (L := D) fun z => ?_
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact z.2
theorem norm_eval2_eq_mvPolynomialGaussNorm [IsAlgClosed C] (D : Subfield C) [IsAlgClosed D] (y : C) (hy : ∀ a ∈ D, ‖y - a‖ = max 1 ‖a‖) (P : MvPolynomial (Fin 1) D) :
    ‖MvPolynomial.eval₂ D.subtype (fun _ => y) P‖ = mvPolynomialGaussNorm P := by
  have y1 : ‖y‖ = 1 := by simpa using hy 0 D.zero_mem
  let Q := (MvPolynomial.uniqueAlgEquiv D (Fin 1) P).map D.subtype
  have e : MvPolynomial.eval₂ D.subtype (fun _ => y) P = Q.eval y := by
    rw [Polynomial.eval_map, MvPolynomial.eval₂_const_uniqueAlgEquiv]
  have cf : ∀ i, Q.coeff i = (P.coeff (Finsupp.single default i) : D) := fun i => by
    rw [Polynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_uniqueAlgEquiv]; rfl
  rw [e]
  refine le_antisymm (norm_eval_le_of_coeff_mul_pow_le Q y fun i => ?_) ?_
  · rw [y1, one_pow, mul_one, cf]
    by_cases h : Finsupp.single default i ∈ P.support
    · exact_mod_cast Finset.le_sup (f := fun m => ‖((P.coeff m : D) : C)‖₊) h
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 h]
      exact norm_zero.trans_le (NNReal.coe_nonneg _)
  · refine (NNReal.coe_le_coe (r₂ := ‖Q.eval y‖₊)).2 (Finset.sup_le fun m _ => ?_)
    have g := gauss_norm_coeff_mul_pow_le_norm_eval_of_generic Q y (fun a ha => ?_) (m default)
    · rw [y1, one_pow, mul_one, cf, ← Finsupp.unique_single] at g
      exact_mod_cast g
    · rw [(IsAlgClosed.splits _).roots_map D.subtype, Multiset.mem_map] at ha
      obtain ⟨a, -, rfl⟩ := ha
      rw [hy (D.subtype a) a.2, y1]
      exact le_max_left _ _
end
theorem dls_of_w0 : W0 → DLs := by
  intro _ p _ X _ c w ⟨hc, b, b0, _, hb⟩
  have : CharZero X.Ω := (RingHom.charZero_iff X.c.injective).mp inferInstance
  have np : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have p1 : ‖(p : Qb p)‖ ≠ 1 := by
    rw [np]; exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne
  obtain ⟨C, i1, i2, i3, i4, i5, ι, hι, dn⟩ := exists_algClosed_completion_of_valuation X.Ω w ⟨X.c p, (map_ne_zero _).2 p0, by rw [hc]; exact fun h => p1 (congrArg NNReal.toReal h)⟩
  have hj : ∀ a, ‖ι (X.c a)‖ = ‖a‖ := fun a => by rw [hι, hc]; rfl
  let D := (ι.comp X.c).fieldRange.topologicalClosure
  have : IsAlgClosed D := isAlgClosed_topologicalClosure_fieldRange (ι.comp X.c) ⟨p, p0, by rwa [RingHom.comp_apply, hj]⟩
  have mD : ∀ a, ι (X.c a) ∈ D := fun a => (ι.comp X.c).fieldRange.le_topologicalClosure ⟨a, rfl⟩
  let y := ι (X.c b⁻¹ * c.τ 0)
  have hy : ∀ a ∈ D, ‖y - a‖ = max 1 ‖a‖ := by
    refine closure_minimal (t := {a | ‖y - a‖ = max 1 ‖a‖}) ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro _ ⟨a, rfl⟩
    have e : y - ι (X.c a) = ι (X.c b⁻¹) * ι (c.τ 0 - X.c (b * a)) := by
      rw [← map_mul, mul_sub, ← map_mul, inv_mul_cancel_left₀ b0, map_sub]
    show ‖y - ι (X.c a)‖ = max 1 ‖ι (X.c a)‖
    have n0 := norm_ne_zero_iff.2 b0
    rw [e, norm_mul, hj, hj, hι, hb, NNReal.coe_max, coe_nnnorm, coe_nnnorm, norm_mul, norm_inv, mul_max_of_nonneg _ _ (by positivity), inv_mul_cancel₀ n0, inv_mul_cancel_left₀ n0]
  let zp : ℤ_[p] →+* C := ι.comp ((algebraMap ℚ_[p] X.Ω).comp PadicInt.Coe.ringHom)
  have hz : ∀ a, ‖zp a‖ = ‖a‖ := fun a => by
    show ‖ι (algebraMap ℚ_[p] X.Ω (a : ℚ_[p]))‖ = _
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω]
    refine (hj _).trans ?_
    rw [norm_algebraMap']; rfl
  let F0 := (Subfield.closure ((D : Set C) ∪ Set.range fun _ : Fin 1 => y)).topologicalClosure
  let F := Subfield.closure ((F0 : Set C) ∪ {0})
  have sF : ((D : Set C) ∪ Set.range fun _ : Fin 1 => y) ⊆ F := fun z h => Subfield.subset_closure (.inl (Subfield.le_topologicalClosure _ (Subfield.subset_closure h)))
  have mF : ∀ f ∈ (Qb p)⟮c.τ 0⟯, ι f ∈ F := by
    intro f hf
    have : Subfield.closure (Set.range (algebraMap (Qb p) X.Ω) ∪ {c.τ 0}) ≤ F.comap ι := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | rfl)
      · exact sF (.inl (mD a))
      · have := F.mul_mem (sF (.inl (mD b))) (sF (.inr ⟨0, rfl⟩))
        rwa [← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ b0, map_one, one_mul] at this
    exact this hf
  refine ⟨C, i1, i2, i3, i4, i5,
    { norm_p := by rw [← map_natCast zp p, hz, PadicInt.norm_p]
      zp := zp
      zp_cont := (AddMonoidHomClass.isometry_of_norm _ hz).continuous
      g := 1
      C' := D
      C'_closed := Subfield.isClosed_topologicalClosure _
      C'_algClosed := inferInstance
      y := fun _ => y
      gauss := norm_eval2_eq_mvPolynomialGaussNorm D y hy
      FF0 := F0
      FF0_eq := rfl
      x := 0
      F := Polynomial.X
      F_monic := Polynomial.monic_X
      F_coeff := fun n => ?_
      F_root := by simp
      F_min := fun q hq _ h0 => ?_
      FF := F
      FF_eq := rfl
      dense := ?_ }, ι, b⁻¹, rfl, F0.zero_mem, inv_ne_zero b0, hι, mD, fun _ => rfl, fun _ => rfl⟩
  · rw [Polynomial.coeff_X]
    split_ifs
    · exact ⟨F0.one_mem, by simp⟩
    · exact ⟨F0.zero_mem, by simp⟩
  · rw [Polynomial.natDegree_X]
    exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root hq h0)
  · refine Set.eq_univ_of_univ_subset (dn.closure_eq ▸ closure_mono ?_)
    rintro _ ⟨f, rfl⟩
    obtain ⟨q, q0, hq⟩ := (isAlgebraic_adjoin_transcendental c.tr).isAlgebraic f
    refine ⟨q.map (ι.comp (algebraMap _ X.Ω)), (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 q0, fun n => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact mF _ (q.coeff n).2
    · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hq, map_zero]
end ProPGrothendieck.PadicSimpsonCocycles
