import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Mathlib.Analysis.Normed.Field.Approximation

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem denseRange_of_isAlgClosed₂ (l : ℕ) [Fact l.Prime] {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (ι : K →+* Qb l) : DenseRange ι := by
  refine Metric.denseRange_iff.2 fun a r hr => ?_
  have hi : IsIntegral ℚ_[l] a := Algebra.IsIntegral.isIntegral a
  have n0 : (0 : ℝ) < ((minpoly ℚ_[l] a).natDegree : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (minpoly.natDegree_pos hi))
  have c : Continuous fun ε : ℝ => (((minpoly ℚ_[l] a).natDegree + 1) * ε) ^ ((minpoly ℚ_[l] a).natDegree : ℝ)⁻¹ * max ‖a‖ 1 :=
    ((continuous_const.mul continuous_id).rpow_const fun _ => .inr n0.le).mul continuous_const
  have h0 := (c.tendsto 0).eventually (gt_mem_nhds (a := r) (by simpa [Real.zero_rpow n0.ne'] using hr))
  obtain ⟨ε, h1, h2⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  obtain ⟨g, g1, g2, g3⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ) (Padic.denseRange_ratCast l) (minpoly.monic hi) h2
  obtain ⟨b, b1, b2⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt h2 (minpoly.aeval ℚ_[l] a) (minpoly.monic hi) (g1.map _)
    (g2 ▸ (g.natDegree_map _)) g3 (IsAlgClosed.splits _)
  have e : (g.map (algebraMap ℚ ℚ_[l])).map (algebraMap ℚ_[l] (Qb l)) = (g.map (algebraMap ℚ K)).map ι := by
    rw [Polynomial.map_map, Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
  rw [aroots_def, e, (IsAlgClosed.splits _).roots_map] at b1
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 b1
  exact ⟨z, by rw [dist_eq_norm]; exact b2.trans h1⟩
theorem padicAbsGaloisGroup_eq_one_of_fixes_isAlgClosed (l : ℕ) [Fact l.Prime] {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (ι : K →+* Qb l) (τ : padicAbsGaloisGroup l) (h : ∀ z, ι z = τ (ι z)) : τ = 1 :=
  AlgEquiv.ext fun z => congrFun ((denseRange_of_isAlgClosed₂ l ι).equalizer (continuous_padicAbsGaloisGroup τ) continuous_id (funext fun z => (h z).symm)) z
theorem exists_markedOrbifoldExtension_cuspPowerQuotient {p : ℕ} [Fact p.Prime] {g n : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    {χ : B →* ℤ_[p]ˣ} (S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g n P) (j : P →ₜ* E) (π : E →ₜ* B) (h : IsMarkedOrbifoldExtension χ j π S.c) (a : Fin n → ℤ_[p]) :
    ∃ (D E' : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (j' : D →ₜ* E') (π' : E' →ₜ* B)
      (φ : P →ₜ* D) (γ : E →ₜ* E'), IsMarkedOrbifoldExtension χ j' π' (fun i => φ.comp (S.c i)) ∧ IsCuspPowerQuotient S φ a ∧ (∀ q, γ (j q) = j' (φ q)) ∧ ∀ e, π' (γ e) = π e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  let K := (Subgroup.normalClosure (Set.range fun i => S.c i (ofAdd (a i)))).topologicalClosure
  have Kn : K.Normal := Subgroup.is_normal_topologicalClosure _
  have Kc : IsClosed (K : Set P) := Subgroup.isClosed_topologicalClosure _
  obtain ⟨D, _, _, _, φ, φs, φk⟩ := exists_profinite_quotient_ker_eq K Kn Kc
  have k1 : ∀ i t, S.c i (ofAdd (t * a i)) ∈ K := fun i t => by
    refine PadicInt.denseRange_natCast.induction_on t (Kc.preimage ((S.c i).continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))) fun m => ?_
    rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
    exact K.pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)) m
  have Jc : IsClosed (K.map j.toMonoidHom : Set E) := (Kc.isCompact.image j.continuous).isClosed
  have cj : ∀ q, ∀ x ∈ K.map j.toMonoidHom, j q * x * (j q)⁻¹ ∈ K.map j.toMonoidHom := by
    rintro q _ ⟨x, hx, rfl⟩
    exact ⟨_, Kn.conj_mem x hx q, by simp⟩
  have Jn : (K.map j.toMonoidHom).Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ e
    let T := (K.map j.toMonoidHom).comap ((MulAut.conj e).toMonoidHom.comp j.toMonoidHom)
    have mT : ∀ y, y ∈ T ↔ e * j y * e⁻¹ ∈ K.map j.toMonoidHom := fun _ => .rfl
    have : T.Normal := ⟨fun y hy q => by
      obtain ⟨r, hr⟩ := (h3 (e * j q * e⁻¹)).1 (by simp [(h3 _).2 ⟨q, rfl⟩])
      have := cj r _ ((mT y).1 hy)
      rw [hr] at this
      rw [mT, map_mul, map_mul, map_inv]
      convert this using 1
      group⟩
    refine (mT x).1 (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_)
      (Jc.preimage (show Continuous fun y => e * j y * e⁻¹ by fun_prop)) hx)
    rintro _ ⟨i, rfl⟩
    obtain ⟨q, hq⟩ := h4 e i
    have := map_apply_ofAdd_eq_conj_of_one (j.comp (S.c i)) (j.comp (S.c i)) (MulAut.conj e).toMonoidHom
      ((continuous_const.mul continuous_id).mul continuous_const) (χ (π e)) (j q) (hq.trans (by simp)) (a i)
    exact (mT _).2 ((show e * j _ * e⁻¹ = _ from this) ▸ cj q _ ⟨_, k1 i _, rfl⟩)⟩
  obtain ⟨E', _, _, _, γ, γs, γk⟩ := exists_profinite_quotient_ker_eq _ Jn Jc
  obtain ⟨j', j1, j2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift φ.toMonoidHom (γ.comp j).toMonoidHom φ.continuous φs (γ.comp j).continuous fun u o => γk.ge ⟨u, φk.le o, rfl⟩
  obtain ⟨s, s1, s2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift γ.toMonoidHom π.toMonoidHom γ.continuous γs π.continuous fun u o => by
    obtain ⟨δ, -, h⟩ := γk.le o; exact (h3 _).2 ⟨δ, h⟩
  replace j2 : ∀ q, j' (φ q) = γ (j q) := j2
  replace s2 : ∀ e, s (γ e) = π e := s2
  refine ⟨D, E', _, _, ‹_›, _, _, ‹_›, ⟨j', j1⟩, ⟨s, s1⟩, φ, γ, ⟨(injective_iff_map_eq_one j').2 (φs.forall.2 fun q o => ?_), h2.forall.2 fun e => ⟨_, s2 e⟩,
    γs.forall.2 fun e => ⟨fun h => ?_, ?_⟩, γs.forall.2 fun e i => ?_⟩, ⟨φs, by rw [φk]; rfl⟩, fun q => (j2 q).symm, s2⟩
  · obtain ⟨y, hy, h⟩ := γk.le ((j2 q).symm.trans o)
    exact φk.ge (h1 h ▸ hy)
  · obtain ⟨q, rfl⟩ := (h3 _).1 ((s2 e).symm.trans h)
    exact ⟨_, j2 q⟩
  · rintro ⟨q, h⟩
    obtain ⟨q, rfl⟩ := φs q
    rw [← h]
    exact (congrArg s (j2 q)).trans ((s2 _).trans ((h3 _).2 ⟨q, rfl⟩))
  · obtain ⟨q, hq⟩ := h4 e i
    refine ⟨φ q, ?_⟩
    show γ e * j' (φ _) * _ = j' (φ q * φ (S.c i (ofAdd (χ (s (γ e)) : ℤ_[p]))) * _)
    rw [s2, ← map_inv φ, ← map_mul φ, ← map_mul φ, j2, j2, ← hq, map_mul, map_mul, map_inv]; rfl
end ProPGrothendieck.OrbifoldSurfaceGroup
