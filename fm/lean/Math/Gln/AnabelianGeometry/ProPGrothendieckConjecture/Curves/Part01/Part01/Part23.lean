import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
theorem Kn_normal (a : ℕ) : (MarkPowerSubgroup S a).Normal := Subgroup.is_normal_topologicalClosure _
theorem cusp_pow_mem_Kn (a : ℕ) (i : Fin r) (s) : S.c i.succ s ^ p ^ a ∈ MarkPowerSubgroup S a :=
  PadicInt.denseRange_natCast.induction_on (p := fun s => S.c i.succ (ofAdd s) ^ p ^ a ∈ MarkPowerSubgroup S a) s.toAdd
    ((Subgroup.isClosed_topologicalClosure _).preimage (((S.c i.succ).continuous.comp continuous_ofAdd).pow _)) fun n => by
      rw [← nsmul_one, ofAdd_nsmul, map_pow, pow_right_comm]
      exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_range_self i))) n
theorem exists_Md_ge_containing_finset {N} (h : IsModelSubfield T N) (A : Finset T.KK) (m : ∀ a ∈ A, a ∈ fx (Qb p) T.af ⊤) : ∃ N' ≥ N, IsModelSubfield T N' ∧ ∀ a ∈ A, a ∈ N' := by
  classical
  obtain ⟨⟨B, hB⟩, e, _⟩ := h
  have l : N ≤ Subfield.closure (↑(B ∪ A) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) T.KK (algebraMap _ _ c)) :=
    hB.trans_le (Subfield.closure_mono (Set.union_subset_union_left _ (by simp)))
  refine ⟨_, l, ⟨⟨_, rfl⟩, le_antisymm (adjoin_le_iff.2 ((Subfield.closure_le (t := (fx (Qb p) T.af ⊤).toSubfield)).2 ?_)) (e.ge.trans (adjoin.mono _ _ _ l)), ?_⟩,
    fun a o => Subfield.subset_closure (.inl (Finset.mem_union_right _ o))⟩
  · rintro z (o | ⟨c, rfl⟩)
    · exact (Finset.mem_union.1 o).elim (fun o => e.le (subset_adjoin _ _ (hB.ge (Subfield.subset_closure (.inl o))))) (m z)
    · exact IntermediateField.algebraMap_mem _ _
  · generalize Subfield.closure (↑(B ∪ A) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) T.KK (algebraMap _ _ c)) = N' at l
    let _ := (Subfield.inclusion l).toAlgebra
    have : IsScalarTower N N' T.KK := .of_algebraMap_eq fun _ => rfl
    exact Normal.tower_top_of_normal N N' T.KK
theorem cusp_statement_holds : ProPGrothendieck.CurveTowers.A.P.RationalCusps := by
  intro p _ Y T v D x fl na vc xm dx ζ r S _ ⟨_, _, gd, _, V, v1, v2⟩ N md
  classical
  have : ∀ i : Fin r, ∃ a ∈ fx (Qb p) T.af ⊤, ¬ (a ∈ V i.succ ↔ a ∈ V 0) := fun i => by
    by_contra! h
    obtain ⟨W, w, s⟩ := (ds_of p Y T v D x fl na vc xm dx ⊤ gd).1 _ (v1 0).1
    refine i.succ_ne_zero ((v1 0).2.2 _ W w s ⟨(v1 _).1, fun a m => (s.2 a m).imp fun c o => ⟨?_, o.2⟩⟩)
    obtain ⟨y, -, -, b, b1, b2, b3⟩ := m
    have : a ∈ fx (Qb p) T.af ⊤ := mul_div_cancel_right₀ a (ne_zero_of_valuation_eq_one₂ b2) ▸ div_mem b3.1 b1.1
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, h _ (inv_mem (sub_mem this (IntermediateField.algebraMap_mem _ c))), ← valuation_lt_one_iff_eq_zero_or_inv_notMem]
    exact o.1
  choose A a1 a2 using this
  obtain ⟨N', l, md', a3⟩ := exists_Md_ge_containing_finset md (Finset.univ.image A) (by simpa using a1)
  refine ⟨N', l, md', fun a τ z m => (tower_mem_fixedField_iff T _ _).2 fun d o => ?_⟩
  obtain ⟨⟨B, hB⟩, e, -⟩ := md'
  obtain ⟨g, hg⟩ := CurveTowers.M.ci_cst τ.toRingEquiv fun c => τ.commutes ⟨_, hB.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩
  have f0 : ∀ z ∈ N', τ.toRingEquiv z = z := fun z m => τ.commutes ⟨z, m⟩
  change T.af d (τ.toRingEquiv z) = τ.toRingEquiv z
  generalize τ.toRingEquiv = t at hg f0
  have f1 : ∀ z ∈ fx (Qb p) T.af ⊤, t z ∈ fx (Qb p) T.af ⊤ := fun z m => (e.ge.trans ((adjoin_le_iff (T := ((fx (Qb p) T.af ⊤).toSubfield.comap t.toRingHom).toIntermediateField fun c =>
    show t _ ∈ fx (Qb p) T.af ⊤ from hg c ▸ IntermediateField.algebraMap_mem _ _)).2 fun y o => show t y ∈ fx (Qb p) T.af ⊤ from (f0 y o).symm ▸ e.le (subset_adjoin _ _ o))) m
  have k : ∀ d, ∃ d', ∀ n z, t (T.af (d' ^ n) z) = T.af (d ^ n) (t z) := fun d => by
    obtain ⟨d', -, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (t.trans ((T.af d).trans t.symm)) fun z m => t.symm_apply_eq.2 ((tower_mem_fixedField_top_iff T _).1 (f1 z ((tower_mem_fixedField_iff T _ _).2 m)) d)
    refine ⟨d', fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂, ih, e]; exact congrArg _ (t.apply_symm_apply _)
  let H : Subgroup Y.Q :=
    { carrier := {d | ∀ z ∈ fx (Qb p) T.af (MarkPowerSubgroup S a), T.af d (t z) = t z}
      one_mem' := fun _ _ => by simp
      mul_mem' := fun u w z m => by rw [AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂, w z m, u z m]
      inv_mem' := fun {d} u z m => by rw [map_inv]; exact (T.af d).symm_apply_eq.2 (u z m).symm }
  have : H.Normal := ⟨fun d u q z m => by
    obtain ⟨q', e⟩ := k q⁻¹
    replace e := e 1 z
    rw [pow_one, pow_one] at e
    rw [AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂, ← e, u _ ((tower_mem_fixedField_iff T _ _).2 fun d o => by
      rw [← AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂, show d * q' = q' * (q'⁻¹ * d * q') by group, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂, (tower_mem_fixedField_iff T _ _).1 m _ ((Kn_normal S a).conj_mem' d o q')]), e, ← AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂]
    simp⟩
  refine Subgroup.topologicalClosure_minimal _ (t := H) (Subgroup.normalClosure_le_normal ?_) (isClosed_of_closure_subset fun d o z m =>
    closure_minimal (s := (H : Set Y.Q)) (fun _ (u : _ ∈ H) => u z m) ((isLocallyConstant_orbit_map₂ T.lin.2 (t z)).isClosed_fiber _) o) o z m
  rintro _ ⟨i, rfl⟩ z m
  obtain ⟨d, e⟩ := k (S.c i.succ (ofAdd 1))
  rw [← e, (tower_mem_fixedField_iff T _ _).1 m]
  rcases eq_or_ne d 1 with rfl | d1
  · simp
  have kv : Kv (T.af d) ((V i.succ).comap t.toRingHom) := fun y => by
    have := e 1 y
    rw [pow_one, pow_one] at this
    exact (Iff.of_eq (congrArg (· ∈ V i.succ) this)).trans (((v1 _).2.1 _).2 ⟨_, rfl⟩ _)
  obtain ⟨j, q, h⟩ := v2 _ d ⟨fun o => (v1 i.succ).1.1 (eq_top_iff.2 fun y _ => by simpa using (o ▸ trivial : t.symm y ∈ (V i.succ).comap t.toRingHom)), fun y o => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ y (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible o.isIntegral))
    exact show t _ ∈ V i.succ from hg c ▸ (v1 _).1.2 _ (isAlgebraic_algebraMap _)⟩ d1 kv
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by
    rintro rfl
    refine a2 i (.trans ?_ (h _))
    rw [(tower_mem_fixedField_top_iff T _).1 (a1 i)]
    exact Iff.of_eq (congrArg (· ∈ V i.succ) (f0 _ (a3 _ (by simp))).symm))
  obtain ⟨s, e⟩ := ((v1 j.succ).2.1 (q⁻¹ * d * q)).1 fun y => by
    rw [← h, ← h, ← AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂, mul_assoc, mul_inv_cancel_left, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_mul_apply₂]
    exact kv _
  have := (Kn_normal S a).conj_mem _ (cusp_pow_mem_Kn S a j s) q
  rwa [← conj_pow, e, show q * (q⁻¹ * d * q) * q⁻¹ = d by group] at this
end ProPGrothendieck.CurveTowers.A.P
