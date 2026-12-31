import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.ConditionalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAtConjugatePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.ProPCoverings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.LevelCompatibility.LevelKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.CurveGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {M : IntermediateField (Qb p) X.Ω} {C : Set (ValuationSubring M)} {k : ProPGrothendieck.Ge M →* Q}
theorem mem_J_and_proj_eq (hJ : A.J = X.PointwiseFixingSubgroup M) (hI : InducesGroupMap A.J A.π .refl k) (w : ProPGrothendieck.Ge M) : restrictScalarsAut₂ w ∈ A.J ∧ A.π (restrictScalarsAut₂ w) = k w := by
  have m : restrictScalarsAut₂ w ∈ A.J := hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x o => w.1.commutes ⟨x, o⟩
  obtain ⟨v, c, d⟩ := hI _ m
  exact ⟨m, d.symm.trans (congrArg k (Subtype.ext (AlgEquiv.ext c)).symm)⟩
theorem exists_galois_elem_eq_of_mem_J (hI : InducesGroupMap A.J A.π .refl k) {s} (m : s ∈ A.J) : ∃ w : ProPGrothendieck.Ge M, s = restrictScalarsAut₂ w := let ⟨v, c, _⟩ := hI _ m; ⟨v, AlgEquiv.ext c⟩
theorem exists_cusp_of_nu_ne (G : IsProPCurveGroup p C k) (hJ : A.J = X.PointwiseFixingSubgroup M) (hI : InducesGroupMap A.J A.π .refl k) (h : MaxProPUnramifiedKernel M C p ≠ MaxProPUnramifiedKernel M ∅ p) : ∃ V, A.IsCuspPlace V := by
  by_contra! n
  refine h (le_antisymm (sInf_le_sInf fun U o => ⟨o.1, o.2.1, o.2.2.1, fun V v _ => o.2.2.2 V v id⟩) (sInf_le_sInf fun U o => ⟨o.1, o.2.1, o.2.2.1, fun V v _ s i => ?_⟩))
  have v' := Pl_Qb_iff_Pl_padic.1 v
  have := mem_J_and_proj_eq hJ hI s
  have e : s ∈ k.ker := by_contra fun e => n V ⟨v', _, this.1, smul_valuationSubring_eq_iff₂.2 fun z => ((inertia_iff_decomposition v' s.1).1 i z).symm, this.2.trans_ne e⟩
  exact Subgroup.mem_sInf.1 (G.2.2.2.le e) U o
theorem exists_inertia_moves_root_of_nonunit (hp : p ≠ 2) (fg : M.FG) {u : X.Ω} (t : Transcendental (Qb p) u) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (n : V.valuation u ≠ 1) :
    ∃ s ∈ X.PointwiseFixingSubgroup M, s • V = V ∧ ∃ m y, y ^ p ^ m = u ∧ s y ≠ y := by
  let L := M ⊔ (Qb p)⟮u⟯
  have uL : u ∈ L := (le_sup_right : _ ≤ L) (mem_adjoin_simple_self _ u)
  obtain ⟨⟨w, hw⟩, ⟨s, cg⟩, H⟩ := lp_cg padicSimpson_w0 p X hp L u uL t (gm_mem_fx_of_fg (fg_sup fg (fg_adjoin_of_finite (Set.finite_singleton u)))) V v
  obtain ⟨w0, H, -⟩ := H w hw
  obtain ⟨j, e⟩ := H u uL (transcendental_sub_const_and_ne_zero t 0).2
  refine ⟨s, Fx_le_Fx_of_subset (le_sup_left : M ≤ L) cg.1, cg.2.1, j.natAbs, ?_⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq u (NeZero.pos (p ^ j.natAbs))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq w (NeZero.pos (p ^ j.natAbs))
  refine ⟨y, hy, fun f => n ?_⟩
  obtain ⟨g, eg⟩ := exists_geometric_element_eq_ringEquiv (M := L) s.toRingEquiv (mem_Fx_iff_forall_apply_eq.1 cg.1)
  have q : (r ^ j / y) ^ p ^ j.natAbs = w ^ j / u := by rw [div_pow, hy, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hr]
  have r0 : r ≠ 0 := fun o => w0 (by rw [← hr, o, zero_pow (NeZero.ne _)])
  have y0 : y ≠ 0 := fun o => (transcendental_sub_const_and_ne_zero t 0).2 (by rw [← hy, o, zero_pow (NeZero.ne _)])
  have a := inertia_fixes_root_of_valuation_eq_one (y := r ^ j / y) (m := j.natAbs) (Pl_Qb_iff_Pl_padic.2 v) (u := g) ((inertia_iff_decomposition v g.1).2 fun z => by rw [eg]; exact (smul_valuationSubring_eq_iff₂.1 cg.2.1 z).symm)
    (by rw [q]; exact g.1.commutes ⟨_, div_mem (zpow_mem hw.1 j) uL⟩) (by rw [q, map_div₀, map_zpow₀, ← e, div_self ((map_ne_zero _).2 (transcendental_sub_const_and_ne_zero t 0).2)])
  rw [eg] at a
  change s (r ^ j / y) = _ at a
  rw [map_div₀, map_zpow₀, f, cg.2.2 w _ r hw hr, mul_zpow, div_left_inj' y0, mul_eq_right₀ (zpow_ne_zero _ r0), ← map_zpow₀, map_eq_one_iff _ X.c.injective, (X.ep _).1.zpow_eq_one_iff_dvd] at a
  rw [e, Int.eq_zero_of_dvd_of_natAbs_lt_natAbs a (by rw [Int.natAbs_natCast]; exact Nat.lt_pow_self (Fact.out : p.Prime).one_lt), zpow_zero]
variable [IsTopologicalGroup Q] [T2Space Q]
theorem root_fixed_of_valuation_eq_one_of_mem_nu (G : IsProPCurveGroup p C k) (hJ : A.J = X.PointwiseFixingSubgroup M) (hI : InducesGroupMap A.J A.π .refl k) {y : X.Ω} {m : ℕ} (h : y ^ p ^ m ∈ A.LayerFunctionSet ⊥)
    (o : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → V.comap (algebraMap M X.Ω) ∉ C → V.valuation (y ^ p ^ m) = 1) {w : ProPGrothendieck.Ge M} (hw : w ∈ MaxProPUnramifiedKernel M C p) : w.1 y = y := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨N, hN⟩ := exists_layer_mem_fibreSums ⟨M, C, k, G, hJ, hI⟩ h
  obtain ⟨N', n, a, ⟨e, b⟩, c⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M (C := C) (p := p) (h := k) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu ..⟩ N N.isOpen N.one_mem
  have f : ∀ u : ProPGrothendieck.Ge M, k u ∈ N' → u.1 (y ^ p ^ m) = y ^ p ^ m := fun u i => hN _ ⟨(mem_J_and_proj_eq hJ hI u).1, (mem_J_and_proj_eq hJ hI u).2.symm ▸ c i⟩
  let H := N'.comap k ⊓ (MulAction.stabilizer (X.Ω ≃ₐ[M] X.Ω) y).comap (ProPGrothendieck.Ge M).subtype
  have ho : IsOpen (H : Set (ProPGrothendieck.Ge M)) := (a.preimage G.2.1).inter ((isOpen_stabilizer_algEquiv M y).preimage continuous_subtype_val)
  have := H.quotient_finite_of_isOpen ho
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  refine (H.normalCore_le (Subgroup.mem_sInf.1 hw H.normalCore ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)),
    IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun x => ⟨e + m, ?_⟩), fun V v d s i g => ?_⟩)).2
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
    intro g
    have q : g * x ^ p ^ e * g⁻¹ ∈ N'.comap k := (n.comap k).conj_mem _ (show k _ ∈ N' by rw [map_pow, ← b]; exact N'.pow_index_mem _) g
    obtain ⟨c, c1, c2⟩ := exists_rootOfUnity_mul_of_map_pow_eq _ (f _ q)
    rw [← conj_pow]
    exact ⟨pow_mem q _, (pow_apply_of_eigenvector_const_mul _ c2 _).trans (by simp [c1])⟩
  · have v' := Pl_Qb_iff_Pl_padic.2 (Pl_smul_valuationSubring (Pl_Qb_iff_Pl_padic.1 v) (restrictScalarsAut₂ g))
    have d' : (restrictScalarsAut₂ g • V).comap (algebraMap M X.Ω) ∉ C := by
      convert d using 2
      ext z
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← apply_mem_smul_valuationSubring_iff (s := restrictScalarsAut₂ g) (V := V), show restrictScalarsAut₂ g (algebraMap M X.Ω z) = _ from g.1.commutes z]
    have i' : FinitelyGeneratedFields.In _ (g * s * g⁻¹).1 := inertia_smul_of_intertwines (restrictScalarsAut₂ g) (fun x => congrArg (fun z => g.1 (s.1 z)) (g.1.symm_apply_apply x)) i
    have z : g * s * g⁻¹ ∈ k.ker := G.2.2.2 ▸ Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 _ v' d' _ i'
    have q : k (g * s * g⁻¹) ∈ N' := (show k _ = 1 from z) ▸ N'.one_mem
    exact ⟨q, inertia_fixes_root_of_valuation_eq_one v' i' (f _ q) (o _ v' d')⟩
theorem exists_unit_off_cusps_of_ut (hp : p ≠ 2) (G : IsProPCurveGroup p C k) (hJ : A.J = X.PointwiseFixingSubgroup M) (hI : InducesGroupMap A.J A.π .refl k) (h : HasNonconstantProPUnit p M C) : ∃ u, A.IsUnitFunction ⊥ u := by
  obtain ⟨u, t, f, o⟩ := h
  have kr : ∀ w, A.π (restrictScalarsAut₂ w) = 1 → w ∈ MaxProPUnramifiedKernel M C p := fun w e => G.2.2.2 ▸ ((mem_J_and_proj_eq hJ hI w).2.symm.trans e : w ∈ k.ker)
  have l : u ∈ A.LayerFunctionSet ⊥ := fun s m => by
    obtain ⟨w, rfl⟩ := exists_galois_elem_eq_of_mem_J hI m.1
    exact f w (kr w m.2)
  refine ⟨u, t, l, fun V v => or_iff_not_imp_right.2 fun n => ?_⟩
  obtain ⟨s, m, e, j, y, rfl, hy⟩ := exists_inertia_moves_root_of_nonunit hp G.1.1 t v n
  rw [← hJ] at m
  refine ⟨v, s, m, e, fun z => hy ?_⟩
  obtain ⟨w, rfl⟩ := exists_galois_elem_eq_of_mem_J hI m
  exact root_fixed_of_valuation_eq_one_of_mem_nu G hJ hI l o (kr w z)
end ProPGrothendieck.HyperbolicCurves
