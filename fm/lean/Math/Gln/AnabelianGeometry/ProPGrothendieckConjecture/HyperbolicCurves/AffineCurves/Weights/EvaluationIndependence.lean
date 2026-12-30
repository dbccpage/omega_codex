import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem e1_span {F L C E : Type} [Field F] [Field L] [Field C] [Algebra F L] [Algebra L C] [Algebra F C] [IsScalarTower F L C] {n : ℕ} (H : Submodule F (E → F))
    (hH : ∀ l : Fin (n + 1) → H, ¬ LinearIndependent F l) (K : Submodule F C) [FiniteDimensional F K] (hK : ∀ z ∈ K, ∃ a : L, algebraMap L C a = z) (l : Fin (n + 1) → E → K)
    (hl : ∀ i (φ : K →ₗ[F] F), φ ∘ l i ∈ H) : ∃ c : Fin (n + 1) → L, c ≠ 0 ∧ ∀ e, ∑ i, algebraMap L C (c i) * l i e = 0 := by
  have r : Module.rank F H < (n + 1 : ℕ) := not_le.1 fun a => by
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 a
    exact hH v hv
  have : Module.Finite F H := Module.rank_lt_aleph0_iff.1 (r.trans Cardinal.natCast_lt_aleph0)
  have r' := Module.finrank_lt_of_rank_lt r
  let b := Module.finBasis F H
  let k := Module.finBasis F K
  choose a ha using fun j => hK _ (k j).2
  let α : Fin (n + 1) → _ → L := fun i m => ∑ j, b.repr ⟨_, hl i (k.coord j)⟩ m • a j
  have dep : ¬ LinearIndependent L α := fun h => by
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i, ci⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨c, fun z => ci (congrFun z i), fun e => ?_⟩
  have q : ∀ i, (l i e : C) = ∑ m, (b m).1 e • algebraMap L C (α i m) := fun i => by
    have : ∀ j, k.repr (l i e) j = ∑ m, (b m).1 e * b.repr ⟨_, hl i (k.coord j)⟩ m := fun j => by
      refine (congrFun (congrArg Subtype.val (b.sum_repr ⟨_, hl i (k.coord j)⟩)) e).symm.trans ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    have g : ∀ (z : F) (y : L), algebraMap L C (z • y) = z • algebraMap L C y := fun z y => map_smul (IsScalarTower.toAlgHom F L C) z y
    rw [← k.sum_repr (l i e)]
    simp only [α, Submodule.coe_sum, Submodule.coe_smul, this, ← ha, map_sum, g, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  simp only [q, Finset.mul_sum, mul_smul_comm, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.smul_sum, ← map_sum, show ∑ i, c i * α i m = 0 by simpa using congrFun hc m, map_zero, smul_zero]
variable {p : ℕ} [Fact p.Prime]
def nearOneFilter₂ (X : ClosedCurveField p) : Filter X.Au where
  sets := {A | HoldsNearIdentity₃ X (· ∈ A)}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨S, f, h⟩ l => ⟨S, f, fun s m => l (h s m)⟩
  inter_sets := fun ⟨S, f, h⟩ ⟨T, g, k⟩ => ⟨S ∪ T, f.union g, fun s m => ⟨h s (Fx_le_Fx_of_subset Set.subset_union_left m), k s (Fx_le_Fx_of_subset Set.subset_union_right m)⟩⟩
theorem e1_cont {E M : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace M] (f : E → M) (o : M → M → M) (z : M) (c : ∀ a, Continuous (o a))
    (h : ∀ a b, f (a * b) = o (f a) (f b)) (u : ∀ a, o a z = a) (t : Tendsto f (𝓝 1) (𝓝 z)) : Continuous f := continuous_iff_continuousAt.2 fun g => by
  have : Tendsto (fun a => g⁻¹ * a) (𝓝 g) (𝓝 1) := (continuous_const_mul g⁻¹).tendsto' _ _ (inv_mul_cancel g)
  have := ((c (f g)).tendsto' z _ (u _)).comp (t.comp this)
  exact this.congr fun a => by simp [← h]
theorem e1_dep (ca : CompactMatrixGroupHoms) (hp : p ≠ 2) (X : ClosedCurveField p) {t : X.Ω} (ht : Transcendental (Qb p) t) {S : Set X.Ω} {d : ℕ} (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]) (l : Fin (d ^ 2 + 1) → X.Au → ℂ_[p])
    (K : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] (hK : ∀ z ∈ K, ∃ a : Qb p, (a : ℂ_[p]) = z) (r1 : ρ 1 = 1) (rt : Tendsto ρ (nearOneFilter₂ X) (𝓝 1)) (lt : ∀ i, Tendsto (l i) (nearOneFilter₂ X) (𝓝 0))
    (h : ∀ s ∈ X.PointwiseFixingSubgroup S, (∀ i, l i s ∈ K ∧ (ρ s = 1 → l i s = 0)) ∧ ∀ s' ∈ X.PointwiseFixingSubgroup S, ρ (s * s') = ρ s * ρ s' ∧ ∀ i, l i (s * s') = l i s + l i s') :
    ∃ c : Fin (d ^ 2 + 1) → Qb p, c ≠ 0 ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t S), ∑ i, (c i : ℂ_[p]) * l i s = 0 := by
  let F := IntermediateField.adjoin ℚ_[p] (insert t S)
  have al := ((ev_holds₂ p X hp).2 t ht).1
  have : Algebra.IsAlgebraic F X.Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le
    (A := (IntermediateField.adjoin ℚ_[p] {t}).toSubalgebra) (B := F.toSubalgebra) (IntermediateField.adjoin.mono _ _ _ (by simp))⟩
  have : IsAlgClosure F X.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  let ι : (X.Ω ≃ₐ[F] X.Ω) → X.Au := fun e => e.restrictScalars ℚ_[p]
  have m : ∀ e, ι e ∈ X.PointwiseFixingSubgroup S := fun e => mem_Fx_iff_forall_apply_eq.2 fun z hz => e.commutes ⟨z, IntermediateField.subset_adjoin _ _ (.inr hz)⟩
  have ti : Tendsto ι (𝓝 1) (nearOneFilter₂ X) := fun A ⟨T, f, k⟩ => mem_map.2 (mem_of_superset ((eventually_all_finite f).2 fun z _ =>
    (stabilizer_isOpen_of_isIntegral (K := F) z).mem_nhds (Subgroup.one_mem _)) fun e he => k _ (mem_Fx_iff_forall_apply_eq.2 he))
  let ρ' : (X.Ω ≃ₐ[F] X.Ω) →* Matrix (Fin d) (Fin d) ℤ_[p] := ⟨⟨ρ ∘ ι, r1⟩, fun a b => ((h _ (m a)).2 _ (m b)).1⟩
  have rc : Continuous ρ' := e1_cont _ (· * ·) 1 continuous_const_mul (map_mul ρ') mul_one (rt.comp ti)
  let H : Submodule ℚ_[p] ((X.Ω ≃ₐ[F] X.Ω) → ℚ_[p]) := Submodule.ofLinearComb {f | Continuous f ∧ ∀ a b, f (a * b) = f a + f b ∧ (ρ' a = 1 → f a = 0)}
    ⟨0, continuous_const, by simp⟩ fun f hf g hg a b => ⟨(hf.1.const_smul a).add (hg.1.const_smul b), fun u v =>
      ⟨by simp only [Pi.add_apply, Pi.smul_apply, (hf.2 u v).1, (hg.2 u v).1, smul_eq_mul]; ring, fun z => by simp [(hf.2 u v).2 z, (hg.2 u v).2 z]⟩⟩
  obtain ⟨c, c0, hc⟩ := e1_span (L := Qb p) H (fun f li => ca p d _ ρ' (fun i => (f i).1) hp rc (fun i => (f i).2) (li.map' H.subtype H.ker_subtype)) K hK
    (fun i e => ⟨l i (ι e), ((h _ (m e)).1 i).1⟩) fun i φ => ⟨φ.continuous_of_finiteDimensional.comp (Continuous.subtype_mk
      (e1_cont _ (· + ·) 0 continuous_const_add (fun a b => ((h _ (m a)).2 _ (m b)).2 i) add_zero ((lt i).comp ti)) _), fun a b =>
      ⟨(congrArg φ (Subtype.ext (((h _ (m a)).2 _ (m b)).2 i))).trans (map_add φ _ _), fun z => (congrArg φ (Subtype.ext (((h _ (m a)).1 i).2 z))).trans (map_zero φ)⟩⟩
  refine ⟨c, c0, fun s hs => hc { s with commutes' := fun z => ?_ }⟩
  have : F ≤ IntermediateField.fixedField (X.PointwiseFixingSubgroup (insert t S)) := IntermediateField.adjoin_le_iff.2 fun y hy g => mem_Fx_iff_forall_apply_eq.1 g.2 y hy
  exact this z.2 ⟨s, hs⟩
theorem e1_gen {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {n : ℕ} {x : Fin n → Q}
    (h : Fr p O x) (H : Subgroup O) (c : IsClosed (H : Set O)) (m : ∀ i (z : O), z = x i → z ∈ H) (u : O) : u ∈ H := by
  obtain ⟨o, ix, z, hz, h⟩ := h
  by_contra nu
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((o.isOpenMap_subtype_val _ c.isOpen_compl).preimage (continuous_const_mul u.1)) ⟨u, nu, by simp⟩
  obtain ⟨e, he⟩ := ix N.toOpenSubgroup
  have : Finite (Q ⧸ N.toSubgroup) := Nat.finite_of_card_ne_zero (he.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have P : IsPGroup p (Q ⧸ N.toSubgroup) := .of_card he
  let t := (QuotientGroup.mk' N.toSubgroup).comp O.subtype
  have : DiscreteTopology (Q ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have lc : IsLocallyConstant t := (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  obtain ⟨t', ⟨a, b⟩, -⟩ := h (H.map t) (P.to_subgroup _) fun i => ⟨t (z i), z i, m i _ (hz i).symm, rfl⟩
  have e := (h _ P (t ∘ z)).unique ⟨lc, rfl⟩ (y₂ := (H.map t).subtype.comp t') ⟨a.comp Subtype.val, congrArg (Subtype.val ∘ ·) b⟩
  obtain ⟨v, hv, q⟩ : t u ∈ H.map t := (DFunLike.congr_fun e u).symm ▸ (t' u).2
  obtain ⟨w, hw, q'⟩ := hN (QuotientGroup.eq.1 q.symm)
  exact hw ((Subtype.ext (by simpa using q') : w = v) ▸ hv)
theorem e1_ev (hp : p ≠ 2) (zz : InfiniteZerosVanishing) {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} (ht : Transcendental (Qb p) t) (hB : B.Finite) {n : ℕ} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G)
    (m : ∀ i (V : X.PP t Bᶜ), G i ∈ V.1) (a : Fin n → ℂ_[p]) (h : ∀ V : X.PP t Bᶜ, ∑ i, a i * X.ev V (G i) = 0) : a = 0 := by
  funext j
  refine (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun φ => Fintype.linearIndependent_iff.1 li (fun i => φ (a i)) ?_ j
  by_contra z
  refine (zz p X hp t B ht hB).2.1 ((((ev_holds₂ p X hp).2 t ht).2.2 _ z).subset ?_)
  rintro _ ⟨W, -, rfl⟩ k
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (k W.1 ⟨W.2.1, W.2.2.1, rfl⟩)).2 ?_
  have := congrArg φ (h W)
  simp only [Algebra.smul_def]
  refine (place_ev_sum W.2.1 _ _ fun i _ => mul_mem (c_mem_valuationSubring W.2.1 _) (m i W)).trans ?_
  rw [← map_zero φ, ← this, map_sum]
  exact Finset.sum_congr rfl fun i _ => (place_ev_c_mul W.2.1 _ (m i W)).trans (by rw [PadicComplex.coe_eq, mul_comm (a i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm])
end ProPGrothendieck.HyperbolicCurves
