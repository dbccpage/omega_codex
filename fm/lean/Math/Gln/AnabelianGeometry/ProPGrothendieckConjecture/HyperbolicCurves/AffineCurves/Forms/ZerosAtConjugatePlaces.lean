import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.RankFactorization.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.LevelDimension.Level
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {R R' : X.Au → Prop}
theorem nearOne_mono (h : HoldsNearIdentity₃ X R) (k : ∀ s, R s → R' s) : HoldsNearIdentity₃ X R' := h.imp fun _ o => ⟨o.1, fun s m => k s (o.2 s m)⟩
theorem nearOne_forall {I : Type} [Finite I] {R : I → X.Au → Prop} (h : ∀ i, HoldsNearIdentity₃ X (R i)) : HoldsNearIdentity₃ X fun s => ∀ i, R i s := by
  choose S f k using h
  exact ⟨⋃ i, S i, Set.finite_iUnion f, fun s m i => k i s (mem_Fx_iff_forall_apply_eq.2 fun z o => mem_Fx_iff_forall_apply_eq.1 m z (Set.mem_iUnion.2 ⟨i, o⟩))⟩
theorem nearOne_and (h : HoldsNearIdentity₃ X R) (k : HoldsNearIdentity₃ X R') : HoldsNearIdentity₃ X fun s => R s ∧ R' s := by
  obtain ⟨S, f, a⟩ := h
  obtain ⟨S', f', a'⟩ := k
  exact ⟨S ∪ S', f.union f', fun s m => ⟨a s (mem_Fx_iff_forall_apply_eq.2 fun z o => mem_Fx_iff_forall_apply_eq.1 m z (.inl o)), a' s (mem_Fx_iff_forall_apply_eq.2 fun z o => mem_Fx_iff_forall_apply_eq.1 m z (.inr o))⟩⟩
theorem nearOne_res_smul_eq (a : Qb p) : HoldsNearIdentity₃ X fun s => X.res s • (a : ℂ_[p]) = a := ⟨{X.c a}, Set.finite_singleton _, fun s m => by
  beta_reduce
  rw [padicAbsGalois_smul_coe, X.c.injective ((c_res_apply s a).trans (mem_Fx_iff_forall_apply_eq.1 m _ rfl))]⟩
theorem galois_smul_sum_mul (σ : padicAbsGaloisGroup p) {n : ℕ} (a b : Fin n → ℂ_[p]) : σ • ∑ i, a i * b i = ∑ i, σ • a i * σ • b i :=
  (map_sum (MulSemiringAction.toRingHom _ ℂ_[p] σ) _ _).trans (Finset.sum_congr rfl fun _ _ => map_mul _ _ _)
theorem additive_cocycle_inv {O : Subgroup Q} {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {a} (h : a ∈ O) : l a⁻¹ = -l a :=
  eq_neg_of_add_eq_zero_left (by rw [← trivial_cocycle_map_mul z (inv_mem h) h, inv_mul_cancel, trivial_cocycle_map_one z])
theorem cocycle_conj_eq₂ {O : Subgroup Q} {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {q u : Q} (hq : q ∈ O) (hu : u ∈ O) :
    ψ q⁻¹ * ψ q = 1 ∧ ψ (q⁻¹ * u * q) = ψ u ∧ c (q⁻¹ * u * q) = (ψ q⁻¹ - 1) * c u + ((ψ q⁻¹ * c q) * (ψ u - 1) + c u) := by
  have o : c 1 = 0 := by simpa [z.2.2.1] using (z.2.2.2 1 O.one_mem 1 O.one_mem).2
  have i := z.2.2.2 _ (inv_mem hq) _ hq
  have a := z.2.2.2 _ (inv_mem hq) _ hu
  have b := z.2.2.2 _ (mul_mem (inv_mem hq) hu) _ hq
  rw [inv_mul_cancel, o, z.2.2.1] at i
  refine ⟨i.1.symm, ?_, ?_⟩
  · rw [b.1, a.1]; linear_combination -ψ u * i.1
  · rw [b.2, a.1, a.2]; linear_combination -i.2
variable [IsTopologicalGroup Q] [T2Space Q] {A : Cu X Q}
omit [IsTopologicalGroup Q] in
theorem exists_layer_mem_fibreSums (tg : A.IsProPGroupOfCurve₂) {u} (h : u ∈ A.LayerFunctionSet ⊥) : ∃ N : OpenSubgroup Q, u ∈ A.LayerFunctionSet N.toSubgroup := by
  obtain ⟨M, C, k, G, hJ, hI⟩ := tg
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  let H : Subgroup (ProPGrothendieck.Ge M) := (MulAction.stabilizer (X.Ω ≃ₐ[M] X.Ω) u).comap (ProPGrothendieck.Ge M).subtype
  have o : IsOpen (H : Set (ProPGrothendieck.Ge M)) := (stabilizer_isOpen_of_isIntegral u).preimage continuous_subtype_val
  have kr : k.ker ≤ H := fun v m => by
    let s : X.Au := (v.1.restrictScalars (Qb p)).restrictScalars ℚ_[p]
    have j : s ∈ A.J := hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun z n => v.1.commutes ⟨z, n⟩
    obtain ⟨w, a, b⟩ := hI s j
    obtain rfl : v = w := Subtype.ext (AlgEquiv.ext a)
    exact h s ⟨j, b ▸ m⟩
  have e := Subgroup.comap_map_eq_self kr
  refine ⟨⟨H.map k, (G.2.1.isClosedMap.isQuotientMap G.2.1 G.2.2.1).isOpen_preimage.1 (by rw [← e] at o; exact o)⟩, fun s ⟨j, m⟩ => ?_⟩
  obtain ⟨w, a, b⟩ := hI s j
  have : w ∈ H := e ▸ (show k w ∈ H.map k from b ▸ m)
  exact (a u).trans this
omit [T2Space Q] in
theorem normal_of_ch {O : Subgroup Q} (h : SubgroupLayerCondition O) : O.Normal := ⟨fun n m g => (h (MulAut.conj g) (show Continuous fun x => g * x * g⁻¹ by fun_prop) n).2 m⟩
omit [IsTopologicalGroup Q] [T2Space Q] in
theorem weight_one_class_no_weight_zero_part (hp : p ≠ 2) (tt : TT) {O : Subgroup Q} (ch : SubgroupLayerCondition O) (ga : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ) {m n : ℕ} {e : Fin m → Q → ℂ_[p]} {l : Fin n → Q → ℂ_[p]} (he : ∀ i, A.HasWeight₂ O 0 (e i)) (hl : ∀ i, A.HasWeight₂ O 1 (l i))
    (un : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O 1 c → ∃! a : (Fin m → ℂ_[p]) × (Fin n → ℂ_[p]), ∀ u ∈ O, c u = ∑ i, a.1 i * e i u + ∑ i, a.2 i * l i u) {c} (hc : A.HasWeight₂ O 1 c) : ∃ b : Fin n → ℂ_[p], ∀ u ∈ O, c u = ∑ i, b i * l i u := by
  obtain ⟨⟨a, b⟩, h, uq⟩ := un c hc.1
  suffices a = 0 from ⟨b, fun u m => by simpa [this] using h u m⟩
  obtain ⟨S, f, k⟩ := nearOne_and (nearOne_and ga hc.2) (nearOne_and (nearOne_forall fun i => (he i).2) (nearOne_forall fun i => (hl i).2))
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V v.1).2.2.2 S f
  refine funext fun i => (tt p U (a i) hp).1 (-1) (fun σ m => ?_) (by decide)
  obtain ⟨s, s1, -, rfl⟩ := hU σ m
  obtain ⟨⟨⟨κ, g⟩, k1⟩, k2, k3⟩ := k s s1
  have z : zC p (X.χ s) ≠ 0 := ((X.χ s).isUnit.map (zC p)).ne_zero
  have := uq (fun i => (X.res s)⁻¹ • ((zC p (X.χ s))⁻¹ * a i), fun i => (X.res s)⁻¹ • b i) fun u m => MulAction.injective (X.res s) (mul_left_cancel₀ z (by
    have y := k1 κ g u m
    rw [h _ ((ch κ g.1 u).2 m), pow_one] at y
    simp only [k2 _ κ g u m, k3 _ κ g u m, pow_zero, pow_one, one_mul] at y
    have w : ∀ x : ℂ_[p], X.res s • (X.res s)⁻¹ • x = x := smul_inv_smul _
    refine y.symm.trans ?_
    simp only [smul_add, Finset.smul_sum, smul_mul' (X.res s), mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> erw [w] <;> field_simp <;> rfl))
  have := congrFun (congrArg Prod.fst this) i
  rw [zpow_neg_one]
  exact (inv_smul_eq_iff.1 this).symm
variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem cocycle_finset_sum_and_form_sum (hp : p ≠ 2) (co : RestrictionCompositionFormRules) (O : OpenSubgroup Q) {I : Type} (T : Finset I) {l : I → Q → ℂ_[p]} (h : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (l i)) (b : I → ℂ_[p]) :
    NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (∑ i ∈ T, b i • l i) ∧ A.bz 1 (∑ i ∈ T, b i • l i) = ∑ i ∈ T, b i • A.bz 1 (l i) := by
  classical
  have C := (co p X hp _ _ _ Q _ A.mp O).2 1
  induction T using Finset.induction_on with
  | empty => exact ⟨d1_zero _, by simpa using (C 0 (d1_zero _)).2.1 1 0 (d1_zero _)⟩
  | insert i T n k =>
    rw [Finset.sum_insert n, Finset.sum_insert n, ← k.2]
    exact ⟨d1_lin _ (h i) k.1, (C _ (h i)).2.1 _ _ k.1⟩
theorem form_zero_at_conjugate_place (hp : p ≠ 2) (co : RestrictionCompositionFormRules) (O : OpenSubgroup Q) {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c) {V W : A.P} (h : A.AreConjugatePlaces₂ O.toSubgroup V W) (v : A.bz ψ c V = 0) (w : A.bz ψ (ψ - 1) W = 0) : A.bz ψ c W = 0 := by
  obtain ⟨s, ⟨j, m⟩, e⟩ := h
  have C := (co p X hp _ _ _ Q _ A.mp O).2 ψ
  have z1 := d1_lin (ψ (A.π s)⁻¹ * c (A.π s)) (twistedCocycle_character_sub_one z) z
  have z2 := d1_lin (ψ (A.π s)⁻¹ - 1) z z1
  have k := (C c z).2.2.2 s j V W e.symm
  rw [← (C _ z2).1 _ _ (fun u n => (cocycle_conj_eq₂ z m n).2.1.symm) (fun u n => (cocycle_conj_eq₂ z m n).2.2.symm), (C c z).2.1 _ _ z1, (C _ (twistedCocycle_character_sub_one z)).2.1 _ _ z] at k
  have o := (cocycle_conj_eq₂ z m m).1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k
  change _ * A.bz ψ c W + (_ * A.bz ψ (ψ - 1) W + A.bz ψ c W) = A.bz ψ c V at k
  rw [v, w] at k
  linear_combination ψ (A.π s) * k - A.bz ψ c W * o
end ProPGrothendieck.HyperbolicCurves
