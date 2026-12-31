import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.LinearIndependence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.Scalars

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q}
theorem character_map_eq_of_tv (ec : CharactersCocyclesFromValues) (wa : RingLawsAndGerms) (cn : FreeLineConnected) (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p O x) (ch : SubgroupLayerCondition O) {g : MulAut Q} (tv : IsTrivialOnHoms p O g) (ψ : CharacterSpace₂ p O) {u : Q} (hu : u ∈ O) : ψ.1 (g u) = ψ.1 u := by
  classical
  obtain ⟨l, hb, fe⟩ := (ec p Q O r x hp r1 fr).2.2.1
  have a := (wa p Q O r x hp r1 fr).1
  have gu := (ch g tv.1 u).2 hu
  let o : CharacterSpace₂ p O := ⟨fun u => if u ∈ O then 1 else 0, d1_mono le_rfl (d1_zero O) fun u hu => if_pos hu, fun u hu => if_neg hu⟩
  refine sub_eq_zero.1 (congrFun ((cn p Q O r x hp r1 fr).2.2 l hb fe _ (sub_mem (a (g u)) (a u)) o ⟨0, fun u hu => by simp [o, hu]⟩
    ⟨⟨0, fun k => by simp⟩, fun z φ _ h => ?_⟩) ψ)
  simp [h _ hu, h _ gu, o, hu, gu, tv.2 l hb.1 u hu, sv]
theorem exists_openNormal_trace_ne_zero {ζ : CharacterSpace₂ p O} (H : scalarCommutatorHypotheses x ζ) (r1 : 1 ≤ r) (o : IsOpen (O : Set Q)) : ∃ K : OpenNormalSubgroup Q, ∀ κ ∈ characterStabilizer₇ ζ, (∀ u, u⁻¹ * κ⁻¹ u ∈ K) → (normalizedActionMatrix x ζ κ).trace ≠ 0 := by
  let e := fun j : Fin r => ec O x ζ.1 (Pi.single j.succ 1)
  let Φ : (Fin (r + 1) → Q) → ℂ_[p] := fun v => ∑ j : Fin r, ((ζ.1 (x 0) - 1) * e j (x j.succ * v j.succ) - (ζ.1 (x j.succ) - 1) * e j (x 0 * v 0))
  have c : ∀ j i, ContinuousAt (fun v : Fin (r + 1) → Q => e j (x i * v i)) 1 := fun j i =>
    ContinuousAt.comp (g := e j) (by simpa using (H.ec _).1.2.1.continuousAt (o.mem_nhds (H.xo i))) (continuous_const.mul (continuous_apply i)).continuousAt
  have cΦ : ContinuousAt Φ 1 := tendsto_finsetSum _ fun j _ => (continuousAt_const.mul (c j _)).sub (continuousAt_const.mul (c j _))
  have n : Φ 1 ≠ 0 := by
    have : ∀ j : Fin r, (ζ.1 (x 0) - 1) * e j (x j.succ) - (ζ.1 (x j.succ) - 1) * e j (x 0) = ζ.1 (x 0) - 1 := fun j => (congrFun (cocycleCoords_ec_single H j) j).trans (Pi.single_eq_same _ _)
    simp only [Φ, Pi.one_apply, mul_one, this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 r1)) H.ne
  have ev := cΦ.eventually_ne n
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at ev
  obtain ⟨I, -, t, ht, sb⟩ := ev
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_interior (s := ⋂ i, t i)) (mem_interior_iff_mem_nhds.2 (Filter.iInter_mem.2 ht))
  refine ⟨K, fun κ k h => ?_⟩
  have m : (fun i => (x i)⁻¹ * κ⁻¹ (x i)) ∈ I.pi t := fun i _ => Set.mem_iInter.1 (interior_subset (hK (h (x i)))) i
  have := sb m
  rw [normalizedActionMatrix, Matrix.trace_smul, mx, k.2]
  simp only [Φ, e, Set.mem_setOf_eq, mul_inv_cancel_left] at this
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Function.comp, ← MulAut.inv_def, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero H.ne) this
omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem coboundary_of_vanishing_on_openNormal {ζ : CharacterSpace₂ p O} (H : scalarCommutatorHypotheses x ζ) (K : OpenNormalSubgroup Q) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) (h : ∀ u ∈ K, c u = 0) : CharacterCochainCondition O ζ.1 c := by
  have m := fun a ha b hb => (z.2.2.2 a ha b hb).1
  have k : ∀ u ∈ O, ζ.1 u = 1 → c u = 0 := fun u hu e => by
    have : ∀ k : ℕ, c (u ^ k) = k * c u := fun k => by
      induction k with
      | zero => simpa using h 1 K.one_mem
      | succ k ih => rw [pow_succ', (z.2.2.2 _ hu _ (pow_mem hu k)).2, ih, e]; push_cast; ring
    have f := K.toSubgroup.quotient_finite_of_isOpen K.isOpen
    have := (this _).symm.trans (h _ (K.toSubgroup.pow_index_mem u))
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Subgroup.index_ne_zero_of_finite))
  refine (cocycleCoords_eq_zero_iff_bo H z).1 (funext fun j => ?_)
  have a := H.xo 0
  have b := H.xo j.succ
  have i : ζ.1 (x 0 * x j.succ * (x j.succ * x 0)⁻¹) = 1 := by
    rw [m _ (mul_mem a b) _ (inv_mem (mul_mem b a)), m _ a _ b, mul_comm (ζ.1 _), ← m _ b _ a, ← m _ (mul_mem b a) _ (inv_mem (mul_mem b a)), mul_inv_cancel, z.2.2.1]
  have d := mul_mem (mul_mem a b) (inv_mem (mul_mem b a))
  have e := (z.2.2.2 _ d _ (mul_mem b a)).2
  rw [inv_mul_cancel_right, i, k _ d i, (z.2.2.2 _ a _ b).2, (z.2.2.2 _ b _ a).2] at e
  change (ζ.1 (x 0) - 1) * c (x j.succ) - (ζ.1 (x j.succ) - 1) * c (x 0) = 0
  linear_combination e
omit [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] in
def trivialOnHomsSubgroup₃ (p : ℕ) [Fact p.Prime] (ch : SubgroupLayerCondition O) : Subgroup (MulAut Q) where
  carrier := {g | IsTrivialOnHoms p O g}
  mul_mem' := fun {a b} h h' => ⟨h.1.comp h'.1, fun l z u hu => (h.2 l z _ ((ch b h'.1 u).2 hu)).trans (h'.2 l z u hu)⟩
  one_mem' := ⟨continuous_id, fun _ _ _ _ => rfl⟩
  inv_mem' := fun {a} h => ⟨continuous_mulAut_inv₃ h.1, fun l z u hu => by simpa using (h.2 l z _ ((ch _ (continuous_mulAut_inv₃ h.1) u).2 hu)).symm⟩
omit [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] in
theorem tv_conj₂ (ch : SubgroupLayerCondition O) {κ g : MulAut Q} (k : Continuous κ) (h : IsTrivialOnHoms p O g) : IsTrivialOnHoms p O (κ * g * κ⁻¹) :=
  ⟨(k.comp h.1).comp (continuous_mulAut_inv₃ k), fun l z u hu => by simpa using h.2 (l ∘ κ) (zc_comp_mulAut_of_mapsTo z k fun u => (ch κ k u).2) _ ((ch _ (continuous_mulAut_inv₃ k) u).2 hu)⟩
omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem tv_mulAut_conj_of_mem {q : Q} (hq : q ∈ O) : IsTrivialOnHoms p O (MulAut.conj q) := ⟨continuous_mulAut_conj q, fun l z u hu => by
  simpa using d1_conj z (inv_mem hq) hu rfl⟩
omit [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] in
def galoisInducedSubgroup (A : Cu X Q) (S : Set X.Ω) : Subgroup (MulAut Q) where
  carrier := {κ | ∃ s ∈ X.PointwiseFixingSubgroup S, A.IsCompatibleAutomorphismPair s κ}
  mul_mem' := fun ⟨s, hs, h⟩ ⟨s', hs', h'⟩ => ⟨s * s', mul_mem hs hs', h.1.comp h'.1, fun g hg => by
    obtain ⟨a, -, c⟩ := h'.2 g hg
    obtain ⟨a', -, c'⟩ := h.2 _ a
    have b := (h'.2 _ (h.2 g hg).2.1).2.1
    rw [c] at c'
    simp only [mul_assoc, mul_inv_rev] at a' b c' ⊢
    exact ⟨a', b, c'⟩⟩
  one_mem' := ⟨1, one_mem _, continuous_id, fun g hg => by simpa using hg⟩
  inv_mem' := fun ⟨s, hs, h⟩ => ⟨s⁻¹, inv_mem hs, continuous_mulAut_inv₃ h.1, fun g hg => by
    obtain ⟨a, b, -⟩ := h.2 g hg
    have c := (h.2 _ b).2.2
    rw [show s * (s⁻¹ * g * s) * s⁻¹ = g by group] at c
    rw [inv_inv, c, MulAut.inv_apply_self]
    exact ⟨b, a, rfl⟩⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_zeta_pow_eq_of_pow_eq_one (X : ClosedCurveField p) {m : ℕ} {z : ℂ_[p]} (h : z ^ p ^ m = 1) : ∃ e < p ^ m, (X.ζ m : ℂ_[p]) ^ e = z := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ((X.ep m).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective).eq_pow_of_pow_eq_one h
theorem exists_cocycles_form_zero_and_ne_zero (cw : KernelDimension) (hp : p ≠ 2) (A : Cu X Q) (tg : A.IsProPGroupOfCurve₂) (r1 : 1 ≤ r) (fr : Fr p O x) {ζ : CharacterSpace₂ p O} (H : scalarCommutatorHypotheses x ζ) (tr : Tr ζ) {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q}
    (g3 : 3 ≤ g) (gr : 2 * g + n = r + 1) (mc : A.IsCuspMarking O a b y) : (∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ A.bz ζ.1 c = 0 ∧ ¬ CharacterCochainCondition O ζ.1 c) ∧ ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ A.bz ζ.1 c ≠ 0 := by
  obtain ⟨⟨-, -, z, hz, -⟩, rl⟩ := mc.1
  have zo : ∀ i, Fin.append (Fin.append a b) (y ∘ .succ) i ∈ O := fun i => hz i ▸ (z i).2
  have ao : ∀ i, a i ∈ O := fun i => by simpa using zo ((i.castAdd g).castAdd n)
  have bo : ∀ i, b i ∈ O := fun i => by simpa only [Fin.append_left, Fin.append_right] using zo ((i.natAdd g).castAdd n)
  have so : ∀ i : Fin n, y i.succ ∈ O := fun i => by simpa using zo (i.natAdd (g + g))
  have yo : ∀ i, y i ∈ O := fun i => i.cases (by
    have h1 : rel a b ∈ O := O.list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => mul_mem (mul_mem (mul_mem (ao i) (bo i)) (inv_mem (ao i))) (inv_mem (bo i)))
    have h2 := O.list_prod_mem (List.forall_mem_ofFn_iff.2 so)
    have h3 := rl ▸ O.one_mem
    rwa [List.ofFn_succ, List.prod_cons, mul_mem_cancel_left h1, mul_mem_cancel_right h2] at h3) so
  obtain ⟨m, hm⟩ := tr
  choose e he he' using fun k => exists_zeta_pow_eq_of_pow_eq_one X (hm _ (inv_mem (yo k)))
  have d := cw p X hp Q A O r x r1 fr g n a b y ζ m e tg ⟨fun u hu q => (H.ch _ (continuous_mulAut_conj q) u).2 hu⟩ mc ⟨m, hm⟩ ⟨_, H.xo 0, sub_ne_zero.1 H.ne⟩ fun k => ⟨he k, by
    rw [he', ← (ζ.2.1.2.2.2 _ (yo k) _ (inv_mem (yo k))).1, mul_inv_cancel, ζ.2.1.2.2.1]⟩
  have pp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have s : ∑ k, e k ≤ (n + 1) * p ^ m := by simpa using Finset.sum_le_card_nsmul Finset.univ e _ fun k _ => (he k).le
  constructor
  · by_contra h
    have : A.Fi O x ζ.1 ≤ Submodule.span ℂ_[p] {(ζ.1 - 1) ∘ x} := Submodule.span_le.2 fun w hw => by
      obtain ⟨c, hc⟩ : CharacterCochainCondition O ζ.1 _ := by_contra fun k => h ⟨_, (H.ec w).1, hw, k⟩
      exact Submodule.mem_span_singleton.2 ⟨c, funext fun i => ((hc _ (H.xo i)).symm.trans (congrFun (H.ec w).2.1 i))⟩
    have := (Submodule.finrank_mono this).trans (finrank_span_le_card _)
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    have := Nat.mul_le_mul_left (p ^ m) this
    have := Nat.mul_le_mul_left (p ^ m) g3
    omega
  · by_contra h
    have : A.Fi O x ζ.1 = ⊤ := eq_top_iff.2 fun w _ => Submodule.subset_span (by_contra fun k => h ⟨_, (H.ec w).1, k⟩)
    rw [this, finrank_top, Module.finrank_fin_fun, ← gr] at d
    nlinarith
end ProPGrothendieck.HyperbolicCurves
