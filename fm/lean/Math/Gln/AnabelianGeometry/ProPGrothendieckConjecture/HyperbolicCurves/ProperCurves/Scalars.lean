import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.KernelPreservation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.NontrivialCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CommutatorCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Topology
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {Q I : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {r : ℕ} (x : I → Q) (ζ : CharacterSpace₂ p O)
  (L : (I → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p]) (b : Fin r → Q → ℂ_[p]) (t : ℂ_[p])
def cochainCoordinateMap : (Q → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p] := L ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] x
structure isCohomologyCoordinateSystem : Prop where
  ch : SubgroupLayerCondition O
  xo : ∀ i, x i ∈ O
  ne : t ≠ 0
  zb : ∀ k, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (b k)
  pe : ∀ k, cochainCoordinateMap x L (b k) = Pi.single k t
  bo : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → (cochainCoordinateMap x L c = 0 ↔ CharacterCochainCondition O ζ.1 c)
def automorphismCoordinateMatrix (κ : MulAut Q) : Matrix (Fin r) (Fin r) ℂ_[p] := .of fun j k => cochainCoordinateMap x L (b k ∘ (κ⁻¹ : MulAut Q)) j
def normalisedAutomorphismMatrix (κ : MulAut Q) : Matrix (Fin r) (Fin r) ℂ_[p] := t⁻¹ • automorphismCoordinateMatrix x L b κ
variable {x ζ L b t} (H : isCohomologyCoordinateSystem x ζ L b t)
include H
theorem matrix_eq_of_mulVec_cocycle_coords_eq {M M' : Matrix (Fin r) (Fin r) ℂ_[p]} (h : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → M *ᵥ cochainCoordinateMap x L c = M' *ᵥ cochainCoordinateMap x L c) : M = M' := by
  ext j k
  have := congrFun (h _ (H.zb k)) j
  rw [H.pe] at this
  simpa [H.ne] using this
variable [CompactSpace Q] [T2Space Q]
theorem mem_characterStabilizer_of_continuous {κ : MulAut Q} (k : Continuous κ) (h : ∀ u ∈ O, ζ.1 (κ u) = ζ.1 u) : κ ∈ characterStabilizer₇ ζ := ⟨k, funext fun u => by
  by_cases c : u ∈ O
  · exact h u c
  · exact (ζ.2.2 _ fun a => c ((H.ch κ k u).1 a)).trans (ζ.2.2 u c).symm⟩
theorem twisted_cocycle_comp_aut {κ : MulAut Q} (k : κ ∈ characterStabilizer₇ ζ) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (c ∘ κ) := by
  have := zc_comp_mulAut_of_mapsTo z k.1 fun u => (H.ch κ k.1 u).2
  rwa [k.2] at this
theorem coords_comp_inv_eq_rep_mulVec {κ : MulAut Q} (k : κ ∈ characterStabilizer₇ ζ) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) : cochainCoordinateMap x L (c ∘ (κ⁻¹ : MulAut Q)) = normalisedAutomorphismMatrix x L b t κ *ᵥ cochainCoordinateMap x L c := by
  have k' := inv_mem k
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (c - ∑ j, (t⁻¹ * cochainCoordinateMap x L c j) • b j) := (cocycleSubmodule ζ).sub_mem z (Submodule.sum_mem _ fun j _ => (cocycleSubmodule ζ).smul_mem _ (H.zb _))
  obtain ⟨a, ha⟩ := (H.bo z').1 (by
    funext j
    simp [H.pe, Finset.sum_apply, Pi.single_apply, mul_comm, H.ne])
  have := (H.bo (twisted_cocycle_comp_aut H k' z')).2 ⟨a, fun u hu => (ha _ ((H.ch _ k'.1 u).2 hu)).trans (by rw [show ζ.1 (κ⁻¹ u) = ζ.1 u from congrFun k'.2 u])⟩
  change cochainCoordinateMap x L (LinearMap.funLeft ℂ_[p] ℂ_[p] (κ⁻¹ : MulAut Q) (c - _)) = 0 at this
  rw [map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at this
  refine this.trans (funext fun j => ?_)
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, normalisedAutomorphismMatrix, automorphismCoordinateMatrix]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.of_apply]
  rw [mul_right_comm]; rfl
theorem cocycle_rep_mul {κ κ' : MulAut Q} (k : κ ∈ characterStabilizer₇ ζ) (k' : κ' ∈ characterStabilizer₇ ζ) : normalisedAutomorphismMatrix x L b t (κ * κ') = normalisedAutomorphismMatrix x L b t κ * normalisedAutomorphismMatrix x L b t κ' := matrix_eq_of_mulVec_cocycle_coords_eq H fun c z => by
  rw [← coords_comp_inv_eq_rep_mulVec H (mul_mem k k') z, ← Matrix.mulVec_mulVec, ← coords_comp_inv_eq_rep_mulVec H k' z, ← coords_comp_inv_eq_rep_mulVec H k (twisted_cocycle_comp_aut H (inv_mem k') z), mul_inv_rev]; rfl
theorem cocycle_rep_one : normalisedAutomorphismMatrix x L b t 1 = 1 := matrix_eq_of_mulVec_cocycle_coords_eq H fun c z => by rw [← coords_comp_inv_eq_rep_mulVec H (one_mem _) z, Matrix.one_mulVec]; rfl
def scalarActingAutomorphisms : Subgroup (MulAut Q) where
  carrier := {κ | κ ∈ characterStabilizer₇ ζ ∧ ∃ a : ℂ_[p], normalisedAutomorphismMatrix x L b t κ = a • 1}
  mul_mem' := fun ⟨h, a, e⟩ ⟨h', a', e'⟩ => ⟨mul_mem h h', a * a', by rw [cocycle_rep_mul H h h', e, e', smul_mul_smul_comm, mul_one]⟩
  one_mem' := ⟨one_mem _, 1, by rw [cocycle_rep_one H, one_smul]⟩
  inv_mem' := fun {κ} ⟨h, a, e⟩ => ⟨inv_mem h, a⁻¹, by
    have := cocycle_rep_mul H h (inv_mem h)
    rw [mul_inv_cancel, cocycle_rep_one H, e, smul_mul_assoc, one_mul] at this
    by_cases c : a = 0
    · rw [c, zero_smul] at this
      rw [← mul_one (normalisedAutomorphismMatrix x L b t κ⁻¹), this]; simp
    · rw [this, smul_smul, inv_mul_cancel₀ c, one_smul]⟩
theorem mem_scalarActingAutomorphisms_iff {κ : MulAut Q} (k : κ ∈ characterStabilizer₇ ζ) : κ ∈ scalarActingAutomorphisms H ↔ ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → CharacterCochainCondition O ζ.1 (c ∘ κ - a • c) := by
  have e : ∀ (a : ℂ_[p]) c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → (CharacterCochainCondition O ζ.1 (c ∘ κ - a • c) ↔ normalisedAutomorphismMatrix x L b t κ⁻¹ *ᵥ cochainCoordinateMap x L c = (a • 1 : Matrix _ _ ℂ_[p]) *ᵥ cochainCoordinateMap x L c) := fun a c z => by
    rw [← H.bo ((cocycleSubmodule ζ).sub_mem (twisted_cocycle_comp_aut H k z) ((cocycleSubmodule ζ).smul_mem a z)), map_sub, map_smul, sub_eq_zero, ← coords_comp_inv_eq_rep_mulVec H (inv_mem k) z, inv_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← inv_mem_iff]
  exact ⟨fun ⟨_, a, h⟩ => ⟨a, fun c z => (e a c z).2 (by rw [h])⟩, fun ⟨a, h⟩ => ⟨inv_mem k, a, matrix_eq_of_mulVec_cocycle_coords_eq H fun c z => (e a c z).1 (h c z)⟩⟩
theorem conj_mem_scalar_subgroup [IsTopologicalGroup Q] {q : Q} (hq : q ∈ O) : MulAut.conj q ∈ scalarActingAutomorphisms H := by
  have m := fun a ha v hb => (ζ.2.1.2.2.2 a ha v hb).1
  have i : ζ.1 q * ζ.1 q⁻¹ = 1 := by rw [← m _ hq _ (inv_mem hq), mul_inv_cancel, ζ.2.1.2.2.1]
  refine (mem_scalarActingAutomorphisms_iff H (mem_characterStabilizer_of_continuous H (continuous_mulAut_conj q) fun u hu => ?_)).2 ⟨ζ.1 q, fun c z => ⟨-c q, fun u hu => ?_⟩⟩
  · rw [MulAut.conj_apply, m _ (mul_mem hq hu) _ (inv_mem hq), m _ hq _ hu]; linear_combination ζ.1 u * i
  · have o : c 1 = 0 := by simpa [z.2.2.1] using (z.2.2.2 1 O.one_mem 1 O.one_mem).2
    have j := (z.2.2.2 _ hq _ (inv_mem hq)).2
    rw [mul_inv_cancel, o] at j
    simp only [Pi.sub_apply, Function.comp, MulAut.conj_apply, Pi.smul_apply, smul_eq_mul]
    rw [(z.2.2.2 _ (mul_mem hq hu) _ (inv_mem hq)).2, (z.2.2.2 _ hq _ hu).2, m _ hq _ hu]
    linear_combination -ζ.1 u * j
theorem cohomologyDim_key {E : Set (MulAut Q)} (sn : Submodule.span ℂ_[p] (automorphismCoordinateMatrix x L b '' E) = ⊤) {m : MulAut Q} (hm : m ∈ characterStabilizer₇ ζ) (tr : (normalisedAutomorphismMatrix x L b t m).trace ≠ 0) (h : ∀ g ∈ E, g ∈ characterStabilizer₇ ζ ∧ g * m * g⁻¹ * m⁻¹ ∈ scalarActingAutomorphisms H) : m ∈ scalarActingAutomorphisms H := by
  have c : ∀ g ∈ E, Commute (automorphismCoordinateMatrix x L b g) (normalisedAutomorphismMatrix x L b t m) := fun g hg => by
    obtain ⟨k, k', a, e⟩ := h g hg
    have i : normalisedAutomorphismMatrix x L b t g⁻¹ * normalisedAutomorphismMatrix x L b t g = 1 := by rw [← cocycle_rep_mul H (inv_mem k) k, inv_mul_cancel, cocycle_rep_one H]
    have e1 := cocycle_rep_mul H k' hm
    rw [inv_mul_cancel_right, e, smul_mul_assoc, one_mul, cocycle_rep_mul H (mul_mem k hm) (inv_mem k), cocycle_rep_mul H k hm] at e1
    have e2 := congrArg Matrix.trace e1
    rw [Matrix.trace_mul_cycle, i, one_mul, Matrix.trace_smul, smul_eq_mul] at e2
    have a1 : a = 1 := mul_right_cancel₀ tr (by rw [← e2, one_mul])
    have e3 : Commute (normalisedAutomorphismMatrix x L b t g) (normalisedAutomorphismMatrix x L b t m) := by
      have := congrArg (· * normalisedAutomorphismMatrix x L b t g) e1
      simp only [a1, one_smul, mul_assoc, i, mul_one] at this
      exact this
    have := e3.smul_left t
    rwa [normalisedAutomorphismMatrix, smul_smul, mul_inv_cancel₀ H.ne, one_smul] at this
  have a : ∀ M, Commute M (normalisedAutomorphismMatrix x L b t m) := fun M => by
    have : M ∈ Submodule.span ℂ_[p] (automorphismCoordinateMatrix x L b '' E) := sn ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem _ h => obtain ⟨g, hg, rfl⟩ := h; exact c g hg
    | zero => exact Commute.zero_left _
    | add _ _ _ _ a a' => exact a.add_left a'
    | smul _ _ _ a => exact a.smul_left _
  obtain ⟨s, hb⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => a (Matrix.single i j 1)
  exact ⟨hm, s, by rw [← hb, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
variable [IsTopologicalGroup Q]
theorem exists_openNormal_trace_normalisedMatrix_ne_zero [TotallyDisconnectedSpace Q] [Finite I] (r1 : 1 ≤ r) (o : IsOpen (O : Set Q)) : ∃ K : OpenNormalSubgroup Q, ∀ κ : MulAut Q, (∀ u, u⁻¹ * κ⁻¹ u ∈ K) → (normalisedAutomorphismMatrix x L b t κ).trace ≠ 0 := by
  let Φ : (I → Q) → ℂ_[p] := fun v => ∑ j : Fin r, L (fun i => b j (x i * v i)) j
  have c : ∀ j i, ContinuousAt (fun v : I → Q => b j (x i * v i)) 1 := fun j i =>
    ContinuousAt.comp (g := b j) (by simpa using (H.zb _).2.1.continuousAt (o.mem_nhds (H.xo i))) (continuous_const.mul (continuous_apply i)).continuousAt
  have cΦ : ContinuousAt Φ 1 := tendsto_finsetSum _ fun j _ => ((continuous_apply j).comp L.continuous_of_finiteDimensional).continuousAt.comp (continuousAt_pi.2 (c j))
  have n : Φ 1 ≠ 0 := by
    have : ∀ j : Fin r, L (fun i => b j (x i)) j = t := fun j => (congrFun (H.pe j) j).trans (Pi.single_eq_same _ _)
    simp only [Φ, Pi.one_apply, mul_one, this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 r1)) H.ne
  have ev := cΦ.eventually_ne n
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at ev
  obtain ⟨J, -, s, ht, sb⟩ := ev
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_interior (s := ⋂ i, s i)) (mem_interior_iff_mem_nhds.2 (Filter.iInter_mem.2 ht))
  refine ⟨K, fun κ h => ?_⟩
  have m : (fun i => (x i)⁻¹ * κ⁻¹ (x i)) ∈ J.pi s := fun i _ => Set.mem_iInter.1 (interior_subset (hK (h (x i)))) i
  have := sb m
  rw [normalisedAutomorphismMatrix, Matrix.trace_smul]
  simp only [Φ, Set.mem_setOf_eq, mul_inv_cancel_left] at this
  exact mul_ne_zero (inv_ne_zero H.ne) this
omit H [T2Space Q] in
theorem bo_of_vanish_on_openNormalSubgroup {a : Q} (ha : a ∈ O) (n : ζ.1 a - 1 ≠ 0) (K : OpenNormalSubgroup Q) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) (h : ∀ u ∈ K, c u = 0) : CharacterCochainCondition O ζ.1 c := by
  have k : ∀ u ∈ O, ζ.1 u = 1 → c u = 0 := fun u hu e => by
    have : ∀ k : ℕ, c (u ^ k) = k * c u := fun k => by
      induction k with
      | zero => simpa using h 1 K.one_mem
      | succ k ih => rw [pow_succ', (z.2.2.2 _ hu _ (pow_mem hu k)).2, ih, e]; push_cast; ring
    have f := K.toSubgroup.quotient_finite_of_isOpen K.isOpen
    have := (this _).symm.trans (h _ (K.toSubgroup.pow_index_mem u))
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Subgroup.index_ne_zero_of_finite))
  refine ⟨c a / (ζ.1 a - 1), fun u hu => ?_⟩
  obtain ⟨e, f⟩ := cocycle_commutator_eq z ha hu
  rw [k _ (mul_mem (mul_mem (mul_mem ha hu) (inv_mem ha)) (inv_mem hu)) e] at f
  field_simp
  linear_combination -f
end ProPGrothendieck.HyperbolicCurves
