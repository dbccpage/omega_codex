import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {r : ℕ} (x : Fin (r + 1) → Q) (ζ : CharacterSpace₂ p O)
theorem zc_comp_mulAut_of_mapsTo {O' : Subgroup Q} {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O' ψ c) {κ : MulAut Q} (k : Continuous κ) (h : ∀ u ∈ O, κ u ∈ O') : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ∘ κ) (c ∘ κ) :=
  ⟨z.1.comp k.continuousOn h, z.2.1.comp k.continuousOn h, by simpa using z.2.2.1, fun a ha b hb => by
    simpa only [Function.comp, map_mul] using z.2.2.2 _ (h a ha) _ (h b hb)⟩
theorem continuous_mulAut_inv₃ [CompactSpace Q] [T2Space Q] {κ : MulAut Q} (k : Continuous κ) : Continuous (κ⁻¹ : MulAut Q) :=
  Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) k
theorem continuous_mulAut_conj [IsTopologicalGroup Q] (q : Q) : Continuous (MulAut.conj q) := by
  change Continuous fun u => q * u * q⁻¹
  fun_prop
def cocycleSubmodule : Submodule ℂ_[p] (Q → ℂ_[p]) := Submodule.ofLinearComb {c | NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c} ⟨0, ζ.2.1⟩ fun _ h _ h' a a' => by
  simpa using d1_lin a h (d1_lin a' h' ζ.2.1)
theorem character_sub_one_isCocycle : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (ζ.1 - 1) := ⟨ζ.2.1.1, ζ.2.1.1.sub continuousOn_const, ζ.2.1.2.2.1, fun a ha b hb => by
  simp only [Pi.sub_apply, Pi.one_apply, (ζ.2.1.2.2.2 a ha b hb).1, true_and]; ring⟩
def cocycleCoordinateMap : (Q → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p] where
  toFun c j := (ζ.1 (x 0) - 1) * c (x j.succ) - (ζ.1 (x j.succ) - 1) * c (x 0)
  map_add' a b := by funext j; simp only [Pi.add_apply]; ring
  map_smul' a b := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
structure scalarCommutatorHypotheses : Prop where
  ch : SubgroupLayerCondition O
  xo : ∀ i, x i ∈ O
  ne : ζ.1 (x 0) - 1 ≠ 0
  ec : ∀ w, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (ec O x ζ.1 w) ∧ ec O x ζ.1 w ∘ x = w ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → c ∘ x = w → Set.EqOn c (ec O x ζ.1 w) O
def normalizedActionMatrix (κ : MulAut Q) : Matrix (Fin r) (Fin r) ℂ_[p] := (ζ.1 (x 0) - 1)⁻¹ • mx O x κ ζ.1
def characterStabilizer₇ [CompactSpace Q] [T2Space Q] : Subgroup (MulAut Q) where
  carrier := {κ | Continuous κ ∧ ζ.1 ∘ κ = ζ.1}
  mul_mem' := fun {a b} h h' => ⟨h.1.comp h'.1, by rw [MulAut.coe_mul, ← Function.comp_assoc, h.2, h'.2]⟩
  one_mem' := ⟨continuous_id, rfl⟩
  inv_mem' := fun {a} h => ⟨continuous_mulAut_inv₃ h.1, funext fun u => by simpa using (congrFun h.2 (a⁻¹ u)).symm⟩
variable {x ζ} (H : scalarCommutatorHypotheses x ζ)
include H
theorem cocycleCoords_eq_zero_iff_bo {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) : cocycleCoordinateMap x ζ c = 0 ↔ CharacterCochainCondition O ζ.1 c := by
  refine ⟨fun h => ⟨c (x 0) / (ζ.1 (x 0) - 1), fun u hu => ?_⟩, fun ⟨b, h⟩ => funext fun j => ?_⟩
  · have e := (H.ec (c ∘ x)).2.2
    have z' : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 ((c (x 0) / (ζ.1 (x 0) - 1)) • (ζ.1 - 1)) := (cocycleSubmodule ζ).smul_mem _ (character_sub_one_isCocycle ζ)
    refine (e c z rfl hu).trans (e _ z' (funext fun i => ?_) hu).symm
    have n := H.ne
    refine i.cases ?_ fun j => ?_
    · simp only [Function.comp, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; field_simp
    · have : (ζ.1 (x 0) - 1) * c (x j.succ) - (ζ.1 (x j.succ) - 1) * c (x 0) = 0 := congrFun h j
      simp only [Function.comp, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; field_simp; linear_combination -this
  · change (ζ.1 (x 0) - 1) * c (x j.succ) - (ζ.1 (x j.succ) - 1) * c (x 0) = 0
    rw [h _ (H.xo _), h _ (H.xo _)]; ring
theorem cocycleCoords_ec_single (k : Fin r) : cocycleCoordinateMap x ζ (ec O x ζ.1 (Pi.single k.succ 1)) = Pi.single k (ζ.1 (x 0) - 1) := by
  funext j
  have e := congrFun (H.ec (Pi.single k.succ 1)).2.1
  simp only [Function.comp] at e
  simp only [cocycleCoordinateMap, LinearMap.coe_mk, AddHom.coe_mk, e]
  by_cases c : j = k <;> simp [c, Pi.single_apply]
theorem matrix_eq_of_mulVec_cocycleCoords_eq {M M' : Matrix (Fin r) (Fin r) ℂ_[p]} (h : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → M *ᵥ cocycleCoordinateMap x ζ c = M' *ᵥ cocycleCoordinateMap x ζ c) : M = M' := by
  ext j k
  have := congrFun (h _ (H.ec (Pi.single k.succ 1)).1) j
  rw [cocycleCoords_ec_single H] at this
  simpa [H.ne] using this
variable [CompactSpace Q] [T2Space Q]
theorem mem_characterStabilizer₂ {κ : MulAut Q} (k : Continuous κ) (h : ∀ u ∈ O, ζ.1 (κ u) = ζ.1 u) : κ ∈ characterStabilizer₇ ζ := ⟨k, funext fun u => by
  by_cases c : u ∈ O
  · exact h u c
  · exact (ζ.2.2 _ fun a => c ((H.ch κ k u).1 a)).trans (ζ.2.2 u c).symm⟩
theorem zc_comp_of_mem {κ : MulAut Q} (k : κ ∈ characterStabilizer₇ ζ) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (c ∘ κ) := by
  have := zc_comp_mulAut_of_mapsTo z k.1 fun u => (H.ch κ k.1 u).2
  rwa [k.2] at this
theorem cocycleCoords_comp_inv_eq_mulVec {κ : MulAut Q} (k : κ ∈ characterStabilizer₇ ζ) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) : cocycleCoordinateMap x ζ (c ∘ (κ⁻¹ : MulAut Q)) = normalizedActionMatrix x ζ κ *ᵥ cocycleCoordinateMap x ζ c := by
  have k' := inv_mem k
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (c - ∑ j, ((ζ.1 (x 0) - 1)⁻¹ * cocycleCoordinateMap x ζ c j) • ec O x ζ.1 (Pi.single j.succ 1)) :=
    (cocycleSubmodule ζ).sub_mem z (Submodule.sum_mem _ fun j _ => (cocycleSubmodule ζ).smul_mem _ (H.ec _).1)
  obtain ⟨b, hb⟩ := (cocycleCoords_eq_zero_iff_bo H z').1 (by
    funext j
    simp [cocycleCoords_ec_single H, Finset.sum_apply, Pi.single_apply, mul_comm, H.ne])
  have := (cocycleCoords_eq_zero_iff_bo H (zc_comp_of_mem H k' z')).2 ⟨b, fun u hu => (hb _ ((H.ch _ k'.1 u).2 hu)).trans (by rw [show ζ.1 (κ⁻¹ u) = ζ.1 u from congrFun k'.2 u])⟩
  change cocycleCoordinateMap x ζ (LinearMap.funLeft ℂ_[p] ℂ_[p] (κ⁻¹ : MulAut Q) (c - _)) = 0 at this
  rw [map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at this
  refine this.trans (funext fun j => ?_)
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, normalizedActionMatrix, mx, k.2]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.of_apply]
  rw [mul_right_comm]; rfl
theorem normalizedActionMatrix_mul {κ κ' : MulAut Q} (k : κ ∈ characterStabilizer₇ ζ) (k' : κ' ∈ characterStabilizer₇ ζ) : normalizedActionMatrix x ζ (κ * κ') = normalizedActionMatrix x ζ κ * normalizedActionMatrix x ζ κ' := matrix_eq_of_mulVec_cocycleCoords_eq H fun c z => by
  rw [← cocycleCoords_comp_inv_eq_mulVec H (mul_mem k k') z, ← Matrix.mulVec_mulVec, ← cocycleCoords_comp_inv_eq_mulVec H k' z, ← cocycleCoords_comp_inv_eq_mulVec H k (zc_comp_of_mem H (inv_mem k') z), mul_inv_rev]; rfl
theorem normalizedActionMatrix_one : normalizedActionMatrix x ζ 1 = 1 := matrix_eq_of_mulVec_cocycleCoords_eq H fun c z => by rw [← cocycleCoords_comp_inv_eq_mulVec H (one_mem _) z, Matrix.one_mulVec]; rfl
def scalarActionSubgroup₂ : Subgroup (MulAut Q) where
  carrier := {κ | κ ∈ characterStabilizer₇ ζ ∧ ∃ a : ℂ_[p], normalizedActionMatrix x ζ κ = a • 1}
  mul_mem' := fun ⟨h, a, e⟩ ⟨h', a', e'⟩ => ⟨mul_mem h h', a * a', by rw [normalizedActionMatrix_mul H h h', e, e', smul_mul_smul_comm, mul_one]⟩
  one_mem' := ⟨one_mem _, 1, by rw [normalizedActionMatrix_one H, one_smul]⟩
  inv_mem' := fun {κ} ⟨h, a, e⟩ => ⟨inv_mem h, a⁻¹, by
    have := normalizedActionMatrix_mul H h (inv_mem h)
    rw [mul_inv_cancel, normalizedActionMatrix_one H, e, smul_mul_assoc, one_mul] at this
    by_cases c : a = 0
    · rw [c, zero_smul] at this
      rw [← mul_one (normalizedActionMatrix x ζ κ⁻¹), this]; simp
    · rw [this, smul_smul, inv_mul_cancel₀ c, one_smul]⟩
theorem mem_scalarActionSubgroup_iff {κ : MulAut Q} (k : κ ∈ characterStabilizer₇ ζ) : κ ∈ scalarActionSubgroup₂ H ↔ ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → CharacterCochainCondition O ζ.1 (c ∘ κ - a • c) := by
  have e : ∀ (a : ℂ_[p]) c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → (CharacterCochainCondition O ζ.1 (c ∘ κ - a • c) ↔ normalizedActionMatrix x ζ κ⁻¹ *ᵥ cocycleCoordinateMap x ζ c = (a • 1 : Matrix _ _ ℂ_[p]) *ᵥ cocycleCoordinateMap x ζ c) := fun a c z => by
    rw [← cocycleCoords_eq_zero_iff_bo H ((cocycleSubmodule ζ).sub_mem (zc_comp_of_mem H k z) ((cocycleSubmodule ζ).smul_mem a z)), map_sub, map_smul, sub_eq_zero, ← cocycleCoords_comp_inv_eq_mulVec H (inv_mem k) z, inv_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← inv_mem_iff]
  exact ⟨fun ⟨_, a, h⟩ => ⟨a, fun c z => (e a c z).2 (by rw [h])⟩, fun ⟨a, h⟩ => ⟨inv_mem k, a, matrix_eq_of_mulVec_cocycleCoords_eq H fun c z => (e a c z).1 (h c z)⟩⟩
theorem conj_mem_scalarActionSubgroup [IsTopologicalGroup Q] {q : Q} (hq : q ∈ O) : MulAut.conj q ∈ scalarActionSubgroup₂ H := by
  have m := fun a ha b hb => (ζ.2.1.2.2.2 a ha b hb).1
  have i : ζ.1 q * ζ.1 q⁻¹ = 1 := by rw [← m _ hq _ (inv_mem hq), mul_inv_cancel, ζ.2.1.2.2.1]
  refine (mem_scalarActionSubgroup_iff H (mem_characterStabilizer₂ H (continuous_mulAut_conj q) fun u hu => ?_)).2 ⟨ζ.1 q, fun c z => ⟨-c q, fun u hu => ?_⟩⟩
  · rw [MulAut.conj_apply, m _ (mul_mem hq hu) _ (inv_mem hq), m _ hq _ hu]; linear_combination ζ.1 u * i
  · have o : c 1 = 0 := by simpa [z.2.2.1] using (z.2.2.2 1 O.one_mem 1 O.one_mem).2
    have j := (z.2.2.2 _ hq _ (inv_mem hq)).2
    rw [mul_inv_cancel, o] at j
    simp only [Pi.sub_apply, Function.comp, MulAut.conj_apply, Pi.smul_apply, smul_eq_mul]
    rw [(z.2.2.2 _ (mul_mem hq hu) _ (inv_mem hq)).2, (z.2.2.2 _ hq _ hu).2, m _ hq _ hu]
    linear_combination -ζ.1 u * j
theorem scalarCommutator_key {E : Set (MulAut Q)} (sn : AutomorphismSetConditionAt O x E ζ) {m : MulAut Q} (hm : m ∈ characterStabilizer₇ ζ) (tr : (normalizedActionMatrix x ζ m).trace ≠ 0) (h : ∀ g ∈ E, g ∈ characterStabilizer₇ ζ ∧ g * m * g⁻¹ * m⁻¹ ∈ scalarActionSubgroup₂ H) : m ∈ scalarActionSubgroup₂ H := by
  have c : ∀ g ∈ E, Commute (mx O x g ζ.1) (normalizedActionMatrix x ζ m) := fun g hg => by
    obtain ⟨k, k', a, e⟩ := h g hg
    have i : normalizedActionMatrix x ζ g⁻¹ * normalizedActionMatrix x ζ g = 1 := by rw [← normalizedActionMatrix_mul H (inv_mem k) k, inv_mul_cancel, normalizedActionMatrix_one H]
    have e1 := normalizedActionMatrix_mul H k' hm
    rw [inv_mul_cancel_right, e, smul_mul_assoc, one_mul, normalizedActionMatrix_mul H (mul_mem k hm) (inv_mem k), normalizedActionMatrix_mul H k hm] at e1
    have e2 := congrArg Matrix.trace e1
    rw [Matrix.trace_mul_cycle, i, one_mul, Matrix.trace_smul, smul_eq_mul] at e2
    have a1 : a = 1 := mul_right_cancel₀ tr (by rw [← e2, one_mul])
    have e3 : Commute (normalizedActionMatrix x ζ g) (normalizedActionMatrix x ζ m) := by
      have := congrArg (· * normalizedActionMatrix x ζ g) e1
      simp only [a1, one_smul, mul_assoc, i, mul_one] at this
      exact this
    have := e3.smul_left (ζ.1 (x 0) - 1)
    rwa [normalizedActionMatrix, smul_smul, mul_inv_cancel₀ H.ne, one_smul] at this
  have a : ∀ M, Commute M (normalizedActionMatrix x ζ m) := fun M => by
    have : M ∈ Submodule.span ℂ_[p] ((mx O x · ζ.1) '' E) := sn.2 ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem _ h => obtain ⟨g, hg, rfl⟩ := h; exact c g hg
    | zero => exact Commute.zero_left _
    | add _ _ _ _ a b => exact a.add_left b
    | smul _ _ _ a => exact a.smul_left _
  obtain ⟨b, hb⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => a (Matrix.single i j 1)
  exact ⟨hm, b, by rw [← hb, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
end ProPGrothendieck.HyperbolicCurves
