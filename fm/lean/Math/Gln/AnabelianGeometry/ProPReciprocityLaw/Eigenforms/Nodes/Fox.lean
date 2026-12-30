import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Iwasawa
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Module Density Matrix

theorem nodes_lemma1 {k G : Type} [Field k] {r : ℕ} (M : G → Matrix (Fin r) (Fin r) k) (S : Set G) :
    Submodule.span k (M '' S) = ⊤ ↔ ∃ n : Fin r × Fin r → G, (∀ a, n a ∈ S) ∧
      (Matrix.of fun a b : Fin r × Fin r => M (n b) a.1 a.2).det ≠ 0 := by
  let e := Matrix.stdBasis k (Fin r) (Fin r)
  have det (v : Fin r × Fin r → Matrix (Fin r) (Fin r) k) :
      (Matrix.of fun a b : Fin r × Fin r => v b a.1 a.2).det = e.det v := by
    rw [Basis.det_apply]
    congr 1
  constructor
  · intro h
    let b := Basis.ofSpan h.ge
    choose n hn eq using fun a => Basis.ofSpan_subset h.ge ⟨e.indexEquiv b a, rfl⟩
    refine ⟨n, hn, ?_⟩
    rw [det fun a => M (n a)]
    convert (e.isUnit_det (b.reindex (e.indexEquiv b).symm)).ne_zero using 2
    exact funext fun a => by rw [eq, Basis.reindex_apply]; rfl
  · rintro ⟨n, hn, h⟩
    rw [det fun a => M (n a)] at h
    exact top_unique ((e.is_basis_iff_det.2 h.isUnit).2.ge.trans
      (Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨_, hn a, rfl⟩)))

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {t : Character p P} {r : ℕ}
  {x : Fin (r + 1) → P} {T : Subgroup (MulAut P)} {c c' : P → ℂ_[p]}

def IsIrreducible (t : Character p P) (S : Set (MulAut P)) : Prop :=
  ∀ W : Submodule (PadicAlgCl p) (cohomology t), (∀ κ ∈ S, ∀ f ∈ W, pullback t t κ f ∈ W) → W = ⊥ ∨ W = ⊤

theorem isCocycle_iff {d : P → PadicAlgCl p} :
    IsCocycle t (fun y => algebraMap (PadicAlgCl p) ℂ_[p] (d y)) ↔ d ∈ crossedHoms t :=
  and_congr (algebraMap_isometry (PadicAlgCl p) ℂ_[p]).comp_continuous_iff
    (forall₂_congr fun _ _ => by rw [← map_mul, ← map_add, (algebraMap (PadicAlgCl p) ℂ_[p]).injective.eq_iff])

theorem IsCocycle.apply_one (hc : IsCocycle t c) : c 1 = 0 := by
  have := hc.2 1 1
  rwa [mul_one, map_one, Units.val_one, map_one, one_mul, left_eq_add] at this

theorem IsCocycle.apply_inv (hc : IsCocycle t c) (y : P) :
    c y⁻¹ = -(algebraMap (PadicAlgCl p) ℂ_[p] (t y⁻¹) * c y) := by
  rw [eq_neg_iff_add_eq_zero, ← hc.2, inv_mul_cancel, hc.apply_one]

theorem IsCocycle.ext (hc : IsCocycle t c) (hc' : IsCocycle t c')
    (dense : Dense (Subgroup.closure (Set.range x) : Set P)) (h : ∀ k, c (x k) = c' (x k)) : c = c' := by
  refine hc.1.ext_on dense hc'.1 fun y hy => ?_
  induction hy using Subgroup.closure_induction with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact h k
  | one => rw [hc.apply_one, hc'.apply_one]
  | mul y z _ _ hy hz => rw [hc.2, hc'.2, hy, hz]
  | inv y _ hy => rw [hc.apply_inv, hc'.apply_inv, hy]

theorem IsCocycle.eq_sum (hc : IsCocycle t c) (dense : Dense (Subgroup.closure (Set.range x) : Set P))
    {d : Fin (r + 1) → P → ℂ_[p]} (hd : AreFoxDerivatives x t d) (y : P) : c y = ∑ k, c (x k) * d k y := by
  refine congrFun (hc.ext (c' := fun y => ∑ k, c (x k) * d k y)
    ⟨continuous_finsetSum _ fun k _ => continuous_const.mul (hd k).1.1, fun y z => ?_⟩ dense fun j => ?_) y
  · simp only [(hd _).1.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  · have value (k) : d k (x j) = _ := congrFun (hd k).2 j
    simp [value, Pi.single_apply]

variable [IsTopologicalGroup P]

theorem isIrreducible_of_span (ht : IsOpen (t.ker : Set P)) (ne : (t (x 0)).val - 1 ≠ 0)
    (dense : Dense (Subgroup.closure (Set.range x) : Set P)) {d : Fin (r + 1) → P → PadicAlgCl p}
    (hd : AreFoxDerivatives x t fun k y => algebraMap (PadicAlgCl p) ℂ_[p] (d k y)) {S : Set (MulAut P)}
    (hS : ∀ κ ∈ S, FixesCharacter t κ) (span : Submodule.span (PadicAlgCl p) (magnusMatrix x d '' S) = ⊤) :
    finrank (PadicAlgCl p) (cohomology t) = r ∧ IsIrreducible t S := by
  have inj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  let z (i : Fin r) := x 0 * x i.succ * (x 0)⁻¹ * (x i.succ)⁻¹
  have hz (i) : t (z i) = 1 := by simp [z]
  let e : cohomology t →ₗ[PadicAlgCl p] Fin r → PadicAlgCl p := LinearMap.pi fun i => memberClass t (z i)
  have he (c : crossedHoms t) (i) : e (cohomologyClass ht c) i =
      (1 - (t (x i.succ)).val) * c.1 (x 0) + ((t (x 0)).val - 1) * c.1 (x i.succ) :=
    (cohomologyClass_apply ht c (hz i)).trans (c.2.2.apply_commutator _ _)
  have injective : Function.Injective e := (injective_iff_map_eq_zero e).2 fun f hf => by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective ht (by rintro rfl; simp at ne) f
    have := (isCocycle_iff.2 c.2).ext (isCocycle_iff.2 ((c.1 (x 0) / ((t (x 0)).val - 1)) • coboundary ht).2) dense
      fun k => congrArg _ <| show _ = _ / _ * ((t (x k)).val - 1) by
        rw [div_mul_eq_mul_div, eq_div_iff ne]
        induction k using Fin.cases with
        | zero => rfl
        | succ i => linear_combination (he c i).symm.trans (show _ = (0 : PadicAlgCl p) from congrFun hf i)
    exact (cohomologyClass_eq_iff ht).2 fun y hy => (inj (congrFun this y)).trans (by simp [hy])
  let h (j : Fin r) := cohomologyClass ht ⟨d j.succ, isCocycle_iff.1 (hd _).1⟩
  have value (k j) : d k (x j) = if j = k then 1 else 0 :=
    inj ((congrFun (hd k).2 j).trans (by rw [Pi.single_apply, apply_ite (algebraMap _ _), map_one, map_zero]))
  have solve (v : Fin r → PadicAlgCl p) : e (∑ j, (v j / ((t (x 0)).val - 1)) • h j) = v := funext fun i => by
    simp [h, he, value, (Fin.succ_ne_zero _).symm, ne]
  refine ⟨(LinearEquiv.ofBijective e ⟨injective, fun v => ⟨_, solve v⟩⟩).finrank_eq.trans (by simp),
    fun W hW => or_iff_not_imp_left.2 fun bot => eq_top_iff.2 fun f' _ => ?_⟩
  obtain ⟨f, hf, f0⟩ := W.ne_bot_iff.1 bot
  obtain ⟨a, rfl⟩ : ∃ a : Fin r → PadicAlgCl p, ∑ j, a j • h j = f := ⟨_, injective (solve (e f))⟩
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := not_forall.1 fun zero => f0 (by simp [zero])
  have all (M : Matrix (Fin r) (Fin r) (PadicAlgCl p)) : M *ᵥ a ∈ W.map e := by
    have hM := span.ge (Submodule.mem_top (x := M))
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨κ, hκ, rfl⟩ := hM
      refine ⟨_, hW κ hκ _ hf, funext fun i => ?_⟩
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans (congrArg (· * a j)
        ((congrFun ((hS κ hκ).coe_pullback (h j)) (z i)).trans
          (cohomologyClass_apply ht _ (((hS κ hκ).apply_eq _).trans (hz i)))))
    | zero => rw [zero_mulVec]; exact zero_mem _
    | add M N _ _ hM hN => rw [add_mulVec]; exact add_mem hM hN
    | smul b M _ hM => rw [smul_mulVec]; exact Submodule.smul_mem _ b hM
  obtain ⟨w, hw, eq⟩ := all (.of fun i => Pi.single j (e f' i / a j))
  exact injective (a₂ := f') (eq.trans (funext fun i => (single_dotProduct _ _ _).trans (div_mul_cancel₀ _ hj))) ▸ hw

variable [CompactSpace P]

theorem exists_groupRing (dense : Dense (Subgroup.closure (Set.range x) : Set P)) (U : OpenNormalSubgroup P)
    {I : Type} {t : I → Character p P} (ht : ∀ i, U.toSubgroup ≤ (t i).ker) {c : I → Fin (r + 1) → P → ℂ_[p]}
    (hc : ∀ i, AreFoxDerivatives x (t i) (c i)) (k : Fin (r + 1)) (y : P) : ∃ μ : P →₀ ℤ_[p], ∀ i,
      algebraMap (PadicAlgCl p) ℂ_[p] (Finsupp.linearCombination ℤ_[p] (fun z => (t i z).val) μ) = c i k y := by
  let χ (z : P) (i : I) := (t i z).val
  let M := Submodule.span ℤ_[p] (Set.range χ)
  have : ContinuousSMul ℤ_[p] (PadicAlgCl p) := continuousSMul_of_algebraMap _ _
    ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val)
  have compact : IsCompact (M : Set (I → PadicAlgCl p)) := Submodule.isCompact_of_fg <| Submodule.fg_span <|
    (Set.finite_range fun (z : P ⧸ U.toSubgroup) i => (QuotientGroup.lift _ (t i) (ht i) z).val).subset
      (Set.range_subset_iff.2 fun z => ⟨z, rfl⟩)
  have mul (z : P) : M ≤ M.comap (LinearMap.mulLeft ℤ_[p] (χ z)) := Submodule.span_le.2 <|
    Set.range_subset_iff.2 fun w => Submodule.subset_span ⟨z * w, funext fun i => by simp [χ]⟩
  have closed : IsClosed {y | ∃ f ∈ M, ∀ i, algebraMap (PadicAlgCl p) ℂ_[p] (f i) = c i k y} := by
    convert (compact.image (continuous_pi fun i => (continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp
      (continuous_apply i))).isClosed.preimage (continuous_pi fun i => (hc i k).1.1) using 1
    exact Set.ext fun y => exists_congr fun f => and_congr_right' funext_iff.symm
  obtain ⟨f, hf, eq⟩ := closure_minimal (fun y hy => by
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have value (i) : c i k (x j) = _ := congrFun (hc i k).2 j
      by_cases h : j = k
      · exact ⟨χ 1, Submodule.subset_span ⟨1, rfl⟩, fun i => by rw [value]; simp [h, χ]⟩
      · exact ⟨0, zero_mem _, fun i => by simp [value, h]⟩
    | one => exact ⟨0, zero_mem _, fun i => by simp [(hc i k).1.apply_one]⟩
    | mul y z _ _ hy hz =>
      obtain ⟨f, hf, eq⟩ := hy
      obtain ⟨f', hf', eq'⟩ := hz
      exact ⟨f + χ y * f', add_mem hf (mul y hf'), fun i => by
        rw [(hc i k).1.2, ← eq, ← eq', ← map_mul, ← map_add]; rfl⟩
    | inv y _ hy =>
      obtain ⟨f, hf, eq⟩ := hy
      exact ⟨-(χ y⁻¹ * f), neg_mem (mul y⁻¹ hf), fun i => by
        rw [(hc i k).1.apply_inv, ← eq, ← map_mul, ← map_neg]; rfl⟩) closed (dense y)
  obtain ⟨μ, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  exact ⟨μ, fun i => Eq.trans (congrArg _ (by simp [Finsupp.linearCombination_apply, Finsupp.sum, χ])) (eq i)⟩

namespace CommutatorsSpan
variable (H : CommutatorsSpan p x T)
include H

theorem exists_derivatives : ∃ d : Character p P → Fin (r + 1) → P → PadicAlgCl p,
    (∀ k y, IsIwasawa fun t => d t k y) ∧ ∀ t : Character p P, IsOpen (t.ker : Set P) →
      AreFoxDerivatives x t fun k y => algebraMap (PadicAlgCl p) ℂ_[p] (d t k y) := by
  choose! c hc using H.derivatives
  obtain ⟨s, hs⟩ := (algebraMap (PadicAlgCl p) ℂ_[p]).injective.hasLeftInverse
  choose μ hμ using fun U : OpenNormalSubgroup P =>
    exists_groupRing H.dense U (I := {t : Character p P // U.toSubgroup ≤ t.ker}) (t := (·.1)) (·.2)
      fun t => hc t.1 (Subgroup.isOpen_mono t.2 U.isOpen)
  refine ⟨fun t k y => s (c t k y), fun k y => isIwasawa_iff.2 fun U => ⟨μ U k y, fun t ht => ?_⟩, fun t ht => ?_⟩
  · exact (congrArg s (hμ U k y ⟨t, ht⟩).symm).trans (hs _)
  · convert hc t ht with k y
    have := hμ ⟨⟨t.ker, ht⟩, t.normal_ker⟩ k y ⟨t, le_rfl⟩
    exact (congrArg _ ((congrArg s this.symm).trans (hs _))).trans this

theorem exists_isIwasawa (continuous : ∀ κ ∈ T, Continuous κ) : ∃ δ : Character p P → PadicAlgCl p, IsIwasawa δ ∧
    (∃ t : Character p P, IsOpen (t.ker : Set P) ∧ δ t ≠ 0) ∧ ∀ t : Character p P, IsOpen (t.ker : Set P) → δ t ≠ 0 →
      t ≠ 1 ∧ finrank (PadicAlgCl p) (cohomology t) = r ∧ IsIrreducible t (⁅T, T⁆ : Subgroup (MulAut P)) := by
  obtain ⟨d, iwasawa, hd⟩ := H.exists_derivatives
  obtain ⟨t₀, c, h₀, ne, hc, span⟩ := H.span
  obtain ⟨n, hn, det⟩ := (nodes_lemma1 _ _).1 span
  obtain rfl : c = fun k y => algebraMap (PadicAlgCl p) ℂ_[p] (d t₀ k y) := funext fun k =>
    (hc k).1.ext (hd t₀ h₀ k).1 H.dense (congrFun ((hc k).2.trans (hd t₀ h₀ k).2.symm))
  refine ⟨fun t => ((t (x 0)).val - 1) *
      (Matrix.of fun a b : Fin r × Fin r => magnusMatrix x (d t) (n b) a.1 a.2).det,
    ((isIwasawa_apply _).sub isIwasawa_one).mul (.det fun a b => iwasawa _ _),
    ⟨t₀, h₀, mul_ne_zero (by simpa [sub_eq_zero] using ne) ?_⟩, fun t ht h => ⟨by rintro rfl; simp at h, ?_⟩⟩
  · rw [← map_ne_zero (algebraMap (PadicAlgCl p) ℂ_[p]), RingHom.map_det]
    exact det
  · have le : ⁅T, T⁆ ≤ T := Subgroup.commutator_le_self T
    exact isIrreducible_of_span ht (left_ne_zero_of_mul h) H.dense (hd t ht)
      (fun κ hκ => ⟨continuous κ (le hκ), H.torelli κ (le hκ) t ht⟩)
      ((nodes_lemma1 _ _).2 ⟨n, hn, right_ne_zero_of_mul h⟩)

theorem exists_crossedHom (ht : IsOpen (t.ker : Set P)) (hc : IsCocycle t c) {n : ℕ} {a : Fin n → ℂ_[p]}
    {y : Fin n → P} (ne : ∑ i, a i * c (y i) ≠ 0) :
    ∃ d ∈ crossedHoms t, ∑ i, a i * algebraMap (PadicAlgCl p) ℂ_[p] (d (y i)) ≠ 0 := by
  obtain ⟨d, -, hd⟩ := H.exists_derivatives
  contrapose! ne
  simp only [fun i => hc.eq_sum H.dense (hd t ht) (y i), Finset.mul_sum, mul_left_comm (a _)]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, ne _ (isCocycle_iff.1 (hd t ht k).1), mul_zero]

end CommutatorsSpan
end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
