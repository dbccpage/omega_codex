import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ChangeOfRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open CategoryTheory RamanujanBound RamanujanBound.Axes Finset PartialClassEmbedding
open FormsAsCovers.Summit.Robustness.Hodge (homol Idx presents_single flawCostConstant flawCostConstant_def axesCostRecursionConstant axesCostRecursionConstant_mono homol_le reached_le act_act)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔹 : Axes 𝒜 r} {R V : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℝ G] [BigLength R] {ρ : B →+* Module.End R V} {b : ℕ} {N : G → Submodule R V} {η : ℝ≥0}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

omit [Module ℝ G] in
theorem regularityDefect_eq_sum_homology (k : Keeps 𝒜 ρ N) (n : ℕ) :
    koszulIrregularity (ρ.comp 𝔸.toSpace.ring) (N ∘ 𝔸.toSpace.deg) (n + (r + 1)) = ∑ p ∈ range (r + 2), homol 𝔸 k.mod p (n • 𝔸.h + p • 𝔸.h) := by
  obtain ⟨_, h⟩ := presents_single (𝔸 := 𝔸) (M := k.mod) (c := 0) (y := (space r).cen) (N := (k.toSpace 𝔸).mod) (fun _ => .ofEq _ _ (congrArg N (add_zero _))) fun i a v => by
    rw [GrMod.mk'_act (by simpa using (space r).mem i), GrMod.mk'_act (by simpa [add_smul] using 𝔸.mem i)]
    exact Subtype.ext congr(ρ $(𝔸.toSpace.ring_x i) v.1)
  rw [(k.toSpace 𝔸).koszulIrregularity_eq_total, PartialClassEmbedding.total, tsum_eq_sum (s := (range (r + 2)).image fun p : ℕ => (p - (r + 1) : ℤ)) fun j n => ?_, sum_image fun _ _ _ _ _ => by simp_all]
  · exact sum_congr rfl fun p _ => h.kl_eq (by omega) (by module)
  have : IsEmpty (Idx r (j + (r + 1))) := ⟨fun ⟨T, _⟩ => n (mem_image.2 ⟨#T, mem_range_succ_iff.2 (by simpa using T.card_le_univ), by omega⟩)⟩
  exact (h.kl_eq rfl rfl).trans (QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le)

theorem fair_of_coordinate_change {s g} (h : IsNearlyRegularLattice 𝔸 ρ (b + (r + 2) * (r + 5)) N η) (k : Keeps 𝒜 ρ N) (e : 𝔹.h = 𝔸.h) (deg : s ∈ 𝒜 g) (inj : Function.Injective (ρ s))
    (mem : ∀ w ∈ 𝒜 ((r + 1) • 𝔸.h), s * w ∈ Ideal.span (.range 𝔹.x)) (onto : ∀ n ≤ b + (r + 2) * (r + 5), 𝔤 (N (n • 𝔸.h + g)) ((N (n • 𝔸.h)).map (ρ s)) ≤ η) :
    IsNearlyRegularLattice 𝔹 ρ b N (flawCostConstant r (r + 1) * η) := by
  refine ⟨fun n l => e ▸ h.finite (le_add_right l), fun a x y => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n + (r + 1) := ⟨(a - (r + 1)).toNat, by omega⟩
  rw [regularityDefect_eq_sum_homology k, flawCostConstant_def]
  refine (sum_le_card_nsmul _ _ ((r + 2) ^ (r + 1) * (axesCostRecursionConstant r (r + 1) (r + 2) * η) : ℝ≥0∞) fun p m => ?_).trans_eq (by simp [mul_assoc])
  replace m : p + 1 ≤ r + 2 := mem_range.1 m
  have room {i l} (u : i ≤ (p + 1) * (r + 1 + 2)) (v : l ≤ p) : n + i + l + (r + 1) ≤ b + (r + 2) * (r + 5) := by nlinarith
  have slip {i l} (u : i ≤ (p + 1) * (r + 1 + 2)) (v : l ≤ p) : letI a := n • 𝔹.h + i • 𝔸.h + l • 𝔹.h + (r + 1) • 𝔸.h
      𝔤 (k.mod.act a (a + g) s).hom.ker ⊥ ≤ η ∧ 𝔤 ⊤ (k.mod.act a (a + g) s).hom.range ≤ η := by
    rw [e, ← add_smul, ← add_smul, ← add_smul, GrMod.mk'_act (by simpa using deg)]
    refine ⟨((𝔤).eq_zero fun v z => Subtype.ext (inj ((congrArg Subtype.val z).trans (map_zero _).symm))).trans_le zero_le, (onto _ (room u v)).trans' ?_⟩
    rw [← gauge_map (φ := (N _).subtype) (by simp)]
    exact (𝔤).mono (Submodule.map_subtype_le ..) fun _ ⟨v, m, e⟩ => ⟨_, ⟨⟨v, m⟩, rfl⟩, e⟩
  grw [← axesCostRecursionConstant_mono r _ m]
  refine homol_le (𝔸 := 𝔸) (fun i q l u v => ?_) fun i u l v => ?_
  · obtain le | lt := le_or_gt q (r + 1)
    · refine (h.flaw (↑(n + i + l) + (r + 1)) (by omega) (mod_cast room u v)).trans' ?_
      rw [regularityDefect_eq_sum_homology k, e, ← add_smul, ← add_smul]
      exact single_le_sum (f := fun q : ℕ => homol 𝔸 k.mod q ((n + i + l) • 𝔸.h + q • 𝔸.h)) (by simp) (mem_range_succ_iff.2 le)
    have : IsEmpty (Idx r q) := ⟨fun ⟨T, _⟩ => by have := T.card_le_univ; simp at this; omega⟩
    exact (QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le).trans_le zero_le
  refine reached_le _ (fun w m => ⟨_, mem w m, act_act m rfl⟩) (slip u v).1 fun _ => ?_
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < l by omega)
  refine ⟨_, _, ?_, ?_, _, (slip (l := l) u (by omega)).2, fun j v => (act_act (𝔹.mem j) ?_ v).trans ?_⟩
  any_goals module
  rw [← 𝔹.central j s, ← GrMod.act_comp' _ (show 𝔹.x j ∈ 𝒜 (_ - (n • 𝔹.h + i • 𝔸.h + l • 𝔹.h + (r + 1) • 𝔸.h + g)) by convert 𝔹.mem j; module)]; rfl

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
