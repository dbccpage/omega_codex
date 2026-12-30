import Gln.ForMathlib.NumberTheory.SphericalFunctions.Hecke.Defs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ForMathlib.NumberTheory.SphericalFunctions.HeckeAlgebra

open Finset MulAction MonoidAlgebra

noncomputable section

namespace Science.SplitGroups

variable {C : Type*} [Field C] {G : Type*} [Group G] {K J : Subgroup G}

theorem mean_mul_mul {A : Type*} [CommRing A] [Algebra C A] {φ : G → A} {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) (g : G) :
    mean C K φ (k * g * k') = mean C K φ g := by
  simp only [mean, SphericalFunctions.heckeOperator, SphericalFunctions.orbit_mul_mul hk hk']

theorem card_orbit_ne_zero [CharZero C] {y : G ⧸ K} (h : (orbit J y).Finite) : (Nat.card (orbit J y) : C) ≠ 0 :=
  have := h.to_subtype
  have : Nonempty (orbit J y) := ⟨⟨_, mem_orbit_self y⟩⟩
  Nat.cast_ne_zero.2 Nat.card_pos.ne'

end Science.SplitGroups

namespace Science.SphericalFunctions

open SplitGroups (mean mean_mul_mul card_orbit_ne_zero)

variable {G : Type*} [Group G] {H : Subgroup G}

section Field

variable {C A : Type*} [Field C] [CommRing A] [Algebra C A] {φ : G → A}

@[simp] theorem pair_single (y : G ⧸ H) (c : C) : pair C H φ (single y c) = c • φ y.out := by
  simp [pair]

theorem pair_apply (v : MonoidAlgebra C (G ⧸ H)) :
    pair C H φ v = v.coeff.sum fun y c => c • φ y.out := rfl

theorem pair_cosetRep (hφ : ∀ k ∈ H, ∀ g, φ (g * k) = φ g) {b : G} {c : A}
    (hb : ∀ g, φ (b * g) = c * φ g) (v : MonoidAlgebra C (G ⧸ H)) :
    pair C H φ (cosetRep C H b v) = c * pair C H φ v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, mul_add]
  | single y r =>
    have := apply_mul_out_smul hφ 1 b y
    simp only [one_mul] at this
    simp [this, hb]

variable (hfin : ∀ g : G, (orbit H (g : G ⧸ H)).Finite)

theorem coeff_orbitSum (a : G) :
    ⇑(orbitSum C hfin a).coeff = (orbit H (a : G ⧸ H)).indicator 1 := by
  classical
  funext y
  simp [orbitSum, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, Set.indicator_apply]

theorem cosetRep_orbitSum (a : G) {k : G} (hk : k ∈ H) :
    cosetRep C H k (orbitSum C hfin a) = orbitSum C hfin a := by
  simp only [orbitSum, map_sum, Representation.ofMulAction_single]
  refine sum_bij (fun y _ => k • y) (fun y hy => ?_) (fun _ _ _ _ h => MulAction.injective k h)
    (fun y hy => ⟨k⁻¹ • y, ?_, by simp⟩) fun _ _ => rfl
  · exact (hfin a).mem_toFinset.2
      (mem_orbit_of_mem_orbit (⟨k, hk⟩ : H) ((hfin a).mem_toFinset.1 hy))
  · exact (hfin a).mem_toFinset.2
      (mem_orbit_of_mem_orbit (⟨k, hk⟩⁻¹ : H) ((hfin a).mem_toFinset.1 hy))

private theorem pair_cosetRep_orbitSum (hφ : ∀ k ∈ H, ∀ g, φ (g * k) = φ g) (a x : G) :
    pair C H φ (cosetRep C H x (orbitSum C hfin a)) = heckeOperator H a φ x := by
  rw [heckeOperator, finsum_mem_eq_finite_toFinset_sum _ (hfin a)]
  simp only [orbitSum, map_sum, Representation.ofMulAction_single, pair_single, one_smul]
  exact sum_congr rfl fun y _ => by simpa using apply_mul_out_smul hφ 1 x y

theorem pair_orbitSum (a : G) : pair C H φ (orbitSum C hfin a) = heckeOperator H a φ 1 := by
  rw [heckeOperator, finsum_mem_eq_finite_toFinset_sum _ (hfin a)]
  simp [orbitSum]

theorem mem_span_orbitSum {v : MonoidAlgebra C (G ⧸ H)} (hv : ∀ k ∈ H, cosetRep C H k v = v) :
    v ∈ Submodule.span C (Set.range (orbitSum C hfin)) := by
  classical
  induction h : #v.coeff.support using Nat.strong_induction_on generalizing v with
  | _ N ih =>
    rcases v.coeff.support.eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · rw [Finsupp.support_eq_empty, coeff_eq_zero] at h0
      exact h0 ▸ zero_mem _
    have hc : ∀ z ∈ orbit H y, v.coeff z = v.coeff y := by
      rintro _ ⟨k, rfl⟩
      conv_lhs => rw [← hv k k.2]
      exact Finsupp.mapDomain_apply_of_injective (MulAction.injective (k : G)) v.coeff y
    have hsub : (v - v.coeff y • orbitSum C hfin y.out).coeff.support ⊆ v.coeff.support.erase y := by
      intro z hz
      rw [Finsupp.mem_support_iff, coeff_sub, coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        coeff_orbitSum, QuotientGroup.out_eq'] at hz
      by_cases hzy : z ∈ orbit H y
      · simp [hzy, hc z hzy] at hz
      · exact mem_erase.2 ⟨fun h => hzy (h ▸ mem_orbit_self _), by simpa [hzy] using hz⟩
    have := ih _ ((card_le_card hsub).trans_lt (h ▸ card_erase_lt_of_mem hy))
      (fun k hk => by rw [map_sub, map_smul, hv k hk, cosetRep_orbitSum hfin _ hk]) rfl
    rw [← sub_add_cancel v (v.coeff y • orbitSum C hfin y.out)]
    exact add_mem this (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

theorem _root_.Science.SplitGroups.HeckeAlgebra.apply_single (T : SplitGroups.HeckeAlgebra C H) (g : G) :
    T (single (g : G ⧸ H) 1) = cosetRep C H g (T (single ((1 : G) : G ⧸ H) 1)) := by
  rw [← T.isIntertwining]
  simp

theorem _root_.Science.SplitGroups.HeckeAlgebra.ext_one {T T' : SplitGroups.HeckeAlgebra C H}
    (h : T (single ((1 : G) : G ⧸ H) 1) = T' (single ((1 : G) : G ⧸ H) 1)) : T = T' := by
  refine DFunLike.ext _ _ fun v => ?_
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single y r =>
    rw [← mul_one r, ← smul_single', map_smul, map_smul, ← y.out_eq, T.apply_single,
      T'.apply_single, h]

theorem _root_.Science.SplitGroups.HeckeAlgebra.cosetRep_apply_one (T : SplitGroups.HeckeAlgebra C H) {k : G} (hk : k ∈ H) :
    cosetRep C H k (T (single ((1 : G) : G ⧸ H) 1)) = T (single ((1 : G) : G ⧸ H) 1) := by
  rw [← T.apply_single, ← one_mul k, QuotientGroup.mk_mul_of_mem _ hk]

private def HeckeAlgebra.ofInvariant (v : MonoidAlgebra C (G ⧸ H)) (hv : ∀ k ∈ H, cosetRep C H k v = v) :
    SplitGroups.HeckeAlgebra C H where
  toLinearMap := Finsupp.linearCombination C (fun y : G ⧸ H => cosetRep C H y.out v) ∘ₗ
    (coeffLinearEquiv C).toLinearMap
  isIntertwining' g := by
    refine LinearMap.ext fun w => ?_
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single y r =>
      have := apply_mul_out_smul (W := fun g => cosetRep C H g v)
        (fun k hk g => by simp [hv k hk]) 1 g y
      simp only [one_mul] at this
      simp [this]

private theorem HeckeAlgebra.ofInvariant_one (v : MonoidAlgebra C (G ⧸ H))
    (hv : ∀ k ∈ H, cosetRep C H k v = v) :
    HeckeAlgebra.ofInvariant v hv (single ((1 : G) : G ⧸ H) 1) = v := by
  have := apply_out (H := H) (W := fun g => cosetRep C H g v) (fun k hk g => by simp [hv k hk]) 1
  change Finsupp.linearCombination C _ (Finsupp.single _ 1) = _
  simpa using this

theorem _root_.Science.SplitGroups.HeckeAlgebra.exists_apply_one_eq {v : MonoidAlgebra C (G ⧸ H)}
    (hv : ∀ k ∈ H, cosetRep C H k v = v) :
    ∃ T : SplitGroups.HeckeAlgebra C H, T (single ((1 : G) : G ⧸ H) 1) = v :=
  ⟨_, HeckeAlgebra.ofInvariant_one v hv⟩

end Field

variable {A : Type*} [CommRing A] [Algebra ℂ A] {φ : G → A}

variable (hfin : ∀ g : G, (orbit H (g : G ⧸ H)).Finite)

private def doubleCoset (a : G) : SplitGroups.HeckeAlgebra ℂ H :=
  HeckeAlgebra.ofInvariant (orbitSum ℂ hfin a) fun _ => cosetRep_orbitSum hfin a

private theorem doubleCoset_one (a : G) :
    doubleCoset hfin a (single ((1 : G) : G ⧸ H) 1) = orbitSum ℂ hfin a :=
  HeckeAlgebra.ofInvariant_one _ _

private theorem pair_doubleCoset (hφ : ∀ k ∈ H, ∀ g, φ (g * k) = φ g) (a x : G) :
    pair ℂ H φ (doubleCoset hfin a (single (x : G ⧸ H) 1)) = heckeOperator H a φ x := by
  rw [SplitGroups.HeckeAlgebra.apply_single, doubleCoset_one, pair_cosetRep_orbitSum hfin hφ]

include hfin

private theorem sum_orbit {ω : G ⧸ H → A} (hω : ∀ k ∈ H, ∀ y, ω (k • y) = ω y) (g : G) :
    ∑ y ∈ (hfin g).toFinset, ω y = (Nat.card (orbit H (g : G ⧸ H)) : ℂ) • ω g := by
  rw [sum_congr rfl (g := fun _ => ω g), sum_const, Nat.cast_smul_eq_nsmul, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (hfin g)]
  intro y hy
  obtain ⟨k, rfl⟩ := (hfin g).mem_toFinset.1 hy
  exact hω k k.2 (g : G ⧸ H)

theorem heckeOperator_mean (hφ : ∀ k ∈ H, ∀ g, φ (g * k) = φ g) {a : G} {e : A}
    (he : ∀ x, heckeOperator H a φ x = e * φ x) (x : G) :
    heckeOperator H a (mean ℂ H φ) x = e * mean ℂ H φ x := by
  have hr : ∀ k ∈ H, ∀ g, mean ℂ H φ (g * k) = mean ℂ H φ g := fun k hk g => by
    simpa using mean_mul_mul (C := ℂ) (φ := φ) H.one_mem hk g
  have hl : ∀ k ∈ H, ∀ v, pair ℂ H (mean ℂ H φ) (cosetRep ℂ H k v) = pair ℂ H (mean ℂ H φ) v :=
    fun k hk v => by
      simpa using pair_cosetRep hr (c := 1)
        (fun g => by simpa using mean_mul_mul (C := ℂ) (φ := φ) hk H.one_mem g) v
  have h1 : ∀ v ∈ Submodule.span ℂ (Set.range (orbitSum ℂ hfin)),
      pair ℂ H (mean ℂ H φ) v = pair ℂ H φ v := fun v hv => by
    refine LinearMap.eqOn_span' ?_ hv
    rintro _ ⟨g, rfl⟩
    rw [pair_orbitSum hfin (φ := φ), orbitSum, map_sum,
      sum_orbit hfin (fun k hk y => by simpa using hl k hk (single y 1)), pair_single, one_smul,
      apply_out hr, mean, smul_inv_smul₀ (card_orbit_ne_zero (hfin g))]
  have h2 := h1 _ (mem_span_orbitSum hfin (v := doubleCoset hfin a (orbitSum ℂ hfin x))
    fun k hk => by rw [← (doubleCoset hfin a).isIntertwining, cosetRep_orbitSum hfin _ hk])
  have h3 (y : G ⧸ H) : pair ℂ H φ (doubleCoset hfin a (single y 1)) = e * pair ℂ H φ (single y 1) := by
    rw [← y.out_eq, pair_doubleCoset hfin hφ, he, pair_single, one_smul, apply_out hφ]
  conv_rhs at h2 => rw [orbitSum, map_sum, map_sum, sum_congr rfl fun y _ => h3 y, ← mul_sum,
    ← map_sum, ← orbitSum, pair_orbitSum]
  rw [orbitSum, map_sum, map_sum, sum_orbit hfin (fun k hk y => by
    rw [← hl k hk (doubleCoset hfin a (single y 1)), ← (doubleCoset hfin a).isIntertwining]
    simp), pair_doubleCoset hfin hr] at h2
  rw [mean, mul_smul_comm, ← h2, inv_smul_smul₀ (card_orbit_ne_zero (hfin x))]

end Science.SphericalFunctions
