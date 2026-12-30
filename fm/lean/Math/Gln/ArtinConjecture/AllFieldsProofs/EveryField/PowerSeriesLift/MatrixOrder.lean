import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TruncatedPointLifting
open ArtinSoluble PowerSeries ArtinAllFields.Gal

variable {k : Type} [Field k] {N n : ℕ}

theorem isCNL_powerSeries₂ : CA.IsCNL (PowerSeries k) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  exact CA.IsCNL.mk (R := MvPowerSeries Unit k)

theorem finite_residueField [Finite k] : Finite (IsLocalRing.ResidueField (PowerSeries k)) := by
  refine Finite.of_surjective (fun a : k => IsLocalRing.residue (PowerSeries k) (C a)) fun z => ?_
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective z
  refine ⟨constantCoeff f, (Ideal.Quotient.eq.2 ?_)⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
  simp

theorem exists_root (hN : (N : k) ≠ 0) {d : PowerSeries k} (hd : constantCoeff d = 1) :
    ∃ a, constantCoeff a = 1 ∧ a ^ N * d = 1 := by
  have := isCNL_powerSeries₂ (k := k)
  have hu : IsUnit d := by rw [isUnit_iff_constantCoeff, hd]; exact isUnit_one
  obtain ⟨u, rfl⟩ := hu
  have hu' : constantCoeff (↑u⁻¹ : PowerSeries k) = 1 := by
    have := congrArg constantCoeff u.inv_mul
    rwa [map_mul, hd, mul_one, map_one] at this
  have h0 : N ≠ 0 := fun e => hN (by simp [e])
  obtain ⟨a, ha, hm⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal (PowerSeries k))
    (Polynomial.X ^ N - Polynomial.C (↑u⁻¹ : PowerSeries k)) (Polynomial.monic_X_pow_sub_C _ h0) 1
    (by rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]; simp [hu'])
    (IsUnit.map _ (by rw [isUnit_iff_constantCoeff]; simpa [Polynomial.derivative_X_pow] using hN))
  refine ⟨a, ?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff] at hm
    simpa [sub_eq_zero] using hm
  · have : a ^ N - (↑u⁻¹ : PowerSeries k) = 0 := by simpa using ha
    rw [sub_eq_zero.1 this, Units.inv_mul]

open Classical in
def root (N : ℕ) (d : PowerSeries k) : PowerSeries k :=
  if h : ∃ a, constantCoeff a = 1 ∧ a ^ N * d = 1 then h.choose else 1

theorem cc_root (d : PowerSeries k) : constantCoeff (root N d) = 1 := by
  unfold root; split
  · next h => exact h.choose_spec.1
  · simp

theorem isUnit_root (d : PowerSeries k) : IsUnit (root N d) := by
  rw [isUnit_iff_constantCoeff, cc_root]; exact isUnit_one

theorem root_pow (hN : (N : k) ≠ 0) {d : PowerSeries k} (hd : constantCoeff d = 1) : root N d ^ N * d = 1 := by
  rw [root, dif_pos (exists_root hN hd)]; exact (exists_root hN hd).choose_spec.2

theorem sub_mem_of_pow (hN : (N : k) ≠ 0) {a b : PowerSeries k} (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    {I : Ideal (PowerSeries k)} (h : a ^ N - b ^ N ∈ I) : a - b ∈ I := by
  have hu : IsUnit (∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)) := by
    rw [isUnit_iff_constantCoeff]; simpa [ha, hb] using hN
  rw [← geom_sum₂_mul] at h
  exact (Ideal.unit_mul_mem_iff_mem I hu).1 h

theorem root_sub_mem (hN : (N : k) ≠ 0) {d d' : PowerSeries k} (hd : constantCoeff d = 1) (hd' : constantCoeff d' = 1)
    {I : Ideal (PowerSeries k)} (h : d - d' ∈ I) : root N d - root N d' ∈ I := by
  refine sub_mem_of_pow hN (cc_root d) (cc_root d') ?_
  rw [show root N d ^ N - root N d' ^ N = (root N d ^ N * root N d' ^ N) * -(d - d') by
    linear_combination (root N d ^ N) * (-root_pow hN hd') + (root N d' ^ N) * root_pow hN hd]
  exact I.mul_mem_left _ (neg_mem h)

theorem root_eq (hN : (N : k) ≠ 0) {d a : PowerSeries k} (ha : constantCoeff a = 1) (h : a ^ N * d = 1) :
    root N d = a := by
  have hd : constantCoeff d = 1 := by simpa [ha] using congrArg constantCoeff h
  refine sub_eq_zero.1 (Ideal.mem_bot.1 (sub_mem_of_pow hN (cc_root d) ha (I := ⊥) ?_))
  rw [Ideal.mem_bot]
  linear_combination (a ^ N) * (-root_pow hN hd (d := d)) * (-1) + (root N d ^ N) * (-h)

theorem root_one (hN : (N : k) ≠ 0) : root N (1 : PowerSeries k) = 1 := root_eq hN (map_one _) (by simp)

theorem root_mul (hN : (N : k) ≠ 0) {d d' : PowerSeries k} (hd : constantCoeff d = 1) (hd' : constantCoeff d' = 1) :
    root N (d * d') = root N d * root N d' :=
  root_eq hN (by simp [cc_root]) (by rw [mul_pow, mul_mul_mul_comm, root_pow hN hd, root_pow hN hd', one_mul])

theorem isCont_root (hN : (N : k) ≠ 0) {T : Type} [TopologicalSpace T] {d : T → PowerSeries k}
    (hd : ∀ t, constantCoeff (d t) = 1) (h : IsCont (PowerSeries k) d) :
    IsCont (PowerSeries k) fun t => root N (d t) := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun m t => ?_⟩
  filter_upwards [h.eventually_mem_top m t] with s hs
  rw [smul_eq_mul, Ideal.mul_top] at hs ⊢
  exact root_sub_mem hN (hd s) (hd t) hs

def order (k : Type) [Field k] (n : ℕ) : Subalgebra (PowerSeries k) (Mat n (PowerSeries k)) :=
  { ((Matrix.scalar (Fin (n + 1)) : k →+* Mat n k).range.comap
      (constantCoeff (R := k)).mapMatrix).toSubsemiring with
    algebraMap_mem' := fun r => ⟨constantCoeff r, by
      ext i l; by_cases h : i = l <;> simp [h, Matrix.algebraMap_matrix_apply]⟩ }

theorem mem_order {a : Mat n (PowerSeries k)} :
    a ∈ order k n ↔ ∃ r : k, Matrix.scalar (Fin (n + 1)) r = a.map constantCoeff := Iff.rfl

theorem mem_order_of_cc {a : Mat n (PowerSeries k)} (r : k) (h : a.map constantCoeff = Matrix.scalar _ r) :
    a ∈ order k n := mem_order.2 ⟨r, h.symm⟩

theorem transpose_mem_order {a : Mat n (PowerSeries k)} (h : a ∈ order k n) : a.transpose ∈ order k n := by
  obtain ⟨r, hr⟩ := mem_order.1 h
  refine mem_order_of_cc r ?_
  ext i l
  have := congrFun (congrFun hr l) i
  simp only [Matrix.scalar_apply, Matrix.map_apply] at this ⊢
  rw [Matrix.transpose_apply, ← this]
  by_cases e : i = l <;> simp [e, eq_comm]

theorem smul_X_mem_order (M : Mat n (PowerSeries k)) : (X : PowerSeries k) • M ∈ order k n :=
  mem_order_of_cc 0 (by ext i l; simp)

theorem exists_eq {a : Mat n (PowerSeries k)} (h : a ∈ order k n) :
    ∃ (r : PowerSeries k) (M : Mat n (PowerSeries k)), a = r • (1 : Mat n (PowerSeries k)) + (X : PowerSeries k) • M := by
  obtain ⟨r, hr⟩ := mem_order.1 h
  have h : ∀ i l, X ∣ (a - C r • (1 : Mat n (PowerSeries k))) i l := fun i l => by
    have := congrFun (congrFun hr i) l
    rw [X_dvd_iff]
    simp only [Matrix.scalar_apply, Matrix.map_apply] at this
    by_cases e : i = l
    · subst e; simp at this; simp [← this]
    · simp [e] at this; simp [e, this]
  choose M hM using h
  refine ⟨C r, Matrix.of M, ?_⟩
  ext i l
  have := hM i l
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← this]
  ring_nf

theorem order_gen : ∃ s : Finset (Mat n (PowerSeries k)), s.card ≤ 2 * (n + 1) ^ 2 ∧
    Submodule.span (PowerSeries k) (s : Set (Mat n (PowerSeries k))) = (order k n).toSubmodule := by
  classical
  refine ⟨insert 1 (Finset.univ.image fun q : Fin (n + 1) × Fin (n + 1) => Matrix.single q.1 q.2 X), ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have h1 := (Finset.card_image_le (s := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))))
      (f := fun q => Matrix.single q.1 q.2 (X : PowerSeries k)))
    have h2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at h1
    omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun a ha => ?_
  · intro a ha
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_insert_iff,
      Set.mem_range] at ha
    rcases ha with rfl | ⟨q, rfl⟩
    · exact (order k n).one_mem
    · exact mem_order_of_cc 0 (by ext i l; by_cases e : q.1 = i ∧ q.2 = l <;> simp [Matrix.single, e])
  obtain ⟨r, M, rfl⟩ := exists_eq ha
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
  rw [Matrix.matrix_eq_sum_single M, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [Finset.smul_sum]
  refine sum_mem fun l _ => ?_
  rw [show (X : PowerSeries k) • Matrix.single i l (M i l) = M i l • Matrix.single i l X by
    rw [Matrix.smul_single, Matrix.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem mem_smul_order {a : Mat n (PowerSeries k)} (h₀ : a.map constantCoeff = 0) (h₁ : a.map (coeff 1) = 0) :
    a ∈ Ideal.span {(X : PowerSeries k)} • (order k n).toSubmodule := by
  have h : ∀ i l, X ^ 2 ∣ a i l := fun i l => X_pow_dvd_iff.2 fun m hm => by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simpa using congrFun (congrFun h₀ i) l
    · simpa using congrFun (congrFun h₁ i) l
  choose M hM using h
  rw [show a = (X : PowerSeries k) • ((X : PowerSeries k) • Matrix.of M) by
    ext i l; simp [hM, sq, mul_assoc]]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self X) (smul_X_mem_order _)

theorem span_eq_order (hN : ((n + 1 : ℕ) : k) ≠ 0) (T : Set (Mat n (PowerSeries k))) (hT : T ⊆ order k n)
    (h : ∀ M : Mat n k, M.trace = 0 → ∃ t ∈ T, t.map constantCoeff = 1 ∧ t.map (coeff 1) = M) :
    Submodule.span (PowerSeries k) T = (order k n).toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 hT) ?_
  obtain ⟨s, -, hs⟩ := order_gen (k := k) (n := n)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (hs ▸ Submodule.fg_span s.finite_toSet)
    (I := Ideal.span {(X : PowerSeries k)}) ?_ ?_
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp
  obtain ⟨t₀, ht₀, a₀, b₀⟩ := h 0 (Matrix.trace_zero _ _)
  have one : (1 : Mat n (PowerSeries k)) ∈
      Submodule.span (PowerSeries k) T ⊔ Ideal.span {(X : PowerSeries k)} • (order k n).toSubmodule := by
    rw [show (1 : Mat n (PowerSeries k)) = t₀ + (1 - t₀) by abel]
    refine Submodule.add_mem_sup (Submodule.subset_span ht₀) (mem_smul_order ?_ ?_)
    · rw [Matrix.map_sub _ (map_sub _), a₀, Matrix.map_one _ (map_zero _) (map_one _), sub_self]
    · rw [Matrix.map_sub _ (map_sub _), b₀, sub_zero]
      ext i l; by_cases e : i = l <;> simp [e, coeff_one]
  intro a ha
  obtain ⟨r, M, rfl⟩ := exists_eq ha
  refine add_mem (Submodule.smul_mem _ r one) ?_
  set M₀ : Mat n k := M.map constantCoeff with hM₀
  set c : k := M₀.trace / (n + 1 : ℕ) with hc
  obtain ⟨t, ht, a₁, b₁⟩ := h (M₀ - c • 1) (by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hc,
      div_mul_cancel₀ _ hN, sub_self])
  rw [show (X : PowerSeries k) • M = (t - t₀) + ((X * C c) • (1 : Mat n (PowerSeries k))
      + ((X : PowerSeries k) • M - (t - t₀) - (X * C c) • (1 : Mat n (PowerSeries k)))) by abel]
  refine Submodule.add_mem_sup (sub_mem (Submodule.subset_span ht) (Submodule.subset_span ht₀))
    (add_mem (Submodule.smul_mem_smul (Ideal.mem_span_singleton.2 (dvd_mul_right X (C c))) (order k n).one_mem)
      (mem_smul_order ?_ ?_))
  · ext i l
    have u := congrFun (congrFun a₁ i) l
    have u₀ := congrFun (congrFun a₀ i) l
    simp only [Matrix.map_apply] at u u₀
    simp [u, u₀]
  · ext i l
    have u := congrFun (congrFun b₁ i) l
    have u₀ := congrFun (congrFun b₀ i) l
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply] at u u₀
    by_cases e : i = l <;> simp [e, hM₀, coeff_succ_X_mul] at u u₀ ⊢ <;> simp [u, u₀]

theorem mem_smul_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {a : R} {P : Submodule R M} {e : M} :
    e ∈ Ideal.span {a} • P ↔ ∃ m ∈ P, a • m = e := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

end ArtinAllFieldsProofs.TruncatedPointLifting
