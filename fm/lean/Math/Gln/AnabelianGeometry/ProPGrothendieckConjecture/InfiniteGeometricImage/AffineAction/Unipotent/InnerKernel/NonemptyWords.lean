import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.LieAlgebra.Rational
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.OperatorMatrixPairs

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Module Matrix ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
section
variable {K A S : Type} [Field K] [Ring A] [Algebra K A] {M : S → A} {r : ℕ}
theorem exists_central_longWordSpan_step (b : longWordSpan K M r = ⊥) {g : Submodule K A} (g1 : g ≤ longWordSpan K M 1) (br : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g) (n : g ≠ ⊥) :
    ∃ j, g ⊓ longWordSpan K M (j + 1) ≠ ⊥ ∧ ∀ X ∈ g ⊓ longWordSpan K M (j + 1), ∀ Y ∈ g, X * Y = Y * X := by
  classical
  have ex : ∃ i, g ⊓ longWordSpan K M (i + 1) = ⊥ := ⟨r, eq_bot_iff.2 (inf_le_right.trans ((longWordSpan_antitone r.le_succ).trans b.le))⟩
  obtain ⟨j, e⟩ : ∃ j, Nat.find ex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun z => n (by
    have := Nat.find_spec ex
    rwa [z, zero_add, inf_eq_left.2 g1] at this)
  refine ⟨j, Nat.find_min ex (by omega), fun X x Y y => sub_eq_zero.1 ((Submodule.mem_bot K).1 ?_)⟩
  have := Nat.find_spec ex
  rw [e] at this
  rw [← this]
  exact ⟨br X x.1 Y y, sub_mem (t4_mu x.2 (g1 y)) (longWordSpan_antitone (by omega) (t4_mu (g1 y) x.2))⟩
theorem map_mem_longWordSpan (T : A →ₗ[K] A) (t1 : T 1 = 1) (tm : ∀ a b, T (a * b) = T a * T b) (h : ∀ k, ∃ k', T (M k) = M k') (n : ℕ) {X} (x : X ∈ longWordSpan K M n) : T X ∈ longWordSpan K M n := by
  choose f hf using h
  refine (Submodule.span_le (p := (longWordSpan K M n).comap T)).2 ?_ x
  rintro _ ⟨w, l, rfl⟩
  have : ∀ w : List S, T (w.map M).prod = ((w.map f).map M).prod := fun w => by
    induction w with
    | nil => simpa using t1
    | cons k w i => simp only [List.map_cons, List.prod_cons, tm, hf, i]
  show T (w.map M).prod ∈ longWordSpan K M n
  rw [this]
  exact t4_w (by simpa using l)
theorem pow_mem_longWordSpan {X} (x : X ∈ longWordSpan K M 1) (i : ℕ) : X ^ i ∈ longWordSpan K M i := by
  induction i with
  | zero => simpa using t4_w (K := K) (M := M) (w := []) le_rfl
  | succ i h => rw [pow_succ]; exact t4_mu h x
variable (K M) in
def nonemptyWordAlgebra : NonUnitalSubalgebra K A := { longWordSpan K M 1 with mul_mem' := fun a b => longWordSpan_antitone (by norm_num) (t4_mu a b) }
end
section
variable {p : ℕ} [Fact p.Prime] {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] {u v B : M}
theorem eventually_norm_pow_sub_one_le (h : laL p u B) : ∀ᶠ k : ℕ in atTop, ‖u ^ p ^ k - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 :=
  (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog h)).eventually (Iic_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))
theorem log_eq_zero_of_pow_eq_one (a : laL p u B) {N : ℕ} (n : N ≠ 0) (e : u ^ N = 1) : B = 0 := by
  have := tendsto_nhds_unique (isLog_pow a N) (e.symm ▸ log_one_eq_zero)
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p]] at this
  exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n)
theorem laL_conj {G : Type} [Group G] (ρ : G →* M) {x : G} {X : M} (a : laL p (ρ x) X) (y : G) : laL p (ρ (y * x * y⁻¹)) (ρ y * X * ρ y⁻¹) :=
  ((Tendsto.const_mul (ρ y) a).mul_const (ρ y⁻¹)).congr fun k => by
    show ρ y * _ • (ρ x ^ _ - 1) * _ = _ • (ρ (y * x * y⁻¹) ^ _ - 1)
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, ← map_pow, ← map_pow, conj_pow, map_mul, map_mul]
variable [IsUltrametricDist M]
theorem tendsto_pow_of_tendsto_exponent (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (k : ‖v - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : laL p u B) {z : ℚ_[p]} (b : laL p v (z • B)) {c : ℕ → ℕ} (t : Tendsto (fun i => (c i : ℚ_[p])) atTop (𝓝 z)) :
    Tendsto (fun i => u ^ c i) atTop (𝓝 v) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (g := fun i => 2 * ‖((c i : ℚ_[p]) - z) • B‖) (fun i => ?_) ?_)
  · have l := norm_log_sub_log_sub_le_half (norm_pow_sub_one_le₆ h (pow_le_one₀ (inv_prime_pos_and_le_half (p := p)).1.le ((inv_prime_pos_and_le_half (p := p)).2.1.trans (by norm_num))) (c i)) k (isLog_pow a (c i)) b
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], ← sub_smul] at l
    have := norm_sub_le (((c i : ℚ_[p]) - z) • B) (((c i : ℚ_[p]) - z) • B - (u ^ c i - v))
    rw [sub_sub_cancel] at this
    linarith
  · simpa using (((t.sub_const z).smul_const B).norm.const_mul 2)
variable [FiniteDimensional ℚ_[p] M] {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* M}
theorem commute_of_commute_log (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : laL p u B) {g : M} (e : g * B = B * g) : g * u = u * g := by
  have := (NonUnitalSubalgebra.mem_centralizer_iff ℚ_[p]).1 (sub_one_mem_of_log_mem (NonUnitalSubalgebra.centralizer ℚ_[p] {g}) h a ((NonUnitalSubalgebra.mem_centralizer_iff ℚ_[p]).2 (by simpa using e))) g rfl
  simpa [mul_sub, sub_mul] using this
omit [FiniteDimensional ℚ_[p] M] [TopologicalSpace G] in
theorem tendsto_pow_conj_of_tendsto_exponent (ρ : G →* M) {x σ : G} {z : ℚ_[p]} (h : ‖ρ x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : laL p (ρ x) B) (e : ρ σ * B * ρ σ⁻¹ = z • B) :
    ∃ k : ℕ, ‖ρ (x ^ p ^ k) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 ∧ laL p (ρ (x ^ p ^ k)) ((p ^ k) • B) ∧
      ∀ c : ℕ → ℕ, Tendsto (fun i => (c i : ℚ_[p])) atTop (𝓝 z) → Tendsto (fun i => ρ (x ^ p ^ k) ^ c i) atTop (𝓝 (ρ (σ * x ^ p ^ k * σ⁻¹))) := by
  have lv := laL_conj ρ a σ
  rw [e] at lv
  obtain ⟨k, hk⟩ := (eventually_norm_pow_sub_one_le lv).exists
  have h1 : ‖ρ (x ^ p ^ k) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    rw [map_pow]; exact norm_pow_sub_one_le₆ h (pow_le_one₀ (inv_prime_pos_and_le_half (p := p)).1.le ((inv_prime_pos_and_le_half (p := p)).2.1.trans (by norm_num))) _
  have a1 : laL p (ρ (x ^ p ^ k)) ((p ^ k) • B) := by rw [map_pow]; exact isLog_pow a _
  refine ⟨k, h1, a1, fun c t => tendsto_pow_of_tendsto_exponent h1 ?_ a1 ?_ t⟩
  · rw [← conj_pow, map_pow]; exact hk
  · rw [← conj_pow, map_pow, smul_comm]; exact isLog_pow lv _
variable (p) in
def logOfSubgroupElement (ρ : G →* M) (D : Subgroup G) : {z : G × M // z.1 ∈ D ∧ laL p (ρ z.1) z.2} → M := fun z => z.1.2
variable (c : Continuous ρ) (D : Subgroup G) [CompactSpace D]
include c
theorem tangentConeSubmodule_le_longWordSpan : tangentConeSubmodule p (ρ.comp D.subtype) ≤ longWordSpan ℚ_[p] (logOfSubgroupElement p ρ D) 1 := fun A m => by
  obtain ⟨s, x, s0, -, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) m
  rw [← Submodule.smul_mem_iff _ s0]
  exact t4_w1 (K := ℚ_[p]) (M := logOfSubgroupElement p ρ D) ⟨(x.1, s • A), x.2, a⟩
theorem exists_stable_central_submodule_key {σ : G} (hσ : ∀ d ∈ D, σ * d * σ⁻¹ ∈ D) {r : ℕ} (b : longWordSpan ℚ_[p] (logOfSubgroupElement p ρ D) r = ⊥) (n : tangentConeSubmodule p (ρ.comp D.subtype) ≠ ⊥) :
    ∃ W : Submodule ℚ_[p] M, W ≠ ⊥ ∧ W ≤ tangentConeSubmodule p (ρ.comp D.subtype) ∧ (∀ A ∈ W, ρ σ * A * ρ σ⁻¹ ∈ W) ∧ ∀ A ∈ W, ∀ B ∈ tangentConeSubmodule p (ρ.comp D.subtype), A * B = B * A := by
  obtain ⟨j, w0, cm⟩ := exists_central_longWordSpan_step b (tangentConeSubmodule_le_longWordSpan c D) (fun X x Y y => commutator_mem_tangentCone (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) x y) n
  refine ⟨_, w0, inf_le_left, fun A m => Submodule.mem_inf.2 ⟨?_, ?_⟩, cm⟩
  · obtain ⟨s, x, s0, -, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) m.1
    rw [← Submodule.smul_mem_iff _ s0, ← smul_mul_assoc, ← mul_smul_comm]
    exact log_mem_tangentCone (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) (x := ⟨σ * x * σ⁻¹, hσ _ x.2⟩) (laL_conj ρ a σ)
  · rw [← gm_ap (p := p)]
    exact map_mem_longWordSpan (conjugationRepresentation p ρ σ) (by rw [gm_ap, mul_one, ← map_mul, mul_inv_cancel, map_one]) (gm_mu ρ σ)
      (fun k => ⟨⟨(σ * k.1.1 * σ⁻¹, ρ σ * k.1.2 * ρ σ⁻¹), hσ _ k.2.1, laL_conj ρ k.2.2 σ⟩, gm_ap ρ σ _⟩) _ m.2
omit c [TopologicalSpace G] [CompactSpace D] in
theorem sub_one_pow_eq_zero_of_norm_le {r : ℕ} (b : longWordSpan ℚ_[p] (logOfSubgroupElement p ρ D) r = ⊥) {e} (m : e ∈ D) {A} (h : ‖ρ e - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : laL p (ρ e) A) : (ρ e - 1) ^ r = 0 :=
  (Submodule.mem_bot ℚ_[p]).1 (b ▸ pow_mem_longWordSpan (sub_one_mem_of_log_mem (nonemptyWordAlgebra ℚ_[p] (logOfSubgroupElement p ρ D)) h a (t4_w1 (K := ℚ_[p]) (M := logOfSubgroupElement p ρ D) ⟨(e, A), m, a⟩)) r)
omit c [TopologicalSpace G] [CompactSpace D] in
theorem exists_pow_sub_one_pow_eq_zero {r : ℕ} (b : longWordSpan ℚ_[p] (logOfSubgroupElement p ρ D) r = ⊥) {e} (m : e ∈ D) {A} (a : laL p (ρ e) A) : ∃ j : ℕ, (ρ (e ^ p ^ j) - 1) ^ r = 0 := by
  obtain ⟨j, h⟩ := (eventually_norm_pow_sub_one_le a).exists
  exact ⟨j, sub_one_pow_eq_zero_of_norm_le D b (pow_mem m _) (by rw [map_pow]; exact h) (by rw [map_pow]; exact isLog_pow a _)⟩
theorem exists_small_element_central_eigenvector {σ : G} {z : ℚ_[p]} {A : M} (m : A ∈ tangentConeSubmodule p (ρ.comp D.subtype)) (a0 : A ≠ 0) (wc : ∀ B ∈ tangentConeSubmodule p (ρ.comp D.subtype), A * B = B * A) (hA : ρ σ * A * ρ σ⁻¹ = z • A) :
    ∃ x ∈ D, (∀ N : ℕ, N ≠ 0 → ρ x ^ N ≠ 1) ∧ (∀ c : ℕ → ℕ, Tendsto (fun i => (c i : ℚ_[p])) atTop (𝓝 z) → Tendsto (fun i => ρ x ^ c i) atTop (𝓝 (ρ (σ * x * σ⁻¹)))) ∧
      ∀ᶠ e : D in 𝓝 1, ρ e * ρ x = ρ x * ρ e := by
  obtain ⟨t, x, t0, nb, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) m
  obtain ⟨k, h1, a1, l⟩ := tendsto_pow_conj_of_tendsto_exponent ρ (x := x.1) (σ := σ) (z := z) nb a (by rw [mul_smul_comm, smul_mul_assoc, hA, smul_comm])
  refine ⟨_, pow_mem x.2 (p ^ k), fun N n e => a0 ?_, l, ?_⟩
  · have := log_eq_zero_of_pow_eq_one a1 n e
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero k (Fact.out : p.Prime).ne_zero)) t0)
  · refine (eventually_sub_one_mem_of_tangentCone_le (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) (NonUnitalSubalgebra.centralizer ℚ_[p] {A}) fun B b =>
      (NonUnitalSubalgebra.mem_centralizer_iff ℚ_[p]).2 (by simpa using wc B b)).mono fun e h => commute_of_commute_log h1 a1 ?_
    have := (NonUnitalSubalgebra.mem_centralizer_iff ℚ_[p]).1 h A rfl
    have w : ρ e * A = A * ρ e := by simpa [mul_sub, sub_mul, eq_comm] using this
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, w]
omit c [FiniteDimensional ℚ_[p] M] [IsUltrametricDist M] in
theorem relIndex_ne_zero_of_eventually_mem [IsTopologicalGroup G] (P : Subgroup G) (h : ∀ᶠ x : D in 𝓝 1, x.1 ∈ P) : P.relIndex D ≠ 0 := by
  have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_of_mem_nhds (P.subgroupOf D) (g := 1) h)
  exact Subgroup.index_ne_zero_of_finite
end
section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem exists_rational_eigenvector (W : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p])) (R R' : Matrix (Fin n) (Fin n) ℚ_[p]) (c : ℚ_[p]) {X} (x : X ∈ matrixScalarExtension W) (x0 : X ≠ 0)
    (h : bc R * X * bc R' = algebraMap ℚ_[p] ℂ_[p] c • X) : ∃ A ∈ W, A ≠ 0 ∧ R * A * R' = c • A := by
  obtain ⟨i, j, o⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! z
    exact x0 (Matrix.ext z)
  obtain ⟨τ, t⟩ : ∃ τ : Dual ℚ_[p] ℂ_[p], τ (X i j) ≠ 0 := by
    by_contra! z
    exact o ((forall_dual_apply_eq_zero_iff ℚ_[p] _).1 z)
  refine ⟨X.map τ, x τ, fun z => t (congrFun (congrFun z i) j), ?_⟩
  rw [← baseChange_mul_map_dual, ← gm_tr, h]
  exact Matrix.ext fun a b => VirtuallySolubleAction.dual_apply_algebraMap_mul τ c (X a b)
theorem exists_eigenvector_mem_invariant_submodule {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [FiniteDimensional ℂ_[p] V] (T : End ℂ_[p] V) (U : Submodule ℂ_[p] V) (h : ∀ A ∈ U, T A ∈ U) (n : U ≠ ⊥) :
    ∃ A ∈ U, A ≠ 0 ∧ ∃ α : ℂ_[p], T A = α • A := by
  have := (Submodule.nontrivial_iff_ne_bot).2 n
  obtain ⟨α, a⟩ := Module.End.exists_eigenvalue (T.restrict h)
  obtain ⟨v, b⟩ := a.exists_hasEigenvector
  exact ⟨v.1, v.2, fun z => b.2 (Subtype.ext z), α, congrArg Subtype.val b.apply_eq_smul⟩
end
end ProPGrothendieck.SO.A.U
