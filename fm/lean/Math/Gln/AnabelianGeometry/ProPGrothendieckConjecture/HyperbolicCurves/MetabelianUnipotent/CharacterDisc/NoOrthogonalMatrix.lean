import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.IrreducibleModuloScalars

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Matrix
variable {G I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {a a' : G → Matrix I I R}
variable (a) in
def NoTraceOrthogonalMatrix : Prop := ∀ T : Matrix I I R, (∀ g, (T * a g).trace = 0) → T = 0
theorem noTraceOrthogonalMatrix_iff_span_eq_top {K : Type} [Field K] {a : G → Matrix I I K} : NoTraceOrthogonalMatrix a ↔ Submodule.span K (Set.range a) = ⊤ := by
  refine ⟨fun h => by_contra fun n => ?_, fun h T o => ?_⟩
  · obtain ⟨φ, n, o⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e : ∀ b, ((of fun i j => φ (single j i 1)) * b).trace = φ b := fun b => by
      conv_rhs => rw [matrix_eq_sum_single b]
      rw [Finset.sum_comm]
      simp only [trace, diag, mul_apply, of_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    exact n (LinearMap.ext fun b => by rw [← e, h _ fun g => (e _).trans (o (Submodule.subset_span ⟨g, rfl⟩))]; simp)
  · have := LinearMap.ext_on_range h (f := traceLinearMap I K K ∘ₗ LinearMap.mulLeft K T) (g := 0) o
    ext i j
    simpa [trace_mul_single] using LinearMap.congr_fun this (single j i 1)
theorem intertwiner_det_ne_zero_and_proportional [IsDomain R] (h : NoTraceOrthogonalMatrix a) {B B' : Matrix I I R} (b : ∀ g, B * a g = a' g * B) (b' : ∀ g, B' * a g = a' g * B') :
    (B ≠ 0 → B.det ≠ 0) ∧ ∃ α β : R, (α ≠ 0 ∨ β ≠ 0) ∧ α • B = β • B' := by
  have d : B ≠ 0 → B.det ≠ 0 := fun n o => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 o
    obtain ⟨k, v0⟩ := Function.ne_iff.1 v0
    refine n (Matrix.ext fun i j => (mul_eq_zero.1 (congrFun (congrFun (h (vecMulVec v (B i)) fun g => ?_) k) j)).resolve_left v0)
    have : (B * a g) *ᵥ v = 0 := by rw [b, ← mulVec_mulVec, e, mulVec_zero]
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm]
    exact congrFun this i
  refine ⟨d, ?_⟩
  by_cases n : B = 0
  · exact ⟨1, 0, .inl one_ne_zero, by simp [n]⟩
  have c : ∀ g, B.adjugate * B' * a g = a g * (B.adjugate * B') := fun g => smul_right_injective _ (d n) (by
    have := congrArg (B.adjugate * · * B.adjugate * B') (b g)
    simp only [← mul_assoc, adjugate_mul] at this
    simp only [mul_assoc _ B, mul_adjugate, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at this
    simp only [mul_assoc, b'] at this ⊢
    exact this.symm)
  obtain ⟨c, e⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => sub_eq_zero.1 (h (single i j 1 * (B.adjugate * B') - B.adjugate * B' * single i j 1) fun g => by
    rw [sub_mul, trace_sub, mul_assoc, c, mul_assoc _ _ (a g), trace_mul_comm (B.adjugate * B'), mul_assoc, sub_self])
  refine ⟨c, B.det, .inr (d n), ?_⟩
  have := congrArg (B * ·) e
  simpa only [← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, mul_one] using this
theorem exists_intertwiner_of_trace_eq_field {K : Type} [Field K] [Mul G] [Nonempty I] {a a' : G → Matrix I I K} (h : NoTraceOrthogonalMatrix a) (h' : NoTraceOrthogonalMatrix a') {D : K} (m : ∀ g k, a g * a k = D • a (g * k)) (m' : ∀ g k, a' g * a' k = D • a' (g * k))
    (t : ∀ g, (a g).trace = (a' g).trace) : ∃ B ≠ 0, ∀ g, B * a g = a' g * B := by
  have s := noTraceOrthogonalMatrix_iff_span_eq_top.1 h
  obtain ⟨F, hF⟩ := (Finsupp.linearCombination K a).exists_rightInverse_of_surjective (by rw [Finsupp.range_linearCombination, s])
  have e : ∀ k c, (Finsupp.linearCombination K a' c * a' k).trace = (Finsupp.linearCombination K a c * a k).trace := fun k c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d u v => simp [add_mul, u, v]
    | single g c => simp [m, m', t]
  let Φ := Finsupp.linearCombination K a' ∘ₗ F
  have p : ∀ g, Φ (a g) = a' g := fun g => sub_eq_zero.1 (h' _ fun k => by
    rw [sub_mul, trace_sub, LinearMap.comp_apply, e, show Finsupp.linearCombination K a (F (a g)) = a g from LinearMap.congr_fun hF _, m, m', trace_smul, trace_smul, t, sub_self])
  have q : ∀ g b, Φ (a g * b) = a' g * Φ b := fun g => LinearMap.congr_fun (LinearMap.ext_on_range s (f := Φ ∘ₗ LinearMap.mulLeft K (a g)) (g := LinearMap.mulLeft K (a' g) ∘ₗ Φ) fun k => by
    simp only [LinearMap.comp_apply Φ, LinearMap.comp_apply _ Φ, LinearMap.mulLeft_apply, m, map_smul, p, m'])
  clear_value Φ
  obtain ⟨i, j, k, l, n⟩ : ∃ i j k l, Φ (single i j 1) k l ≠ 0 := by
    by_contra! n
    refine one_ne_zero (h' 1 fun g => ?_)
    rw [← p, show Φ = 0 from (stdBasis K I I).ext fun ⟨i, j⟩ => by rw [stdBasis_eq_single]; exact Matrix.ext (n i j)]
    simp
  refine ⟨of fun k i => Φ (single i j 1) k l, fun o => n (congrFun (congrFun o k) i), fun g => Matrix.ext fun u v => ?_⟩
  refine Eq.trans ?_ (congrFun (congrFun (q g (single v j 1)) u) l)
  rw [show a g * single v j 1 = ∑ w, a g w v • single w j 1 from Matrix.ext fun x y => by
    by_cases o : j = y <;> simp [Matrix.sum_apply, single_apply, mul_apply, o], map_sum]
  simp only [map_smul, mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, mul_comm]
omit [DecidableEq I] in
theorem t9_cl (R : Type) {K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (T : Matrix I I K) : ∃ d ≠ (0 : K), ∃ U : Matrix I I R, U.map (algebraMap _ _) = d • T := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) fun z : I × I => T z.1 z.2
  choose U e using e
  exact ⟨algebraMap _ _ d.1, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2, of fun i j => U (i, j), Matrix.ext fun i j => (e (i, j)).trans (Algebra.smul_def _ _)⟩
omit [DecidableEq I] in
theorem t9_fr [IsDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (h : NoTraceOrthogonalMatrix a) : NoTraceOrthogonalMatrix fun g => (a g).map (algebraMap _ K) := fun T o => by
  obtain ⟨d, n, U, e⟩ := t9_cl R T
  rw [h U fun g => IsFractionRing.injective R K (by rw [AddMonoidHom.map_trace, Matrix.map_mul, e, smul_mul_assoc, trace_smul, o, smul_zero, map_zero])] at e
  exact (smul_eq_zero.1 (e.symm.trans (Matrix.map_zero _ (map_zero _)))).resolve_left n
theorem exists_intertwiner_of_trace_eq_domain [IsDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Mul G] [Nonempty I] (h : NoTraceOrthogonalMatrix a) (h' : NoTraceOrthogonalMatrix a') {D : R} (m : ∀ g k, a g * a k = D • a (g * k))
    (m' : ∀ g k, a' g * a' k = D • a' (g * k)) (t : ∀ g, (a g).trace = (a' g).trace) : ∃ B ≠ 0, ∀ g, B * a g = a' g * B := by
  have k : ∀ a : G → Matrix I I R, (∀ g k, a g * a k = D • a (g * k)) → ∀ g k,
      (a g).map (algebraMap _ K) * (a k).map (algebraMap _ _) = algebraMap _ K D • (a (g * k)).map (algebraMap _ _) := fun a m g k => by
    rw [← Matrix.map_mul, m]
    ext; simp
  obtain ⟨B, b, e⟩ := exists_intertwiner_of_trace_eq_field (t9_fr K h) (t9_fr K h') (k a m) (k a' m') fun g => by
    rw [← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace, t]
  obtain ⟨d, d0, U, u⟩ := t9_cl R B
  refine ⟨U, fun o => smul_ne_zero d0 b ?_, fun g => map_injective (IsFractionRing.injective R K) ?_⟩
  · rw [← u, o, Matrix.map_zero _ (map_zero _)]
  · simp only [Matrix.map_mul, u, smul_mul_assoc, mul_smul_comm, e]
theorem t9_exS {S : Type} [CommRing S] [IsDomain S] [Mul G] [Nonempty I] (f : S →+* R) (j : Function.Injective f) {a a' : G → Matrix I I S} (h : NoTraceOrthogonalMatrix fun g => (a g).map f) (h' : NoTraceOrthogonalMatrix fun g => (a' g).map f) {D : S}
    (m : ∀ g k, (a g).map f * (a k).map f = f D • (a (g * k)).map f) (m' : ∀ g k, (a' g).map f * (a' k).map f = f D • (a' (g * k)).map f) (t : ∀ g, ((a g).map f).trace = ((a' g).map f).trace) :
    ∃ B : Matrix I I S, B.map f ≠ 0 ∧ ∀ g, B.map f * (a g).map f = (a' g).map f * B.map f := by
  have i : Function.Injective fun b : Matrix I I S => b.map f := map_injective j
  have z : (0 : Matrix I I S).map f = 0 := Matrix.map_zero _ (map_zero _)
  have n : ∀ a : G → Matrix I I S, (NoTraceOrthogonalMatrix fun g => (a g).map f) → NoTraceOrthogonalMatrix a := fun a h T o => i ((h _ fun g => by rw [← Matrix.map_mul, ← AddMonoidHom.map_trace, o, map_zero]).trans z.symm)
  have k : ∀ a : G → Matrix I I S, (∀ g k, (a g).map f * (a k).map f = f D • (a (g * k)).map f) → ∀ g k, a g * a k = D • a (g * k) := fun a m g k =>
    i (Matrix.map_mul.trans ((m g k).trans (by ext; simp)))
  obtain ⟨B, b, e⟩ := exists_intertwiner_of_trace_eq_domain (FractionRing S) (n a h) (n a' h') (k a m) (k a' m') fun g => j (by rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, t])
  exact ⟨B, fun o => b (i (o.trans z.symm)), fun g => by rw [← Matrix.map_mul, ← Matrix.map_mul, e]⟩
theorem t9_ex [IsDomain R] [Mul G] [Nonempty I] (S : Subring R) (h : NoTraceOrthogonalMatrix a) (h' : NoTraceOrthogonalMatrix a') {D : R} (d : D ∈ S) (s : ∀ g i j, a g i j ∈ S) (s' : ∀ g i j, a' g i j ∈ S) (m : ∀ g k, a g * a k = D • a (g * k))
    (m' : ∀ g k, a' g * a' k = D • a' (g * k)) (t : ∀ g, (a g).trace = (a' g).trace) : ∃ B ≠ 0, (∀ i j, B i j ∈ S) ∧ ∀ g, B * a g = a' g * B :=
  let ⟨B, b, e⟩ := t9_exS S.subtype S.subtype_injective (a := fun g i j => ⟨_, s g i j⟩) (a' := fun g i j => ⟨_, s' g i j⟩) h h' (D := ⟨D, d⟩) m m' t
  ⟨_, b, fun i j => (B i j).2, e⟩
theorem t9_big {K : Type} [Field K] [CharZero K] [Group G] {r : ℕ} (hr : 2 ≤ r) (ρ : G →* Matrix (Fin r) (Fin r) K) (b : HasMaximalConjugationSpan (ρ '' Set.univ)) : NoTraceOrthogonalMatrix fun g : commutator G => ρ g := by
  have r0 : r ≠ 0 := by omega
  by_cases s : ∀ g ∈ commutator G, ∃ c : K, ρ g = c • 1
  · exfalso
    have c : ∀ S ∈ scalarTraceZeroPreservingMaps (K := K) (r := r), ∀ T ∈ scalarTraceZeroPreservingMaps, S * T = T * S := by
      rw [← span_matrixGroupAdjoint_eq ρ r0 _ b]
      intro S u T v
      refine Commute.span_left (fun S u => Commute.span_right (fun T v => ?_) T v) S u
      obtain ⟨g, -, rfl⟩ := u
      obtain ⟨k, -, rfl⟩ := v
      have := (matrixGroupAdjoint_eq_one ρ _).2 (s _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top k)))
      rw [commute_iff_eq, ← map_mul, ← map_mul, ← one_mul (matrixGroupAdjoint ρ (k * g)), ← this, ← map_mul, commutatorElement_def]
      congr 1; group
    have m : ∀ X, matrixLieAdjoint X ∈ scalarTraceZeroPreservingMaps (K := K) (r := r) := fun X => ⟨0, by simp, fun Y => by simp [trace_mul_comm X]⟩
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have n : i ≠ j := by simp [i, j]
    have := congrFun (congrFun (LinearMap.congr_fun (c _ (m (single i i 1)) _ (m (single i j 1))) (single i i 1)) i) j
    simp [n.symm] at this
  push Not at s
  obtain ⟨g, m, s⟩ := s
  refine noTraceOrthogonalMatrix_iff_span_eq_top.2 (eq_top_of_conj_stable_of_not_scalar ρ r0 _ b _ (Submodule.subset_span ⟨1, map_one ρ⟩) (fun k _ Y u => ?_) _ (Submodule.subset_span ⟨⟨g, m⟩, rfl⟩) (not_exists.2 s))
  refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span K _).comap (matrixGroupAdjoint ρ k)) u
  rintro _ ⟨n, rfl⟩
  exact Submodule.subset_span ⟨⟨_, Subgroup.Normal.conj_mem inferInstance _ n.2 k⟩, by simp⟩
omit [DecidableEq I] in
theorem noTraceOrthogonalMatrix_smul [IsDomain R] (h : NoTraceOrthogonalMatrix a) {c : R} (n : c ≠ 0) : NoTraceOrthogonalMatrix fun g => c • a g := fun T o => h T fun g => by
  simpa [n] using o g
theorem t9_eq (h : NoTraceOrthogonalMatrix a) (f : R ≃+* R) : NoTraceOrthogonalMatrix fun g => (a g).map f := fun T o => by
  obtain ⟨T, rfl⟩ := (f.mapMatrix (m := I)).surjective T
  rw [h T fun g => f.injective (by rw [AddMonoidHom.map_trace, Matrix.map_mul, map_zero]; exact o g), map_zero]
theorem t9_adj (S : Subring R) {P : Matrix I I R} (h : ∀ i j, P i j ∈ S) (i j) : P.adjugate i j ∈ S :=
  congrFun (congrFun (S.subtype.map_adjugate (of fun i j => ⟨_, h i j⟩)) i) j ▸ Subtype.prop _
open PowerSeries Filter
variable {C : Type} [Field C]
omit [Fintype I] [DecidableEq I] in
theorem t9_X {f : Matrix I I C⟦X⟧} (h : f ≠ 0) : ∃ (k : ℕ) (f' : Matrix I I C⟦X⟧), f = (X : C⟦X⟧) ^ k • f' ∧ f'.map constantCoeff ≠ 0 := by
  classical
  have : ∃ k i j, coeff k (f i j) ≠ 0 := by
    by_contra! n
    exact h (Matrix.ext fun i j => PowerSeries.ext fun k => n k i j)
  choose f' e using fun i j => (X_pow_dvd_iff (φ := f i j)).2 fun m (o : m < Nat.find this) => by_contra fun n => Nat.find_min this o ⟨i, j, n⟩
  obtain ⟨i, j, n⟩ := Nat.find_spec this
  refine ⟨_, of f', Matrix.ext e, fun o => n ?_⟩
  rw [e i j, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
  exact congrFun (congrFun o i) j
omit [DecidableEq I] in
theorem t9_N0 {a : G → Matrix I I C⟦X⟧} (h : NoTraceOrthogonalMatrix fun g => (a g).map constantCoeff) : NoTraceOrthogonalMatrix a := fun T o => by_contra fun n => by
  obtain ⟨k, T, rfl, n'⟩ := t9_X n
  refine n' (h _ fun g => ?_)
  rw [← Matrix.map_mul, ← AddMonoidHom.map_trace, show (T * a g).trace = 0 by simpa using o g, map_zero]
variable {E J : Type} [Mul G] {S : Subring C⟦X⟧} {𝓔 : Filter E} {σ : E → C⟦X⟧ ≃+* C⟦X⟧} {v : E → J → C⟦X⟧} {κ : E → G → G → Prop}
variable (S 𝓔 σ v κ) in
structure t9L (M : G → Matrix I I C⟦X⟧) (D : C⟦X⟧) (P : Matrix I I C⟦X⟧) (ι : I → J) : Prop where
  d : D ∈ S ∧ D ≠ 0
  m : ∀ g, (∀ i j, M g i j ∈ S) ∧ ∀ k, M g * M k = D • M (g * k)
  p : (∀ i j, P i j ∈ S) ∧ P.det ≠ 0 ∧ ι.Injective
  t : ∀ᶠ e in 𝓔, ∃ m, ∃ c : C⟦X⟧, c ≠ 0 ∧ (∀ g k, κ e g k → D • (m * (M g).map (σ e)) = σ e D • (M k * m)) ∧ P * m = c • (diagonal (v e ∘ ι) * P.map (σ e))
theorem t9_abs [Nontrivial I] {M M' : G → Matrix I I C⟦X⟧} {D D' P P' ι ι'} (l : t9L S 𝓔 σ v κ M D P ι) (l' : t9L S 𝓔 σ v κ M' D' P' ι') (n : NoTraceOrthogonalMatrix M) (n' : NoTraceOrthogonalMatrix M') (t : ∀ g, (M g).trace * D' = (M' g).trace * D)
    (k : ∀ᶠ e in 𝓔, ∀ g, ∃ k, κ e g k) (q : ∀ a b c d, ∀ f ∈ S, ∀ h ∈ S, f ≠ 0 → h ≠ 0 → (∀ᶠ e in 𝓔, f * v e b * (v e c * σ e h) = h * v e d * (v e a * σ e f)) → a = b ∨ a = c) :
    ∃ B ≠ 0, (∀ g, B * (D' • M g).map constantCoeff = (D • M' g).map constantCoeff * B) ∧ ∃ a b, ι' a = ι b ∧
      ∀ j k, (P'.map constantCoeff * B) a j * constantCoeff (P b k) = (P'.map constantCoeff * B) a k * constantCoeff (P b j) := by
  have N := noTraceOrthogonalMatrix_smul n l'.d.2
  obtain ⟨B, b0, bS, b⟩ := t9_ex S N (noTraceOrthogonalMatrix_smul n' l.d.2) (mul_mem l.d.1 l'.d.1) (fun g i j => mul_mem l'.d.1 ((l.m g).1 i j)) (fun g i j => mul_mem l.d.1 ((l'.m g).1 i j))
    (fun g k => by simp only [smul_mul_assoc, mul_smul_comm, (l.m g).2, smul_smul]; ring_nf) (fun g k => by simp only [smul_mul_assoc, mul_smul_comm, (l'.m g).2, smul_smul]; ring_nf)
    fun g => by simpa [mul_comm] using t g
  have mm : ∀ {A B : Matrix I I C⟦X⟧}, (∀ i j, A i j ∈ S) → (∀ i j, B i j ∈ S) → ∀ i j, (A * B) i j ∈ S := fun u w i j => sum_mem fun k _ => mul_mem (u i k) (w k j)
  have h1 := mm (mm l'.p.1 bS) (t9_adj S l.p.1)
  have h2 : (P' * B * P.adjugate).det ≠ 0 := by
    rw [det_mul, det_mul, det_adjugate]
    exact mul_ne_zero (mul_ne_zero l'.p.2.1 ((intertwiner_det_ne_zero_and_proportional N b b).1 b0)) (pow_ne_zero _ l.p.2.1)
  have h3 : P' * B * P.adjugate * P = P.det • (P' * B) := by rw [mul_assoc, adjugate_mul, mul_smul_comm, mul_one]
  generalize P' * B * P.adjugate = H at h1 h2 h3
  have h4 : ∀ᶠ e in 𝓔, ∀ a b c d, H a b * v e (ι b) * (v e (ι' c) * σ e (H c d)) = H c d * v e (ι d) * (v e (ι' a) * σ e (H a b)) := by
    filter_upwards [l.t, l'.t, k] with e ⟨m, c, c0, m1, m2⟩ ⟨m', c', c0', m1', m2'⟩ k
    choose k hk using k
    have ms : ∀ (f : C⟦X⟧) (A : Matrix I I C⟦X⟧), (f • A).map (σ e) = σ e f • A.map (σ e) := fun f A => by ext1; simp
    obtain ⟨α, β, n, w⟩ := (intertwiner_det_ne_zero_and_proportional (B := B * m) (B' := m' * B.map (σ e)) (a' := fun g => (σ e D * σ e D') • D • M' (k g)) (noTraceOrthogonalMatrix_smul (t9_eq N (σ e)) (mul_ne_zero l.d.2 l'.d.2)) (fun g => by
      rw [smul_mul_assoc, ← mul_assoc, ← b, ms]
      have := congrArg ((D' * σ e D') • B * ·) (m1 g _ (hk g))
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc] at this ⊢
      convert this using 2 <;> ring) fun g => by
      rw [mul_smul_comm, mul_assoc, ← Matrix.map_mul, b, Matrix.map_mul, ms]
      have := congrArg (fun y => (D * σ e D) • y * B.map (σ e)) (m1' g _ (hk g))
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc] at this ⊢
      convert this using 2 <;> ring).2
    have d : (P.map (σ e)).det = σ e P.det := ((σ e).map_det P).symm
    have d0 : σ e P.det ≠ 0 := (map_ne_zero_iff _ (σ e).injective).2 l.p.2.1
    have y : (α * (c * σ e P.det)) • (H * diagonal (v e ∘ ι)) * P.map (σ e) = (β * (c' * P.det)) • (diagonal (v e ∘ ι') * H.map (σ e)) * P.map (σ e) := by
      have u : c • (H * diagonal (v e ∘ ι) * P.map (σ e)) = P.det • (P' * (B * m)) := by rw [mul_assoc, ← mul_smul_comm, ← m2, ← mul_assoc, h3, smul_mul_assoc, mul_assoc]
      have u' : c' • (diagonal (v e ∘ ι') * H.map (σ e) * P.map (σ e)) = σ e P.det • (P' * (m' * B.map (σ e))) := by
        rw [mul_assoc, ← Matrix.map_mul, h3, ms, ← mul_assoc P', m2', Matrix.map_mul, mul_smul_comm, smul_comm, smul_mul_assoc, mul_assoc]
      have w' : α • (P' * (B * m)) = β • (P' * (m' * B.map (σ e))) := by rw [← mul_smul_comm, w, mul_smul_comm]
      rw [smul_mul_assoc, smul_mul_assoc]
      ext1 i j
      replace u := congrFun (congrFun u i) j
      replace u' := congrFun (congrFun u' i) j
      replace w' := congrFun (congrFun w' i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at u u' w' ⊢
      linear_combination (α * σ e P.det) * u - (β * P.det) * u' + (P.det * σ e P.det) * w'
    replace y := congrArg (· * (P.map (σ e)).adjugate) y
    simp only [mul_assoc _ (P.map (σ e)), mul_adjugate, mul_smul_comm, mul_one, d] at y
    replace y := fun a b => congrFun (congrFun (smul_right_injective _ d0 y) a) b
    simp only [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, map_apply, Function.comp_apply] at y
    intro a b c₁ d₁
    rcases n with n | n
    · exact mul_left_cancel₀ (mul_ne_zero n (mul_ne_zero c0 d0)) (by linear_combination (v e (ι' c₁) * σ e (H c₁ d₁)) * y a b - (v e (ι' a) * σ e (H a b)) * y c₁ d₁)
    · exact mul_left_cancel₀ (mul_ne_zero n (mul_ne_zero c0' l.p.2.1)) (by linear_combination (H c₁ d₁ * v e (ι d₁)) * y a b - (H a b * v e (ι b)) * y c₁ d₁)
  have h5 : ∀ a, ∃ b, H a b ≠ 0 := fun a => not_forall.1 (mt (det_eq_zero_of_row_eq_zero a) h2)
  obtain ⟨a, c, ac⟩ := exists_pair_ne I
  obtain ⟨d, cd⟩ := h5 c
  have h6 : ∀ b, H a b ≠ 0 → ι' a = ι b := fun b o => (q _ _ _ _ _ (h1 a b) _ (h1 c d) o cd (h4.mono fun e y => y a b c d)).resolve_right (l'.p.2.2.ne ac)
  obtain ⟨u, w⟩ := h5 a
  obtain ⟨z, B, rfl, b1⟩ := t9_X b0
  have z0 : (X : C⟦X⟧) ^ z ≠ 0 := pow_ne_zero _ X_ne_zero
  refine ⟨_, b1, fun g => ?_, a, u, h6 u w, fun j k => ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, smul_right_injective _ z0 ((smul_mul_assoc _ _ _).symm.trans ((b g).trans (mul_smul_comm _ _ _)))]
  · have y : ∀ j, H a u * P u j = P.det * (X ^ z * (P' * B) a j) := fun j => by
      have := congrFun (congrFun h3 a) j
      rwa [mul_smul_comm, mul_apply, Finset.sum_eq_single u (fun b _ o => by rw [not_not.1 (mt (fun y => l.p.2.2 ((h6 b y).symm.trans (h6 u w))) o), zero_mul]) (by simp)] at this
    rw [← Matrix.map_mul, map_apply, map_apply, ← map_mul, ← map_mul]
    exact congrArg _ (mul_left_cancel₀ (mul_ne_zero l.p.2.1 z0) (by linear_combination P u j * y k - P u k * y j))
end ProPGrothendieck.HyperbolicCurves
