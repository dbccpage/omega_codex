import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix Submodule
open scoped Pointwise
section
variable {R L : Type} [CommRing R] [Field L] {r : ℕ} (e : R →+* L) (A B : Submodule R (Matrix (Fin r) (Fin r) R))
def traceFormKernel : Submodule R (Matrix (Fin r) (Fin r) R) := A ⊓ ⨅ b ∈ A, LinearMap.ker (traceLinearMap (Fin r) R R ∘ₗ LinearMap.mulRight R b)
theorem mem_traceFormKernel {a} : a ∈ traceFormKernel A ↔ a ∈ A ∧ ∀ b ∈ A, (a * b).trace = 0 := by simp [traceFormKernel]
def matrixSpanBaseChange : Submodule L (Matrix (Fin r) (Fin r) L) := span L (e.mapMatrix '' A)
theorem mapMatrix_smul_eq_map_smul₂ (c : R) (a : Matrix (Fin r) (Fin r) R) : e.mapMatrix (c • a) = e c • e.mapMatrix a := by ext; simp
theorem trace_mapMatrix_mul_mapMatrix (a b : Matrix (Fin r) (Fin r) R) : (e.mapMatrix a * e.mapMatrix b).trace = e (a * b).trace := by rw [← map_mul]; exact (AddMonoidHom.map_trace e _).symm
theorem matrixSpanBaseChange_span (S : Set (Matrix (Fin r) (Fin r) R)) : matrixSpanBaseChange e (span R S) = span L (e.mapMatrix '' S) := by
  refine le_antisymm (span_le.2 ?_) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨a, m, rfl⟩
  induction m using span_induction with
  | mem a m => exact subset_span ⟨a, m, rfl⟩
  | zero => simp
  | add a b _ _ h k => rw [map_add]; exact add_mem h k
  | smul c a _ h => rw [mapMatrix_smul_eq_map_smul₂]; exact smul_mem _ _ h
theorem matrixSpanBaseChange_mul : matrixSpanBaseChange e (A * B) = matrixSpanBaseChange e A * matrixSpanBaseChange e B := by
  rw [matrixSpanBaseChange, matrixSpanBaseChange, matrixSpanBaseChange, span_mul_span, ← Set.image_mul, ← matrixSpanBaseChange_span e (SetLike.coe A * SetLike.coe B), ← span_mul_span, span_eq, span_eq, matrixSpanBaseChange]
theorem matrixSpanBaseChange_pow (n : ℕ) : matrixSpanBaseChange e (A ^ n) = matrixSpanBaseChange e A ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_eq_span, matrixSpanBaseChange_span, Set.image_singleton, map_one, one_eq_span]
  | succ n h => rw [pow_succ, matrixSpanBaseChange_mul, h, pow_succ]
theorem matrixSpanBaseChange_top : matrixSpanBaseChange e (⊤ : Submodule R (Matrix (Fin r) (Fin r) R)) = ⊤ := eq_top_iff.2 fun a _ => by
  rw [matrix_eq_sum_single a]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [show single i j (a i j) = a i j • e.mapMatrix (single i j 1) by simp]
  exact smul_mem _ _ (subset_span ⟨_, trivial, rfl⟩)
theorem linearIndependent_of_trace_dual₂ [IsDomain R] {k : ℕ} {u w : Fin k → Matrix (Fin r) (Fin r) R} {d : R} (d0 : d ≠ 0) (h : ∀ i j, (u i * w j).trace = if i = j then d else 0) : LinearIndependent R u :=
  Fintype.linearIndependent_iff.2 fun c z j => by simpa [Finset.sum_mul, trace_sum, h, d0] using congrArg (fun x => (x * w j).trace) z
theorem exists_maximal_trace_dual_system [IsDomain R] : ∃ (k : ℕ) (u w : Fin k → Matrix (Fin r) (Fin r) R) (d : R), (d ≠ 0 ∧ (∀ i, u i ∈ A ∧ w i ∈ B) ∧ ∀ i j, (u i * w j).trace = if i = j then d else 0) ∧
    ∀ a ∈ A, ∀ b ∈ B, ((d • a - ∑ i, (a * w i).trace • u i) * b).trace = 0 := by
  by_contra! h
  have k (k : ℕ) : ∃ (u w : Fin k → Matrix (Fin r) (Fin r) R) (d : R), d ≠ 0 ∧ (∀ i, u i ∈ A ∧ w i ∈ B) ∧ ∀ i j, (u i * w j).trace = if i = j then d else 0 := by
    induction k with
    | zero => exact ⟨0, 0, 1, one_ne_zero, by simp⟩
    | succ k ih =>
      obtain ⟨u, w, d, q⟩ := ih
      obtain ⟨a, ma, b, mb, n⟩ := h k u w d q
      obtain ⟨d0, m, t⟩ := q
      have ms := sub_mem (A.smul_mem d ma) (sum_mem fun i (_ : i ∈ Finset.univ) => A.smul_mem (a * w i).trace (m i).1)
      have z j : ((d • a - ∑ i, (a * w i).trace • u i) * w j).trace = 0 := by simp [sub_mul, Finset.sum_mul, trace_sum, t, mul_comm]
      generalize d • a - ∑ i, (a * w i).trace • u i = s at n ms z
      refine ⟨Fin.cons s u, Fin.cons (d • b - ∑ j, (u j * b).trace • w j) fun j => (s * b).trace • w j, d * (s * b).trace, mul_ne_zero d0 n,
        Fin.cases ⟨ms, sub_mem (B.smul_mem d mb) (sum_mem fun i _ => B.smul_mem _ (m i).2)⟩ fun i => ⟨(m i).1, B.smul_mem _ (m i).2⟩, fun i j => ?_⟩
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [mul_sub, Finset.mul_sum, trace_sum, t, z, mul_comm, (Fin.succ_ne_zero _).symm]
  obtain ⟨u, w, d, d0, -, t⟩ := k (Module.finrank R (Matrix (Fin r) (Fin r) R) + 1)
  simpa using (linearIndependent_of_trace_dual₂ d0 t).fintype_card_le_finrank
theorem exists_generic_finrank_matrixSpanBaseChange [IsDomain R] : ∃ d ≠ 0, ∃ m, ∀ (L : Type) [Field L] (e : R →+* L), e d ≠ 0 → Module.finrank L (matrixSpanBaseChange e A) = m := by
  obtain ⟨k, u, w, d, ⟨d0, m, t⟩, h⟩ := exists_maximal_trace_dual_system A ⊤
  refine ⟨d, d0, k, fun L _ e n => ?_⟩
  have := finrank_span_eq_card (linearIndependent_of_trace_dual₂ (u := fun i => e.mapMatrix (u i)) (w := fun i => e.mapMatrix (w i)) n fun i j => by rw [trace_mapMatrix_mul_mapMatrix, t, apply_ite e, map_zero])
  rwa [Fintype.card_fin, show span L _ = matrixSpanBaseChange e A from le_antisymm (span_mono (Set.range_subset_iff.2 fun i => ⟨_, (m i).1, rfl⟩)) (span_le.2 ?_)] at this
  rintro _ ⟨a, ma, rfl⟩
  have := sub_eq_zero.1 (ext_iff_trace_mul_right.2 fun b => (h a ma b trivial).trans (by simp))
  rw [SetLike.mem_coe, ← smul_mem_iff _ n, ← mapMatrix_smul_eq_map_smul₂, this, map_sum]
  exact sum_mem fun i _ => mapMatrix_smul_eq_map_smul₂ e _ _ ▸ smul_mem _ _ (subset_span ⟨i, rfl⟩)
theorem matrixSpanBaseChange_traceFormKernel_le : matrixSpanBaseChange e (traceFormKernel A) ≤ traceFormKernel (matrixSpanBaseChange e A) := span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  obtain ⟨m, z⟩ := (mem_traceFormKernel A).1 m
  refine (mem_traceFormKernel _).2 ⟨subset_span ⟨a, m, rfl⟩, fun b k => (span_le (p := LinearMap.ker (traceLinearMap (Fin r) L L ∘ₗ LinearMap.mulLeft L _))).2 ?_ k⟩
  rintro _ ⟨b, k, rfl⟩
  exact (trace_mapMatrix_mul_mapMatrix e a b).trans (by rw [z b k, map_zero]))
theorem traceFormKernel_baseChange_generic [IsDomain R] : ∃ d ≠ 0, ∀ (L : Type) [Field L] (e : R →+* L), e d ≠ 0 → traceFormKernel (matrixSpanBaseChange e A) = matrixSpanBaseChange e (traceFormKernel A) := by
  obtain ⟨k, u, w, d, ⟨d0, m, -⟩, h⟩ := exists_maximal_trace_dual_system A A
  refine ⟨d, d0, fun L _ e n => le_antisymm (fun a q => ?_) (matrixSpanBaseChange_traceFormKernel_le e A)⟩
  rw [mem_traceFormKernel] at q
  obtain ⟨q, z⟩ := q
  have : e d • a - ∑ i, (a * e.mapMatrix (w i)).trace • e.mapMatrix (u i) ∈ matrixSpanBaseChange e (traceFormKernel A) := by
    clear z
    induction q using span_induction with
    | mem a q =>
      obtain ⟨a, q, rfl⟩ := q
      simp only [trace_mapMatrix_mul_mapMatrix, ← mapMatrix_smul_eq_map_smul₂, ← map_sum, ← map_sub]
      exact subset_span ⟨_, (mem_traceFormKernel A).2 ⟨sub_mem (A.smul_mem d q) (sum_mem fun i _ => A.smul_mem _ (m i).1), h a q⟩, rfl⟩
    | zero => simp
    | add a b _ _ h k => simpa only [add_mul, trace_add, add_smul, smul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_mem h k
    | smul c a _ h => simpa only [smul_mul_assoc, trace_smul, smul_sub, Finset.smul_sum, smul_smul, smul_eq_mul, mul_comm (e d)] using smul_mem _ c h
  rwa [Finset.sum_eq_zero fun i _ => by rw [z _ (subset_span ⟨_, (m i).2, rfl⟩), zero_smul], sub_zero, smul_mem_iff _ n] at this
variable [CharZero L]
theorem isNilpotent_of_trace_pow_mul_eq_zero {x : Matrix (Fin r) (Fin r) L} (h : ∀ n, (x ^ n * x).trace = 0) : IsNilpotent x :=
  (IsNilpotent.map_iff (f := toLinAlgEquiv' (R := L) (n := Fin r)) toLinAlgEquiv'.injective).1 (isNilpotent_of_trace_pow_succ_eq_zero fun n => by rw [← map_pow]; exact (trace_toLin'_eq _).trans (h n))
theorem exists_pow_eq_bot_of_trace_zero {I : Submodule L (Matrix (Fin r) (Fin r) L)} (mu : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I) (tr : ∀ a ∈ I, a.trace = 0) : ∃ n, I ^ n = ⊥ := by
  let B := Algebra.adjoin L (I : Set (Matrix (Fin r) (Fin r) L))
  have : IsArtinianRing B := IsArtinianRing.of_finite L _
  have l b (m : b ∈ B) : ∀ a ∈ I, b * a ∈ I := by
    induction m using Algebra.adjoin_induction with
    | mem b m => exact mu b m
    | algebraMap c => exact fun a m => Algebra.smul_def c a ▸ I.smul_mem c m
    | add b c _ _ h k => exact fun a m => add_mul b c a ▸ add_mem (h a m) (k a m)
    | mul b c _ _ h k => exact fun a m => mul_assoc b c a ▸ h _ (k a m)
  have j (x : B) (m : x.1 ∈ I) : x ∈ Ideal.jacobson (⊥ : Ideal B) := Ideal.mem_jacobson_iff.2 fun y => by
    obtain ⟨z, h⟩ := ((IsNilpotent.map_iff (f := B.val) (r := y * x) Subtype.val_injective).1 (isNilpotent_of_trace_pow_mul_eq_zero (x := (y * x).1) fun n => tr _ (l _ (pow_mem (y * x).2 n) _ (l _ y.2 _ m)))).isUnit_add_one.exists_left_inv
    exact ⟨z, by rw [mul_assoc, ← mul_add_one, h, sub_self]; exact zero_mem _⟩
  obtain ⟨n, h⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
  have k n : I ^ n ≤ ((Ideal.jacobson (⊥ : Ideal B) ^ n).restrictScalars L).map B.val.toLinearMap := by
    induction n with
    | zero => exact one_le.2 ⟨1, (Submodule.pow_zero (Ideal.jacobson (⊥ : Ideal B))).ge (Ideal.one_eq_top.ge trivial), rfl⟩
    | succ n ih =>
      refine (pow_succ I n).trans_le (mul_le.2 fun a m b q => ?_)
      obtain ⟨a, m', rfl⟩ := ih m
      exact ⟨a * ⟨b, Algebra.subset_adjoin q⟩, Ideal.mul_mem_mul m' (j _ q), rfl⟩
  exact ⟨n, le_bot_iff.1 ((k n).trans_eq (by simp [h]))⟩
theorem span_nilpotent_eq_traceFormKernel {Γ : Type} [Group Γ] (ρ : Γ →* Matrix (Fin r) (Fin r) L) (h : ∀ g ∈ commutator Γ, IsNilpotent (ρ g - 1)) {A} (hA : A = span L (Set.range ρ)) : span L {a ∈ A | IsNilpotent a} = traceFormKernel A ∧ ∃ n, traceFormKernel A ^ n = ⊥ := by
  have o : 1 ∈ A := hA ▸ subset_span ⟨1, map_one ρ⟩
  have mA : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A := mul_le.1 (by
    rw [hA, span_mul_span]
    exact span_mono (by rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩; exact ⟨_, map_mul ρ a b⟩))
  have pA a (m : a ∈ A) n : a ^ n ∈ A := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => exact pow_succ a n ▸ mA _ ih _ m
  have nz {x : Matrix (Fin r) (Fin r) L} (h : IsNilpotent x) := (isNilpotent_trace_of_isNilpotent h).eq_zero
  have j k (m : k ∈ commutator Γ) : ρ k - 1 ∈ span L ((ρ · - 1) '' (commutator Γ : Set Γ)) := subset_span ⟨k, m, rfl⟩
  obtain ⟨n, hn⟩ := exists_pow_eq_bot_of_trace_zero (I := span L ((ρ · - 1) '' (commutator Γ : Set Γ))) (mul_le.1 (by
    rw [span_mul_span, span_le]
    rintro _ ⟨_, ⟨a, u, rfl⟩, _, ⟨b, w, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (j _ (mul_mem u w)) (j a u)) (j b w)
    rwa [map_mul, show ρ a * ρ b - 1 - (ρ a - 1) - (ρ b - 1) = (ρ a - 1) * (ρ b - 1) by noncomm_ring] at this)) fun a m =>
    (span_le (p := LinearMap.ker (traceLinearMap (Fin r) L L))).2 (by rintro _ ⟨a, u, rfl⟩; exact nz (h a u)) m
  have cm k (m : k ∈ commutator Γ) g : ((ρ k - 1) * ρ g).trace = 0 := by
    have n : ((ρ k - 1) * ρ g) ^ n * ρ (g ^ n)⁻¹ ∈ span L ((ρ · - 1) '' (commutator Γ : Set Γ)) ^ n := by
      clear hn
      induction n with
      | zero => rw [pow_zero, pow_zero, pow_zero, inv_one, map_one, mul_one]; exact one_le.1 le_rfl
      | succ n ih =>
        rw [show _ * ρ (g ^ (n + 1))⁻¹ = ((ρ k - 1) * ρ g) ^ n * ρ (g ^ n)⁻¹ * (ρ (g ^ n * k * (g ^ n)⁻¹) - 1) by
          simp only [pow_succ, mul_assoc, sub_mul, mul_sub, ← map_mul, one_mul, mul_one, _root_.mul_inv_rev, mul_inv_cancel_left, inv_mul_cancel_left], pow_succ]
        exact mul_mem_mul ih (j _ (Subgroup.Normal.conj_mem inferInstance k m (g ^ n)))
    rw [hn, mem_bot, (Group.isUnit _ |>.map ρ).mul_left_eq_zero] at n
    exact nz ⟨_, n⟩
  have s a (ma : a ∈ A) b (mb : b ∈ A) c (mc : c ∈ A) : (a * (b * c)).trace = (b * (a * c)).trace := by
    subst hA
    induction ma using span_induction with
    | mem a ma => induction mb using span_induction with
      | mem b mb => induction mc using span_induction with
        | mem c mc =>
          obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, g, rfl⟩ := ma, mb, mc
          have := cm _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)) (b * (a * g))
          rwa [sub_mul, ← map_mul, commutatorElement_def, show a * b * a⁻¹ * b⁻¹ * (b * (a * g)) = a * (b * g) by group, one_mul, trace_sub, sub_eq_zero, map_mul, map_mul, map_mul, map_mul] at this
        | _ => simp_all [mul_add]
      | _ => simp_all [mul_add, add_mul]
    | _ => simp_all [mul_add, add_mul]
  have N a (m : a ∈ traceFormKernel A) : IsNilpotent a := isNilpotent_of_trace_pow_mul_eq_zero fun n => (trace_mul_comm _ _).trans (((mem_traceFormKernel A).1 m).2 _ (pA a m.1 n))
  refine ⟨le_antisymm (span_le.2 fun a ⟨m, k, z⟩ => (mem_traceFormKernel A).2 ⟨m, fun b q => nz (.of_pow (N ((a * b) ^ k) ((mem_traceFormKernel A).2 ⟨pA _ (mA a m b q) k, fun c mc => ?_⟩)))⟩) fun a m => subset_span ⟨m.1, N a m⟩,
    exists_pow_eq_bot_of_trace_zero (fun a m b q => (mem_traceFormKernel A).2 ⟨mA a m.1 b q.1, fun c k => mul_assoc a b c ▸ ((mem_traceFormKernel A).1 m).2 _ (mA b q.1 c k)⟩) fun a m => nz (N a m)⟩
  have : ((a * b) ^ k * c).trace = (b ^ k * (c * a ^ k)).trace := by
    clear z
    induction k generalizing c with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, ih _ (mA _ (mA a m b q) c mc), mul_assoc, mul_assoc, s _ (pA b q k) a m _ (mA b q _ (mA c mc _ (pA a m k))), trace_mul_comm]; simp only [pow_succ, mul_assoc]
  simpa [z] using this
end
theorem secondAuxiliaryStatement_holds : GG := by
  intro R Γ _ _ _ _ r ρ h
  have k (L : Type) [Field L] (e : R →+* L) : span L (Set.range fun g => (ρ g).map e) = matrixSpanBaseChange e (span R (Set.range ρ)) := by rw [matrixSpanBaseChange_span, ← Set.range_comp]; rfl
  have q (L : Type) [Field L] (e : R →+* L) := have := (e.comp (algebraMap ℚ R)).charZero_iff (RingHom.injective _) |>.1 inferInstance
    span_nilpotent_eq_traceFormKernel (e.mapMatrix.toMonoidHom.comp ρ) (fun g m => by have := (h g m).map e.mapMatrix; rwa [map_sub, map_one] at this) (k L e).symm
  generalize span R (Set.range ρ) = A at k q
  obtain ⟨n, hn⟩ := (q _ (algebraMap R (FractionRing R))).2
  have z : traceFormKernel A ^ n = ⊥ := eq_bot_iff.2 fun a m => by
    have := (pow_le_pow_left' (matrixSpanBaseChange_traceFormKernel_le _ A) n).trans_eq hn ((matrixSpanBaseChange_pow _ _ n).le (subset_span (Set.mem_image_of_mem _ m)))
    exact Matrix.ext fun i j => (map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))).1 (congrFun₂ this i j)
  obtain ⟨d₁, n₁, m₁, h₁⟩ := exists_generic_finrank_matrixSpanBaseChange A
  obtain ⟨d₂, n₂, m₂, h₂⟩ := exists_generic_finrank_matrixSpanBaseChange (traceFormKernel A)
  obtain ⟨d₃, n₃, h₃⟩ := traceFormKernel_baseChange_generic A
  choose d n₀ m h₀ using fun i => exists_generic_finrank_matrixSpanBaseChange (traceFormKernel A ^ i * ⊤)
  refine ⟨d₁ * (d₂ * (d₃ * ∏ i ∈ Finset.range (n + 1), d i)), by simp [n₁, n₂, n₃, n₀, Finset.prod_eq_zero_iff], (m₁, m₂, fun i => m (min i n)), fun L _ e u => ?_⟩
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at u
  unfold dm
  dsimp only
  rw [k, (q L e).1, h₃ L e u.2.2.1, h₁ L e u.1, h₂ L e u.2.1]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  rw [← h₀ _ L e (u.2.2.2 _ (by simp)), ← matrixSpanBaseChange_top e, ← matrixSpanBaseChange_pow, ← matrixSpanBaseChange_mul, show traceFormKernel A ^ i = traceFormKernel A ^ min i n from ?_]
  rcases le_total i n with l | l
  · rw [min_eq_left l]
  · rw [min_eq_right l, z]; exact pow_eq_zero_of_le l z
theorem traceFormKernel_statement : GG := secondAuxiliaryStatement_holds
end ProPGrothendieck.VirtuallySolubleAction
