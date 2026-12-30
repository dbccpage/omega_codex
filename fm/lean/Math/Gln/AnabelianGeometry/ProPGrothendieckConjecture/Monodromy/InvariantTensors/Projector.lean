import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.AlgebraOrCommutant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.Part01

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix Finset Module
open scoped Matrix.Module
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m]
theorem fr_le {k O L : Type} [Field k] [CommRing O] [Field L] {ε : O →+* k} (e : Function.Surjective ε) {ψ : O →+* L} (i : Function.Injective ψ) (ι : K →+* L) {f₀ : Matrix m m k →ₗ[k] Matrix m m k} {f : Matrix m m K →ₗ[K] Matrix m m K} {c : k} {μ : L}
    (v : m × m → Matrix m m O) (h : ∀ s, f₀ (single s.1 s.2 1) = c • (v s).map ε ∧ (v s).map ψ = μ • (f (single s.1 s.2 1)).map ι) : finrank k (LinearMap.range f₀) ≤ finrank K (LinearMap.range f) := by
  classical
  obtain ⟨S, a, j, s, l⟩ := exists_linearIndependent' k fun s => (v s).map ε
  have := Finite.of_injective a j
  have := Fintype.ofFinite S
  refine (Submodule.finrank_mono ?_).trans ((finrank_span_eq_card l).trans_le (LinearIndependent.fintype_card_le_finrank (b := fun x => ⟨_, single (a x).1 (a x).2 1, rfl⟩) (Fintype.linearIndependent_iff.2 fun w z x => ?_)))
  · rw [s, LinearMap.range_eq_map, ← (stdBasis k m m).span_eq, Submodule.map_span_le]
    rintro _ ⟨x, rfl⟩
    exact Set.mem_of_eq_of_mem ((congrArg _ (stdBasis_eq_single ..)).trans (h x).1) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))
  obtain ⟨T, t⟩ := (Fintype.linearCombination k _).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 l.fintypeLinearCombination_injective)
  choose U u using fun (y : m × m) x => e (T (single y.1 y.2 1) x)
  have d : ε ((of fun x (y : m × m) => v (a x) y.1 y.2) * of U).det = 1 := by
    rw [ε.map_det, ← det_one (n := S)]
    refine congrArg _ (Matrix.ext fun x x' => .trans ?_ (congrFun (DFunLike.congr_fun t (Pi.single x 1)) x' |>.trans (by simp [one_apply, Pi.single_apply, eq_comm])))
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, Function.comp, matrix_eq_sum_single ((v (a x)).map ε), ← sum_product', map_sum, Finset.sum_apply]
    exact (map_sum ε ..).trans (sum_congr rfl fun y _ => ((map_mul ..).trans (congrArg _ (u y x'))).trans (by rw [← mul_one ((v (a x)).map ε _ _), ← smul_eq_mul _ (1 : k), ← smul_single, map_smul]; rfl))
  refine (map_eq_zero ι).1 (congrFun (eq_zero_of_vecMul_eq_zero (v := ι ∘ w) ((ψ.map_det _).symm.trans_ne ((map_ne_zero_iff ψ i).2 fun o => one_ne_zero (d.symm.trans ((congrArg ε o).trans (map_zero ε))))) ?_) x)
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← vecMul_vecMul, show (ι ∘ w) ᵥ* Matrix.map _ ψ = 0 from funext fun y => ?_, zero_vecMul]
  refine (sum_congr rfl fun x _ => congrArg _ (congrFun₂ (h (a x)).2 y.1 y.2)).trans ?_
  simpa [Matrix.sum_apply, mul_sum, mul_left_comm] using congrArg (fun b => μ * ι (b.1 y.1 y.2)) z
def cj (g : RingAut K × GL m K) : Matrix m m K ≃+* Matrix m m K := g.1.mapMatrix.trans (MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct g.2))
theorem semilinearConj_apply (g : RingAut K × GL m K) (a) : cj g a = g.2.1 * a.map g.1 * g.2⁻¹.1 := rfl
variable [Nonempty m] {G : Set (RingAut K × GL m K)} (sm : ∀ W : Submodule K (m → K), (∀ g ∈ G, ∀ w ∈ W, g.2.1 *ᵥ (g.1 ∘ w) ∈ W) → W = ⊥ ∨ W = ⊤) {A : Subalgebra K (Matrix m m K)} (nm : ∀ g ∈ G, ∀ a, cj g a ∈ A ↔ a ∈ A)
include sm nm
theorem isSemisimpleRing_and_eq_top_of_finrank : IsSemisimpleRing A ∧ (Fintype.card m ^ 2 < 2 * finrank K A → A = ⊤) := by
  let γ (g : RingAut K × GL m K) : (m → K) ≃+ (m → K) := (AddEquiv.piCongrRight fun _ => g.1.toAddEquiv).trans ⟨⟨(g.2.1 *ᵥ ·), (g.2⁻¹.1 *ᵥ ·), fun _ => by simp, fun _ => by simp⟩, mulVec_add _⟩
  have : FaithfulSMul A (m → K) := ⟨fun h => Subtype.ext (ext_iff_mulVec.2 h)⟩
  have n : ∀ g ∈ γ '' G, ∃ e : A ≃+* A, ∀ a v, e a • g v = g (a • v) := Set.forall_mem_image.2 fun g i => ⟨⟨(cj g).toEquiv.subtypeEquiv fun a => (nm g i a).symm, fun a b => Subtype.ext (map_mul (cj g) ..), fun a b => Subtype.ext (map_add (cj g) ..)⟩, fun a v =>
    show cj g a *ᵥ g.2.1 *ᵥ (g.1 ∘ v) = g.2.1 *ᵥ (g.1 ∘ (a.1 *ᵥ v)) by rw [semilinearConj_apply, mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec]; exact congrArg _ (funext fun i => (g.1.toRingHom.map_mulVec ..).symm)⟩
  have s (W : Submodule A (m → K)) (h : ∀ g ∈ γ '' G, ∀ v ∈ W, g v ∈ W) : W = ⊥ ∨ W = ⊤ := by simpa using sm (W.restrictScalars K) fun g i => h _ ⟨g, i, rfl⟩
  refine ⟨invariantTensors_lemma1 K n s, fun l => eq_top_iff.2 fun b _ => (hf_top n s (Set.forall_mem_image.2 fun g _ => ⟨g.1, fun c v => .trans (congrArg (g.2.1 *ᵥ ·) (funext fun i => map_mul g.1 ..)) (mulVec_smul _ (g.1 c) (g.1 ∘ v))⟩) (by simpa using l) b.mulVecLin).elim fun a e => ?_⟩
  exact (ext_iff_mulVec.2 e : a.1 = b) ▸ a.2
theorem exists_invariant_projector [CharZero K] : ∃ D, IsAlgebraProjector 1 1 D ∧ (∀ g ∈ G, tn ![g.2.1, g.2⁻¹.1ᵀ, g.2.1, g.2⁻¹.1ᵀ] *ᵥ (g.1 ∘ D) = D) ∧ ∀ f ∈ [pr D, ca D], Fintype.card m ^ 2 < 2 * finrank K (LinearMap.range f) → A = ⊤ ∨ A = ⊥ := by
  have := (isSemisimpleRing_and_eq_top_of_finrank sm nm).1
  have nd (a) (i : a ∈ A) (z : ∀ b ∈ A, (a * b).trace = 0) : a = 0 := by
    obtain ⟨e, p, q⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(⟨a, i⟩ : A)})
    obtain ⟨c, w⟩ := Ideal.mem_span_singleton'.1 (q.ge (Ideal.mem_span_singleton_self e))
    obtain rfl : e = 0 := Subtype.ext (toLinAlgEquiv'.map_eq_zero_iff.1 (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero ((p.map A.val).map toLinAlgEquiv') ((trace_toLin'_eq _).trans (w ▸ (trace_mul_comm ..).trans (z _ c.2)))))
    exact congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 (q.trans Ideal.span_singleton_zero))
  let B := ((LinearMap.mul K (Matrix m m K)).compr₂ (traceLinearMap m K K)).compl₂ A.val.toLinearMap
  choose c hc using fun i j => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B ∘ₗ A.val.toLinearMap) Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun a z => Subtype.ext (nd _ a.2 fun b j => DFunLike.congr_fun z ⟨b, j⟩)) (B (single i j 1))
  obtain ⟨D, e⟩ : ∃ D, ∀ i j, pr D (single i j 1) = c i j := ⟨fun s => (c (s 3) (s 2)).1 (s 0) (s 1), fun _ _ => Matrix.ext fun _ _ => projector_single ..⟩
  have p1 : LinearMap.range (pr D) ≤ A.toSubmodule := by
    rw [LinearMap.range_eq_map, ← (stdBasis K m m).span_eq, Submodule.map_span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [stdBasis_eq_single, e]; exact (c i j).2
  have p0 (b) : pr D b ∈ A := p1 ⟨b, rfl⟩
  have p2 (b a) (i : a ∈ A) : (pr D b * a).trace = (b * a).trace := DFunLike.congr_fun (DFunLike.congr_fun ((stdBasis K m m).ext (f₁ := B ∘ₗ pr D) (f₂ := B) fun ⟨i, j⟩ => by rw [stdBasis_eq_single, LinearMap.comp_apply, e]; exact hc i j) b) ⟨a, i⟩
  have u (b x) (i : x ∈ A) (h : ∀ a ∈ A, (b * a).trace = (x * a).trace) : pr D b = x := sub_eq_zero.1 (nd _ (sub_mem (p0 b) i) fun a j => by rw [sub_mul, trace_sub, p2 _ _ j, h a j, sub_self])
  have tc (g : RingAut K × GL m K) (b) : (cj g b).trace = g.1 b.trace := by rw [semilinearConj_apply, trace_units_conj, AddMonoidHom.map_trace]
  refine ⟨D, ⟨fun i j l l' => ?_, fun b o => congrArg _ (u _ _ (o.elim (· ▸ one_mem A) fun ⟨_, _, _, _, o⟩ => o ▸ mul_mem (p0 _) (p0 _)) fun _ _ => rfl)⟩, fun g o => funext fun s => ?_, List.forall_mem_cons.2 ⟨fun l => .inl ((isSemisimpleRing_and_eq_top_of_finrank sm nm).2 (l.trans_le
    (Nat.mul_le_mul_left _ (Submodule.finrank_mono p1)))), List.forall_mem_singleton.2 fun l => .inr (eq_bot_iff.2 fun a i => ?_)⟩⟩
  · simpa [projector_single, trace_single_mul] using ((p2 (single j i 1) _ (p0 (single l' l 1))).symm.trans (trace_mul_comm ..)).trans (p2 _ _ (p0 _))
  · rw [show s = ![s 0, s 1, s 2, s 3] from funext fun i => by fin_cases i <;> rfl, ← projector_single D, ← projector_single (_ *ᵥ _), pr_tn_mulVec_eq_mul]
    obtain ⟨b, q⟩ := (cj g).surjective (single (s 3) (s 2) 1)
    rw [← q, u (cj g b) _ ((nm g o _).2 (p0 b)) ((cj g).surjective.forall.2 fun a j => by rw [← map_mul, ← map_mul, tc, tc, p2 _ _ ((nm g o _).1 j)]), semilinearConj_apply, semilinearConj_apply, mul_assoc g.2⁻¹.1, Units.inv_mul_cancel_right, Units.inv_mul_cancel_left]
    exact congrArg (fun x => (g.2.1 * x * g.2⁻¹.1) (s 0) (s 1)) (projector_map₂ g.1.toRingHom D b).symm
  have := (isSemisimpleRing_and_eq_top_of_finrank (A := .centralizer K A) sm fun g o x => (cj g).surjective.forall.trans (forall_congr' fun a => imp_congr (nm g o a) (by rw [← map_mul, ← map_mul, (cj g).injective.eq_iff]))).2 (l.trans_le (Nat.mul_le_mul_left _
    (Submodule.finrank_mono (t := (Subalgebra.centralizer K (A : Set (Matrix m m K))).toSubmodule) (by
      rintro _ ⟨x, rfl⟩ a i
      have w (b) : a * pr D b = pr D (a * b) := (u _ _ (mul_mem i (p0 b)) fun y j => by rw [mul_assoc, trace_mul_comm, mul_assoc a, trace_mul_comm a, mul_assoc, mul_assoc, p2 _ _ (mul_mem j i)]).symm
      have w1 (i j) : a * single i j 1 = ∑ l, a l i • single l j (1 : K) := by ext; simp [Matrix.sum_apply, mul_apply, single_apply, ite_and]
      have w2 (i j) : single i j 1 * a = ∑ l, a j l • single i l (1 : K) := by ext; simp [Matrix.sum_apply, mul_apply, single_apply, ite_and]
      simp only [ca, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_sum, sum_mul, Fintype.sum_prod_type, mul_assoc _ _ a, ← mul_assoc a, w, w1, w2, map_sum, map_smul, smul_mul_assoc, mul_smul_comm]
      exact sum_congr rfl fun _ _ => sum_comm))))
  exact (mem_range_scalar_iff_commute_single'.2 fun x y => (this.ge trivial a i).symm).imp fun _ e => e
end ProPGrothendieck.MonodromyTensorLemmas.K
