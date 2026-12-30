import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] {S : Set (End K M)}
theorem span_eq_top_of_irreducible_monoid [IsAlgClosed K] (h1 : 1 ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (h : ∀ W : Submodule K M, (∀ a ∈ S, ∀ v ∈ W, a v ∈ W) → W = ⊥ ∨ W = ⊤) : Submodule.span K S = ⊤ := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact eq_top_iff.2 fun a _ => by rw [Subsingleton.elim a 0]; exact zero_mem _
  let N : Submonoid (End K M) := ⟨⟨S, fun {a b} x y => hm a x b y⟩, h1⟩
  have e : Subalgebra.toSubmodule (Algebra.adjoin K S) = Submodule.span K S := by
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun T : Submonoid (End K M) => Submodule.span K (T : Set (End K M))) (Submonoid.closure_eq N)
  set R := Algebra.adjoin K S
  have : IsSimpleModule R M := by
    refine { eq_bot_or_eq_top := fun W => ?_ }
    rcases h (W.restrictScalars K) fun a ha v hv => W.smul_mem (⟨a, Algebra.subset_adjoin ha⟩ : R) hv with x | x
    · exact .inl ((Submodule.restrictScalars_eq_bot_iff _ _ _).1 x)
    · exact .inr ((Submodule.restrictScalars_eq_top_iff _ _ _).1 x)
  refine eq_top_iff.2 fun a _ => e ▸ ?_
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := M)
  obtain ⟨r, hr⟩ := jacobson_density (R := R) (M := M) ⟨a.toAddHom, fun f v => by
    obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := R) (V := M) K).2 f
    simp⟩ s
  have : a = r.1 := LinearMap.ext_on hs fun v hv => hr v hv
  exact this ▸ r.2
omit [FiniteDimensional K M] in
theorem irreducible_of_span_end_eq_top (hS : Submodule.span K S = ⊤) (W : Submodule K M) (h : ∀ a ∈ S, ∀ v ∈ W, a v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun h0 => eq_top_iff.2 fun w _ => ?_
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have k : ∀ a : End K M, a v ∈ W := fun a =>
    (Submodule.span_le (p := W.comap (LinearMap.applyₗ v))).2 (fun b hb => h b hb v hv) (hS.ge trivial)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K h0
  simpa [hf] using k (f.smulRight w)
theorem eq_zero_of_trace_mul_eq_zero {a : End K M} (h : ∀ b, LinearMap.trace K M (b * a) = 0) : a = 0 := by
  refine LinearMap.ext fun v => (Module.forall_dual_apply_eq_zero_iff K _).1 fun f => ?_
  have := h (f.smulRight v)
  rwa [show f.smulRight v * a = (f ∘ₗ a).smulRight v from rfl, LinearMap.trace_smulRight] at this
theorem span_top_iff_trace_gram_det_ne_zero {r : ℕ} (hr : finrank K M = r) : Submodule.span K S = ⊤ ↔
    ∃ a : Fin (r ^ 2) → End K M, (∀ i, a i ∈ S) ∧ (of fun i j => LinearMap.trace K M (a j * a i)).det ≠ 0 := by
  have d : finrank K (End K M) = r ^ 2 := by rw [finrank_linearMap, hr, sq]
  have v : ∀ (a : Fin (r ^ 2) → End K M) (c : Fin (r ^ 2) → K) j, (c ᵥ* of fun i j => LinearMap.trace K M (a j * a i)) j =
      LinearMap.trace K M (a j * ∑ i, c i • a i) := fun a c j => by simp [vecMul, dotProduct, Finset.mul_sum]
  constructor
  · intro hS
    obtain ⟨a, ha, hs, hl⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
    have e : finrank K (Submodule.span K S) = r ^ 2 := by rw [hS, finrank_top, d]
    generalize finrank K (Submodule.span K S) = n at a ha hs hl e
    subst e
    refine ⟨a, ha, fun h0 => ?_⟩
    obtain ⟨c, c0, hc⟩ := exists_vecMul_eq_zero_iff.2 h0
    refine c0 (funext (Fintype.linearIndependent_iff.1 hl c (eq_zero_of_trace_mul_eq_zero fun b => ?_)))
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.trace K M ∘ₗ LinearMap.mulRight K (∑ i, c i • a i)))).2 ?_ ((hs.trans hS).ge (Submodule.mem_top (x := b)))
    rintro _ ⟨j, rfl⟩
    exact (v a c j).symm.trans (congrFun hc j)
  · rintro ⟨a, ha, h0⟩
    have hl : LinearIndependent K a := Fintype.linearIndependent_iff.2 fun c hc => by
      by_contra c0
      exact h0 (exists_vecMul_eq_zero_iff.1 ⟨c, fun e => c0 (congrFun e), funext fun j => by rw [v, hc]; simp⟩)
    refine eq_top_iff.2 ((hl.span_eq_top_of_card_eq_finrank' (by rw [d, Fintype.card_fin])).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ha i
end ProPGrothendieck.IR
