import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck IntermediateField

section
variable {k k' K U B : Type} [Field k] [Field k'] [Field K] [Algebra k K] [Field U] [Algebra k' U]

def constantCombination (J : K →+* U) (β : B → k') : (B →₀ K) →+ U :=
  Finsupp.liftAddHom fun b => (AddMonoidHom.mulLeft (algebraMap k' U (β b))).comp J.toAddMonoidHom

theorem constantCombination_single (J : K →+* U) (β : B → k') (b : B) (z : K) :
    constantCombination J β (Finsupp.single b z) = algebraMap k' U (β b) * J z := by
  simp [constantCombination]

theorem constantCombination_sum (J : K →+* U) (β : B → k') (f : B →₀ K) :
    constantCombination J β f = ∑ b ∈ f.support, algebraMap k' U (β b) * J (f b) := by
  simp [constantCombination, Finsupp.liftAddHom_apply, Finsupp.sum]

theorem constantCombination_smul (J : K →+* U) (β : B → k') (z : K) (f : B →₀ K) :
    constantCombination J β (z • f) = J z * constantCombination J β f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [smul_add, mul_add, hf, hg]
  | single b y => rw [Finsupp.smul_single, constantCombination_single, constantCombination_single, smul_eq_mul, map_mul]; ring

theorem constantCombination_map (J : K →+* U) (β : B → k') (σ : K →+* K) (τ : U →+* U)
    (h1 : ∀ c, τ (algebraMap k' U c) = algebraMap k' U c) (h2 : ∀ z, J (σ z) = τ (J z)) (f : B →₀ K) :
    constantCombination J β (f.mapRange σ σ.map_zero) = τ (constantCombination J β f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapRange_add σ.map_add, map_add, map_add, map_add, hf, hg]
  | single b y => rw [Finsupp.mapRange_single, constantCombination_single, constantCombination_single, map_mul, h1, h2]

theorem constantCombination_cst {ι : k →+* k'} {J : K →+* U} (hc : ∀ c, J (algebraMap k K c) = algebraMap k' U (ι c))
    (β : B → k') (e : B →₀ k) :
    constantCombination J β (e.mapRange (algebraMap k K) (map_zero _)) = algebraMap k' U (e.sum fun b x => ι x * β b) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hf, hg, Finsupp.sum_add_index' (by simp) (by simp [add_mul]), map_add]
  | single b y =>
    rw [Finsupp.mapRange_single, constantCombination_single, Finsupp.sum_single_index (by simp), hc, map_mul, mul_comm]

theorem exists_constantCombination_coords_mem_of_mem_adjoin {ι : k →+* k'} {J : K →+* U} (H : Cx ι J) : ∃ (B : Type) (β : B → k'),
    Function.Injective (constantCombination J β) ∧ ∀ (E : IntermediateField k K) (u : U), u ∈ Algebra.adjoin k' (J '' E) →
      ∃ f : B →₀ K, (∀ b, f b ∈ E) ∧ constantCombination J β f = u := by
  classical
  letI : Algebra k k' := ι.toAlgebra
  let β := Module.Basis.ofVectorSpace k k'
  refine ⟨_, β, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    rw [constantCombination_sum, ← Finset.sum_coe_sort] at hf
    let s := f.support.equivFin.symm
    have hl : LinearIndependent k (fun i => β (s i).1) :=
      β.linearIndependent.comp (fun i => (s i).1) (Subtype.val_injective.comp s.injective)
    have h0 := H.ld' _ (fun i => β (s i).1) (fun i => f (s i).1)
      (fun e he => funext (Fintype.linearIndependent_iff.1 hl e he))
      ((Equiv.sum_comp s (fun b => algebraMap k' U (β b.1) * J (f b.1))).trans hf)
    ext b
    by_contra hb
    have := congrFun h0 (s.symm ⟨b, Finsupp.mem_support_iff.2 hb⟩)
    simp only [Equiv.apply_symm_apply] at this
    exact hb this
  · intro E u hu
    have hu' : u ∈ Submodule.span k' (J '' E) := by
      have : u ∈ (Algebra.adjoin k' (J '' E)).toSubmodule := hu
      rw [Algebra.adjoin_eq_span] at this
      refine Submodule.span_mono ?_ this
      exact (Submonoid.closure_le (S := E.toSubalgebra.toSubmonoid.map J)).2 (fun x hx => hx)
    have key : ∀ c : k', ∃ f : _ →₀ K, (∀ b, f b ∈ E) ∧ constantCombination J β f = c • u := by
      clear hu
      induction hu' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, hz, rfl⟩ := hx
        intro c
        refine ⟨z • (β.repr c).mapRange (algebraMap k K) (map_zero _), fun b => ?_, ?_⟩
        · simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
          exact mul_mem hz (E.algebraMap_mem _)
        · rw [constantCombination_smul, constantCombination_cst H.cst, Algebra.smul_def, mul_comm]
          congr 2
          exact β.linearCombination_repr c
      | zero => exact fun c => ⟨0, fun b => E.zero_mem, by simp⟩
      | add x y _ _ hx hy =>
        intro c
        obtain ⟨f, hf, hf'⟩ := hx c
        obtain ⟨g, hg, hg'⟩ := hy c
        exact ⟨f + g, fun b => add_mem (hf b) (hg b), by rw [map_add, hf', hg', smul_add]⟩
      | smul a x _ hx =>
        intro c
        obtain ⟨f, hf, hf'⟩ := hx (c * a)
        exact ⟨f, hf, by rw [hf', mul_smul]⟩
    simpa using key 1
end

variable (k k' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']

omit [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k'] in
theorem constantExtension_subfield : ConstantExtensionIntermediateField k k' := by
  intro ι K U _ _ _ _ J H E
  have hJ : ∀ z : E, J z.1 ∈ adjoin k' (J '' E) := fun z => subset_adjoin _ _ ⟨z.1, z.2, rfl⟩
  refine ⟨fun z => ⟨fun hz => ?_, fun hz => hJ ⟨z, hz⟩⟩,
    (J.comp E.val.toRingHom).codRestrict (adjoin k' (J '' E)) hJ, ⟨fun c => Subtype.ext (H.cst c), ?_, ?_, ?_⟩,
    fun z => rfl⟩
  · obtain ⟨B, β, hi, hr⟩ := exists_constantCombination_coords_mem_of_mem_adjoin H
    obtain ⟨u, hu, v, hv, h⟩ := mem_adjoin_iff_div.1 hz
    obtain ⟨f, hf, rfl⟩ := hr E u hu
    obtain ⟨g, hg, rfl⟩ := hr E v hv
    by_cases h0 : g = 0
    · subst h0
      rw [map_zero, div_zero, map_eq_zero] at h
      exact h ▸ E.zero_mem
    · have hv0 : constantCombination J β g ≠ 0 := fun e => h0 (hi (e.trans (map_zero _).symm))
      have hs : z • g = f := hi (by rw [constantCombination_smul, h, div_mul_cancel₀ _ hv0])
      obtain ⟨b, hb⟩ := Finsupp.ne_iff.1 h0
      have hb' : g b ≠ 0 := hb
      have : z = f b / g b := by rw [← hs, Finsupp.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hb']
      exact this ▸ div_mem (hf b) (hg b)
  · apply map_injective (adjoin k' (J '' E)).val
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  · intro n z hz
    have h1 := H.ld n (fun i => (z i).1) (hz.map' E.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))
    exact LinearIndependent.of_comp (adjoin k' (J '' E)).val.toLinearMap h1
  · intro n c z hc hz
    have h1 := congrArg (adjoin k' (J '' E)).val hz
    rw [map_sum, map_zero] at h1
    have h2 := H.ld' n c (fun i => (z i).1) hc h1
    exact funext fun i => Subtype.ext (congrFun h2 i)
end ProPGrothendieck
