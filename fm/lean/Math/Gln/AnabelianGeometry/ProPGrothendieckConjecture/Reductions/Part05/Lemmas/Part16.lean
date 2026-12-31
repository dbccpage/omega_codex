import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02

noncomputable section
open Matrix Filter Topology
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (ComplexAutomorphismsOver Fix)
theorem matrix_eq_of_mulVec_eq_on_spanning_set {k : Type} [Field k] {T : Set (Fin 2 → k)} (h : Submodule.span k T = ⊤) {M N : M2 k} (e : ∀ x ∈ T, M *ᵥ x = N *ᵥ x) : M = N :=
  toLin'.injective (LinearMap.ext_on h e)
theorem comp_mem_tateModule {Q : Type} [AddCommGroup Q] {l : ℕ} (f : AddMonoid.End Q) {x : ℕ → Q} (m : x ∈ Tk Q l) : f ∘ x ∈ Tk Q l :=
  ⟨(congrArg f m.1).trans (map_zero f), fun n => (map_nsmul f l _).symm.trans (congrArg f (m.2 n))⟩
theorem pow_smul_eq_zero_of_mem_tateModule {Q : Type} [AddCommGroup Q] {l : ℕ} {x : ℕ → Q} (m : x ∈ Tk Q l) : ∀ k, l ^ k • x k = 0
  | 0 => by simp [m.1]
  | k + 1 => by rw [pow_succ, mul_smul, m.2, pow_smul_eq_zero_of_mem_tateModule m k]
theorem ninthReduction_of_hypothesis (sh : SH) : PK := by
  classical
  intro F g A E ι l hl R j r ⟨c, sp, h⟩
  have ex : ∀ {M N : M2 ℂ_[l]}, (∀ x ∈ A.TorusTateModule l, M *ᵥ c x = N *ᵥ c x) → M = N := fun e => matrix_eq_of_mulVec_eq_on_spanning_set sp (Set.forall_mem_image.2 e)
  have a := fun x m => (h x m).2.2.2
  refine ⟨ex fun x m => ?_, fun σ τ => ex fun x m => ?_, ?_, fun X r' u e => ?_, fun σ u q e => ex fun x m => ?_⟩
  · rw [← a x m, map_one, one_mulVec]; rfl
  · rw [← mulVec_mulVec, ← a x m, ← a x m, ← a _ (comp_mem_tateModule _ m), map_mul]; rfl
  · let U : Filter (ComplexAutomorphismsOver F) :=
      { sets := {s | ∃ S, ∀ σ : ComplexAutomorphismsOver F, Fix S σ.toRingEquiv → σ ∈ s}
        univ_sets := ⟨∅, fun _ _ => trivial⟩
        sets_of_superset := fun ⟨S, b⟩ o => ⟨S, fun σ f => o (b σ f)⟩
        inter_sets := fun ⟨S, b⟩ ⟨S', b'⟩ => ⟨S ∪ S', fun σ f => ⟨b σ fun x m => f x (Finset.mem_union_left _ m), b' σ fun x m => f x (Finset.mem_union_right _ m)⟩⟩ }
    have k : ∀ v ∈ Submodule.span ℂ_[l] (c '' A.TorusTateModule l), Tendsto (fun σ => (r σ - 1) *ᵥ v) U (𝓝 0) := fun v m => by
      induction m using Submodule.span_induction with
      | zero => simpa only [mulVec_zero] using tendsto_const_nhds
      | add x y _ _ b d => simpa only [mulVec_add, add_zero] using b.add d
      | smul s x _ b => simpa only [mulVec_smul, smul_zero] using b.const_smul s
      | mem _ m =>
        obtain ⟨x, m, rfl⟩ := m
        refine tendsto_pi_nhds.2 fun i => NormedAddGroup.tendsto_nhds_zero.2 fun ε p => ?_
        obtain ⟨B, b⟩ := sh _ l (c · i) ⟨1, fun x m => ⟨(norm_le_pi_norm _ i).trans (h x m).1, fun y o => congrFun ((h x m).2.1 y o) i⟩⟩
        have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (l : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hl.out.one_lt))).const_mul B
        obtain ⟨n, o⟩ := (t.eventually (gt_mem_nhds (show B * 0 < ε by simpa using p))).exists
        obtain ⟨S, s⟩ := R.op (x n) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos hl.out.pos n, pow_smul_eq_zero_of_mem_tateModule m n⟩)
        refine ⟨S, fun σ f => ?_⟩
        rw [Set.mem_ofPred, sub_mulVec, one_mulVec, ← a x m]
        exact ((b n _ (comp_mem_tateModule _ m) x m).2.2 (s σ f)).trans_lt o
    intro ε p
    show ∀ᶠ σ in U, ∀ a b, ‖(r σ - 1) a b‖ < ε
    refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
    simpa only [mulVec_single_one, col_apply] using NormedAddGroup.tendsto_nhds_zero.1 (tendsto_pi_nhds.1 (k (Pi.single b 1) (sp.ge trivial)) i) ε p
  · obtain ⟨C, p, b⟩ := SemilinearMapClass.bound_of_continuous (toLin' X) (toLin' X).continuous_of_finiteDimensional
    obtain ⟨s, s0, s1⟩ := NormedField.exists_norm_lt ℂ_[l] (inv_pos.2 p)
    refine ⟨toLin' (s • X) ∘ c, ?_, fun x m => ⟨?_, fun y o => ?_, fun t => ?_, fun σ => ?_⟩⟩
    · rw [Set.image_comp, Submodule.span_image, sp, Submodule.map_top, map_smul, LinearMap.range_smul _ _ (norm_pos_iff.1 s0), LinearMap.range_eq_top]
      exact mulVec_surjective_iff_isUnit.2 u
    · rw [Function.comp_apply, map_smul, LinearMap.smul_apply, norm_smul, ← inv_mul_cancel₀ p.ne']
      exact mul_le_mul s1.le ((b _).trans (mul_le_of_le_one_right p.le (h x m).1)) (norm_nonneg _) (inv_pos.2 p).le
    · simp only [Function.comp_apply, (h x m).2.1 y o, map_add]
    · rw [Function.comp_apply, (h x m).2.2.1, LinearMap.map_smul]; rfl
    · rw [Function.comp_apply, Function.comp_apply, a x m, toLin'_apply, toLin'_apply, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, smul_mul_assoc, e]
  · have m1 := comp_mem_tateModule (A.α σ) m
    have := (h _ (comp_mem_tateModule (A.α σ) m1)).2.1 _ (comp_mem_tateModule (ι q) m)
    rw [show A.α σ ∘ A.α σ ∘ x + ι q ∘ x = ι u ∘ A.α σ ∘ x from funext fun k => by
      have := e k _ (pow_smul_eq_zero_of_mem_tateModule m k)
      rw [sub_add_eq_add_sub, sub_eq_zero] at this
      simpa using this, (h _ m1).2.2.1, (h x m).2.2.1, a _ m1, a x m, map_natCast] at this
    rw [add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, this, one_mulVec, zero_mulVec, mulVec_mulVec, sub_add_cancel_left, neg_add_cancel]
end ProPGrothendieck.GrothendieckReductions.S
