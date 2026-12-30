import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Filter Module Matrix

variable {k G H : Type} [Field k] [AddCommGroup H] [Module k H] {n r : ℕ} {W : Fin (n + 2) → Type}
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] {l : Filter G} {L : G → End k H} {res : ∀ i, H →ₗ[k] W i}

structure IsSumOfIrreducibles₂ (l : Filter G) (L : G → End k H) (res : ∀ i, H →ₗ[k] W i) : Prop where
  bijective : Function.Bijective (LinearMap.pi res)
  two_le : ∀ i, 2 ≤ finrank k (W i)
  stable : ∀ᶠ σ in l, ∀ i f, res i f = 0 → res i (L σ f) = 0
  irreducible : ∀ i (U : Submodule k H), (∀ᶠ σ in l, ∀ f ∈ U, L σ f ∈ U) → U.map (res i) = ⊥ ∨ U.map (res i) = ⊤

theorem exists_predual [FiniteDimensional k H] (b : Basis (Fin r) k (Dual k H)) :
    ∃ f : Fin r → H, ∀ m j, b.repr m j = m (f j) :=
  ⟨fun j => (evalEquiv k H).symm (b.coord j), fun m j => by simp⟩

namespace IsSumOfIrreducibles₂
variable (h : IsSumOfIrreducibles₂ l L res)
include h

theorem ext {f f' : H} (eq : ∀ i, res i f = res i f') : f = f' := h.bijective.1 (funext eq)

theorem exists_section (i : Fin (n + 2)) :
    ∃ s : W i →ₗ[k] H, (∀ w, res i (s w) = w) ∧ ∀ w, ∀ j ≠ i, res j (s w) = 0 := by
  let e := LinearEquiv.ofBijective _ h.bijective
  exact ⟨e.symm.toLinearMap ∘ₗ LinearMap.single k W i,
    fun w => (congrFun (e.apply_symm_apply _) i).trans (Pi.single_eq_same i w),
    fun w j ne => (congrFun (e.apply_symm_apply _) j).trans (Pi.single_eq_of_ne ne w)⟩

theorem finiteDimensional : FiniteDimensional k H :=
  have _ (i) : FiniteDimensional k (W i) := finite_of_finrank_pos (two_pos.trans_le (h.two_le i))
  .of_injective _ h.bijective.1

theorem exists_projector : ∃ π : End k H, π * π = π ∧ π ≠ 0 ∧ π ≠ 1 ∧ ∀ᶠ σ in l, L σ * π = π * L σ := by
  choose s same other using h.exists_section
  have nonzero (i) : ∃ w : W i, w ≠ 0 :=
    have := nontrivial_of_finrank_pos (two_pos.trans_le (h.two_le i))
    exists_ne 0
  choose w hw using nonzero
  refine ⟨s 0 ∘ₗ res 0, LinearMap.ext fun f => by simp [same], fun eq => hw 0 ?_, fun eq => hw 1 ?_,
    h.stable.mono fun σ hσ => LinearMap.ext fun f => h.ext fun i => ?_⟩
  · simpa [same] using congrArg (res 0) (LinearMap.congr_fun eq (s 0 (w 0)))
  · simpa [same, other 0 _ 1 one_ne_zero] using congrArg (res 1) (LinearMap.congr_fun eq (s 1 (w 1))).symm
  obtain rfl | ne := eq_or_ne i 0
  · simpa [same, sub_eq_zero] using hσ 0 (s 0 (res 0 f) - f) (by simp [same])
  · exact (hσ i _ (other 0 _ i ne)).trans (other 0 _ i ne).symm

theorem eq_zero {f : H} (hf : ∀ᶠ σ in l, ∃ c : k, L σ f = c • f) : f = 0 := h.ext fun i => by
  have := h.irreducible i (k ∙ f) (hf.mono fun σ ⟨c, hc⟩ f' hf' => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf'
    exact Submodule.mem_span_singleton.2 ⟨a * c, by rw [map_smul, hc, mul_smul]⟩)
  rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_eq_bot,
    Submodule.span_singleton_eq_top_iff] at this
  rw [map_zero]
  exact this.resolve_right fun top => absurd ((h.two_le i).trans (finrank_le_one _ top)) (by omega)

theorem dual_eq_zero {m : Dual k H} (hm : ∀ᶠ σ in l, ∃ c : k, (L σ).dualMap m = c • m) : m = 0 := by
  choose s same other using h.exists_section
  have zero (i) (w) : m (s i w) = 0 := by
    obtain ⟨U, hU⟩ : ∃ U : Submodule k H, ∀ f, f ∈ U ↔ m f = 0 ∧ ∀ j ≠ i, res j f = 0 :=
      ⟨LinearMap.ker m ⊓ ⨅ j ≠ i, LinearMap.ker (res j), by simp⟩
    obtain bot | top := h.irreducible i U (by
      filter_upwards [hm, h.stable] with σ ⟨c, hc⟩ hσ f hf
      rw [hU] at hf ⊢
      exact ⟨(LinearMap.congr_fun hc f).trans (by simp [hf.1]), fun j ne => hσ j f (hf.2 j ne)⟩)
    · have := (h.two_le i).trans <| LinearMap.finrank_le_finrank_of_injective (f := m ∘ₗ s i) <|
        (injective_iff_map_eq_zero _).2 fun w hw => bot.le ⟨s i w, (hU _).2 ⟨hw, other i w⟩, same i w⟩
      simp at this
    · obtain ⟨f, hf, rfl⟩ := top.ge (Submodule.mem_top (x := w))
      refine (congrArg m (h.ext fun j => ?_)).trans ((hU f).1 hf).1
      obtain rfl | ne := eq_or_ne j i
      · exact same _ _
      · rw [other i _ j ne, ((hU f).1 hf).2 j ne]
  ext f
  have : ∑ i, s i (res i f) = f := h.ext fun j => by
    rw [map_sum, Fintype.sum_eq_single j fun i ne => other i _ j ne.symm, same]
  rw [← this]
  simp [zero]

variable (b : Basis (Fin r) k (Dual k H))

theorem decomposes : ∃ π : Matrix (Fin r) (Fin r) k, π * π = π ∧ π ≠ 0 ∧ π ≠ 1 ∧
    ∀ᶠ σ in l, Commute π (LinearMap.toMatrix b b (L σ).dualMap) := by
  obtain ⟨π, idempotent, zero, one, commute⟩ := h.exists_projector
  let M (A : End k H) := LinearMap.toMatrix b b A.dualMap
  have mul (A B) : M A * M B = M (B * A) := (LinearMap.toMatrix_mul b _ _).symm
  have inj : Function.Injective M := fun A B eq => LinearMap.ext fun f => eval_apply_injective k <|
    LinearMap.ext fun m => LinearMap.congr_fun₂ ((LinearMap.toMatrix b b).injective eq) m f
  refine ⟨M π, by rw [mul, idempotent], (inj.ne zero).trans_eq ?_, (inj.ne one).trans_eq (LinearMap.toMatrix_one b),
    commute.mono fun σ hσ => (mul _ _).trans (hσ ▸ (mul _ _).symm)⟩
  simp [M, LinearMap.dualMap_def]

theorem no_line (v : Fin r → k) (hv : ∀ᶠ σ in l, ∃ c : k, LinearMap.toMatrix b b (L σ).dualMap *ᵥ v = c • v) :
    v = 0 := by
  obtain ⟨m, rfl⟩ := b.equivFun.surjective v
  rw [h.dual_eq_zero (m := m) (hv.mono fun σ => Exists.imp fun c hc => b.equivFun.injective ?_), map_zero]
  rw [map_smul, ← hc]
  exact (LinearMap.toMatrix_mulVec_repr b b _ m).symm

theorem no_hyperplane (v : Fin r → k)
    (hv : ∀ᶠ σ in l, ∃ c : k, v ᵥ* LinearMap.toMatrix b b (L σ).dualMap = c • v) : v = 0 := by
  have := h.finiteDimensional
  obtain ⟨f, hf⟩ : ∃ f : H, ∀ m : Dual k H, m f = ∑ j, v j * b.repr m j :=
    (exists_predual b).elim fun f hf => ⟨∑ j, v j • f j, fun m => by simp [hf]⟩
  have value (j) : b j f = v j := by simp [hf, Finsupp.single_apply]
  have zero := h.eq_zero (f := f) <| hv.mono fun σ => Exists.imp fun c hc => eval_apply_injective k <| b.ext fun j =>
    (hf ((L σ).dualMap (b j))).trans <| by
      simpa [vecMul, dotProduct, LinearMap.toMatrix_apply, value] using congrFun hc j
  exact funext fun j => by simp [← value, zero]

end IsSumOfIrreducibles₂
end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
