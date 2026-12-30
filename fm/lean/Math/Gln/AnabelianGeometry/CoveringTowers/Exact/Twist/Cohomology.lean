import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Basic
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Cocycles

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix Module

section Burnside

variable {K V H : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Monoid H]

theorem span_eq_top_of_irreducible (r : H →* End K V)
    (h : ∀ U : Submodule K V, (∀ c, ∀ v ∈ U, r c v ∈ U) → U = ⊥ ∨ U = ⊤) :
    Submodule.span K (Set.range r) = ⊤ := by
  nontriviality V
  let A := Algebra.adjoin K (Set.range r)
  have : IsSimpleModule A V := (isSimpleModule_iff ..).2 ⟨fun U => by
    simpa using h (U.restrictScalars K) fun c _ => U.smul_mem ⟨r c, Algebra.subset_adjoin ⟨c, rfl⟩⟩⟩
  rw [← Burnside.adjoin_range_toSubmodule, Submodule.eq_top_iff']
  intro f
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := V)
  obtain ⟨a, ha⟩ := jacobson_density (R := A) (M := V) ⟨f.toAddHom, fun t v => by
    obtain ⟨t, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K).2 t
    exact f.map_smul t v⟩ s
  exact (LinearMap.ext_on hs ha : f = a.1) ▸ a.2

theorem span_eq_top_of_trace_eq_irreducible [CharZero K] {m : ℕ} (r : H →* Matrix (Fin m) (Fin m) K)
    (a : Hᵐᵒᵖ →* End K V) (ht : ∀ c, (r c).trace = LinearMap.trace K V (a (.op c)))
    (h : ∀ U : Submodule K V, (∀ c, ∀ v ∈ U, a c v ∈ U) → U = ⊥ ∨ U = ⊤) :
    Submodule.span K (Set.range r) = ⊤ := by
  obtain rfl : m = finrank K V := by simpa using ht 1
  let b := finBasis K V
  refine Burnside.span_eq_top_of_trace_eq
    ⟨⟨fun c => (LinearMap.toMatrix b b (a (.op c)))ᵀ, by simp⟩, by simp [LinearMap.toMatrix_mul]⟩ r ?_
    fun c => (ht c).trans (LinearMap.trace_eq_matrix_trace K b _)
  refine (Burnside.span_linearEquiv_eq_top_iff
    (LinearMap.toMatrix b b ≪≫ₗ transposeLinearEquiv _ _ K K) (a ∘ .op)).2 ?_
  rw [MulOpposite.op_surjective.range_comp, span_eq_top_of_irreducible a h]

theorem span_eq_top_of_trace_eq_sub_finrank [CharZero K] {m : ℕ} (r : H →* Matrix (Fin m) (Fin m) K)
    (a : Representation K Hᵐᵒᵖ V) (B : Submodule K V) (hB : ∀ c, ∀ v ∈ B, a c v = v)
    (ht : ∀ c, (r c).trace = LinearMap.trace K V (a (.op c)) - finrank K B)
    (h : ∀ U : Submodule K V, B ≤ U → (∀ c, ∀ v ∈ U, a c v ∈ U) → U ≤ B ∨ U = ⊤) :
    Submodule.span K (Set.range r) = ⊤ := by
  refine span_eq_top_of_trace_eq_irreducible r
    (a.quotient B fun c v hv => by rwa [Submodule.mem_comap, hB c v hv]) (fun c => ?_) fun U hU => ?_
  · obtain ⟨s, hs⟩ := B.mkQ.exists_rightInverse_of_surjective B.range_mkQ
    rw [ht, ← trace_comp_eq_sub_finrank B.mkQ s (by simp)
      (fun v => (Submodule.Quotient.eq B).1 congr($hs (B.mkQ v)).symm) (hB _),
      ← LinearMap.comp_id (a.quotient B _ _), ← hs]
    rfl
  rw [← Submodule.map_comap_eq_of_surjective B.mkQ_surjective U]
  refine (h _ (B.le_comap_mkQ U) fun c v => hU c (B.mkQ v)).imp (fun h => ?_) fun h => by simp [h]
  rwa [← LinearMap.le_ker_iff_map, B.ker_mkQ]

end Burnside

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem cohomologyStep (h : Setting ρ Φ) : CohomologyStep ρ Φ := by
  intro n θ hθ hn hs hirr
  have hσ := isOpen_ker_contragredient hθ
  have := finiteDimensional_cocycles hσ
  obtain ⟨r, hr⟩ := (isIntegralOn_homologyTrace h).exists_representation_fixer hθ hs (ne_one_of_one_lt hn hs)
  let H := fixer θ ⊓ (ρ.hom.comp Φ.proj).toMonoidHom.ker
  let i : H →ₜ* fixer θ := ⟨Subgroup.inclusion inf_le_left, continuous_inclusion Set.inter_subset_left⟩
  let a : Representation (PadicAlgCl p) Hᵐᵒᵖ (cocycles (contragredient θ)) :=
    { toFun c := cocycleMap θ (i c.unop)
      map_one' := by ext; simp [cocycleMap_apply]
      map_mul' _ _ := by ext; simp [cocycleMap_apply] }
  refine ⟨hθ, hn, hs, r.comp i, ?_, fun c => hr (i c)⟩
  refine span_eq_top_of_trace_eq_sub_finrank (r.comp i).toMonoidHom a (coboundaries _)
    (fun _ => cocycleMap_of_mem _) (fun c => ?_) fun U hB hU => ?_
  · rw [finrank_coboundaries hσ]
    exact (hr (i c)).symm.trans (memberTrace_eq_trace_cocycleMap hθ (i c))
  refine (hirr (U.map (Submodule.subtype _))
    (fun v => ⟨⟨_, range_coboundary_le hσ ⟨v, rfl⟩⟩, hB ⟨v, rfl⟩, rfl⟩)
    (Submodule.map_subtype_le _ U) ?_).imp (fun h z hz => ?_) fun h => Submodule.eq_top_iff'.2 fun z => ?_
  · rintro c hρ hc _ ⟨z, hz, rfl⟩
    exact ⟨_, hU (.op ⟨c, (fixer_contragredient θ).le hc, hρ⟩) z hz, rfl⟩
  · exact (h _ ⟨z, hz, rfl⟩).imp fun _ => Eq.symm
  · exact Subtype.val_injective.mem_set_image.1 (h z.1 z.2)

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
