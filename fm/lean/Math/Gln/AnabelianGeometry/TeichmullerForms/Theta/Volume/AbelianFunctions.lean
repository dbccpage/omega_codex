import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.Scalars
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.Descent
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.DegreeGrowth

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open KaehlerDifferential Module MomentField Submodule Filter Nil
open scoped Matrix.Module

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [FiniteDimensional ℚ_[p] U] {K : IntermediateField Qbar (MomentField p U)}

variable (K) in
structure IsAbelianField : Prop where
  fg : K.FG
  translate_mem : ∀ a, ∀ f ∈ K, MomentField.translate a f ∈ K
  comul_le : K.map comul ≤ K.map (inl U) ⊔ K.map (inr U)
  complete : ∀ O : ValuationSubring (MomentField p U), (∀ c : Qbar, algebraMap _ _ c ∈ O) →
    ∀ f ∈ K, ∀ᶠ a in conull U, MomentField.translate a f ∈ O

def IsInvariant (ω : Ω[MomentField p U⁄Qbar]) : Prop := ∀ a, mapForm (MomentField.translate a) ω = ω

theorem IsInvariant.pullback {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    {ω : Ω[MomentField p U⁄Qbar]} (h : IsInvariant ω) {φ : V →ₗ[ℚ_[p]] U} {hφ} :
    IsInvariant (mapForm (pullback φ hφ 0) ω) := fun a => by
  conv_rhs => rw [← h (φ a)]
  rw [mapForm_mapForm, mapForm_mapForm]
  exact congrArg (mapForm · ω) (comp_eq_comp (by simp))

theorem IsInvariant.mem_span {ω : Ω[MomentField p U⁄Qbar]} (hω : IsInvariant ω) {S : Set Ω[MomentField p U⁄Qbar]}
    (hS : ∀ η ∈ S, IsInvariant η) (h : ω ∈ span (MomentField p U) S) : ω ∈ span Qbar S :=
  mem_span_constants MomentField.translate (fun a => mapForm (MomentField.translate a)) (fun _ => mapForm_smul _)
    (fun f h => (f.exists_eq_algebraMap h).imp fun _ => Eq.symm) hS hω h

theorem IsAbelianField.exists_basis (hK : IsAbelianField K) : ∃ (t : ℕ) (ω : Basis (Fin t) K Ω[K⁄Qbar]),
    IsFirstKind ω ∧ ∀ i, IsInvariant (mapForm K.val (ω i)) := by
  have := IntermediateField.essFiniteType_iff.2 hK.fg
  obtain ⟨τ, hτ⟩ : ∃ τ : U → K →ₐ[Qbar] K, ∀ a f, (τ a f).1 = MomentField.translate a f.1 :=
    ⟨fun a => ((MomentField.translate a).comp K.val).codRestrict K.toSubalgebra
      fun f => hK.translate_mem a f f.2, fun _ _ => rfl⟩
  have e : ((inl U).comp K.val).fieldRange = K.map (inl U) := by
    rw [← AlgHom.map_fieldRange, IntermediateField.fieldRange_val]
  have : span K {ω | ∀ a, mapForm (τ a) ω = ω} = ⊤ := by
    refine span_invariant_eq_top τ (fun a => MomentField.translate (a, 0)) ((inl U).comp K.val) (K.map comul)
      (inr U).fieldRange (fun a => ⟨-a, AlgHom.ext fun f => Subtype.ext (by simp [hτ])⟩)
      (fun a f => by simpa [hτ] using AlgHom.congr_fun (translate_inl (a, 0)) f.1) ?_ ?_
      (hK.comul_le.trans (sup_le_sup e.ge fun _ ⟨_, _, e⟩ => ⟨_, e⟩)) (e.trans_le (map_inl_le hK.comul_le))
      fun ω h => mapForm_injective K.val ?_
    · rintro a _ ⟨f, hf, rfl⟩
      exact ⟨_, hK.translate_mem _ f hf, (AlgHom.congr_fun (translate_comul (a, 0)) f).symm⟩
    · rintro _ ⟨f, rfl⟩ a
      simpa using AlgHom.congr_fun (translate_inr (a, 0)) f
    · rw [map_zero]
      refine eq_zero_of_disjoint (productMap_injective p U U) ?_
      rw [← (inl U).comp_id, ← dilate_one, ← triangular_inl U 1 (-1), ← mapForm_mapForm, mapForm_mapForm (inl U)]
      refine mapForm_mem_of_mem_span _ ?_ h
      rintro _ ⟨_, ⟨f, -, rfl⟩, rfl⟩
      refine subset_span ⟨f, ?_⟩
      rw [mapForm_D, ← shear_zero, ← add_neg_cancel 1, ← triangular_comul U 1 (-1) one_ne_zero]
      rfl
  obtain ⟨t, z, ω, hz, hω⟩ := exists_basis_mem this
  refine ⟨t, ω, isFirstKind_of_invariant hz (conull U) τ hω K.val fun O hO f => ?_, fun i a => ?_⟩
  · simpa [hτ] using hK.complete O hO f f.2
  · conv_rhs => rw [← hω i a]
    rw [mapForm_mapForm, mapForm_mapForm]
    exact congrArg (mapForm · (ω i)) (AlgHom.ext fun f => (hτ a f).symm)

theorem IsAbelianField.exists_addMonoidHom (hK : IsAbelianField K) {ι : Type} {ω : Basis ι K Ω[K⁄Qbar]}
    (hω : ∀ i, IsInvariant (mapForm K.val (ω i))) (i : ι) :
    ∃ W : ℚ_[p] →+ Ω[MomentField p U⁄Qbar], ∀ α hα, W α = mapForm (dilate U α hα) (mapForm K.val (ω i)) := by
  have : mapForm comul (mapForm K.val (ω i)) ∈ span Qbar
      (Set.range (mapForm ((inl U).comp K.val) ∘ ω) ∪ Set.range (mapForm ((inr U).comp K.val) ∘ ω)) := by
    refine IsInvariant.mem_span (hω i).pullback ?_ ?_
    · rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> rw [Function.comp, ← mapForm_mapForm] <;> exact (hω j).pullback
    rw [mapForm_mapForm, span_union]
    refine mapForm_mem_of_D_mem (comul.comp K.val) (fun f : K => (mem_toAddSubgroup _).1 (D_mem_of_mem_sup
      (fun g _ _ h => smul_mem _ g ((mem_toAddSubgroup _).1 h)) ?_ ?_ (hK.comul_le ⟨f.1, f.2, rfl⟩))) _
    all_goals rintro _ ⟨g, hg, rfl⟩
    exacts [mem_sup_left (D_mem_span ((inl U).comp K.val) ω ⟨g, hg⟩),
      mem_sup_right (D_mem_span ((inr U).comp K.val) ω ⟨g, hg⟩)]
  rw [span_union, Set.range_comp, Set.range_comp, ← map_span, ← map_span, Submodule.mem_sup] at this
  obtain ⟨_, ⟨η, -, rfl⟩, _, ⟨θ, -, rfl⟩, e⟩ := this
  rw [← mapForm_mapForm, ← mapForm_mapForm] at e
  exact Volume.exists_addMonoidHom e.symm

theorem IsAbelianField.trdeg_le (hK : IsAbelianField K) {δ : ℚ_[p]} {s : ℚ} (hs : |s| < 2)
    (hδ : δ ^ 2 - s * δ + 1 = 0) (δ0 : δ ≠ 0) (alg : ∀ f ∈ K, IsAlgebraic K (dilate U δ δ0 f))
    {q G : ℕ} (hq : 1 < q) {C : ℝ} (h : ∀ j : ℕ, ∃ E : IntermediateField K (MomentField p U),
      FiniteDimensional K E ∧ finrank K E ≤ C * (q ^ (2 * j)) ^ G ∧
        ∀ h : (δ / q) ^ j ≠ 0, ∀ f ∈ K, dilate U _ h f ∈ E) :
    Algebra.trdeg Qbar K ≤ G := by
  have := IntermediateField.essFiniteType_iff.2 hK.fg
  have : Countable Qbar := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar).trans (by simp))
  let := (Embedding.hom 1).toAlgebra
  obtain ⟨t, ω, first, hω⟩ := hK.exists_basis
  choose W hW using hK.exists_addMonoidHom hω
  obtain ⟨z, -, hz, -⟩ := first ⊤ fun _ => trivial
  rw [← hz.cardinalMk_eq_trdeg, Cardinal.mk_fin, Nat.cast_le]
  have h1 : AddMonoidHom.pi W 1 = mapForm K.val ∘ ω :=
    funext fun i => (hW i 1 one_ne_zero).trans (by rw [dilate_one, mapForm_id]; rfl)
  obtain ⟨N, hN⟩ := exists_matrix_smul (K := Qbar) (v := AddMonoidHom.pi W 1) (w := fun i => W i δ) fun i => by
    rw [h1, hW i δ δ0]
    refine IsInvariant.mem_span (hω i).pullback (Set.forall_mem_range.2 hω) ?_
    rw [mapForm_mapForm]
    exact mapForm_mem_of_D_mem ((dilate U δ δ0).comp K.val)
      (fun f : K => D_mem_of_isAlgebraic (D_mem_span K.val ω) (alg f.1 f.2)) _
  refine first.le_of_finrank_le hs hδ hq (AddMonoidHom.pi W) h1 hN (C := C) fun j => ?_
  obtain ⟨E, fin, le, mem⟩ := h j
  have ne : (δ / q) ^ j ≠ 0 := pow_ne_zero _ (div_ne_zero δ0 (Nat.cast_ne_zero.2 (by omega)))
  exact ⟨E, (dilate U _ ne).comp K.val, fin, le, fun f => mem ne f f.2,
    funext fun i => (hW i _ ne).trans (mapForm_mapForm ..)⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume
