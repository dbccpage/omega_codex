import Gln.AnabelianGeometry.PadicSection.RationalPoint.Defs
import Gln.AnabelianGeometry.PadicSection.Basic.Cover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

namespace Tower
variable {p : ℕ} [Fact p.Prime] {X : Curve p} {S Y Z : X.Cover} {w : ValuationSubring X.Ω}

theorem isClosed_proKernel (C : Set (ValuationSubring X.Ω)) :
    IsClosed (proKernel X C : Set X.Galois) := by
  refine (InfiniteGalois.fixingSubgroup_isClosed X.geometric).isClosedMap_subtype_val _ ?_
  rw [proPKernel, Subgroup.coe_sInf]
  exact isClosed_biInter fun N hN => N.isClosed_of_isOpen hN.2.1

theorem fixingSubgroup_universalCover_le : X.universalCover.fixingSubgroup ≤ proKernel X ∅ := by
  have h : (IntermediateField.fixedField (proKernel X ∅)).fixingSubgroup = proKernel X ∅ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨proKernel X ∅, isClosed_proKernel ∅⟩
  rw [← h, ← le_iff_fixingSubgroup_le, le_universalCover_iff, h]
  exact fun w σ hw hσ => ⟨⟨σ, ((inertial_iff hw).1 hσ).2⟩,
    subset_proPKernel _ ⟨w, Set.notMem_empty w, hw, hσ⟩, rfl⟩

theorem isProPoint_of_isRational (hS : X.IsSection S) (hw : X.IsRational S w) :
    IsProPoint X S w := by
  refine ⟨hw.isPlace, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, hτw, hτσ⟩ := isGaloisFixed_iff.1 hw.isGaloisFixed σ hσ
  exact ⟨τ, hτw, fixingSubgroup_universalCover_le fun f =>
    τ.symm_apply_eq.2 (hS.eqOn hτ hσ hτσ f.2).symm⟩

theorem isRational_of_isProPoint (hS : X.IsSection S) (hw : IsProPoint X S w) :
    X.IsRational ⊥ w := by
  refine isRational_iff_isGaloisFixed.2 ⟨hw.isPlace, isGaloisFixed_iff.2 fun σ _ => ?_⟩
  obtain ⟨σ', hσ', hσσ'⟩ := hS.exists_eqOn σ
  obtain ⟨τ, hτw, hτ⟩ := hw.exists_smul_eq σ' hσ'
  refine ⟨τ, by simp, hτw, fun a ha => ?_⟩
  rw [← hσσ' a ha]
  exact (τ.symm_apply_eq.1 (mem_fixingSubgroup_geometric.1 (Subgroup.map_subtype_le _ hτ) a ha)).symm

theorem exists_forall_mem_fibre
    (v : {Y : X.Cover // Y ≤ S ∧ FiniteDimensional X.F Y} → ValuationSubring X.Ω)
    (hv : ∀ Y Z, Y ≤ Z → v Z ∈ X.fibre Y.1 (v Y)) : ∃ z, ∀ Y, z ∈ X.fibre Y.1 (v Y) := by
  let o : {Y : X.Cover // Y ≤ S ∧ FiniteDimensional X.F Y} := ⟨⊥, bot_le, inferInstance⟩
  have := Nonempty.intro o
  let C Y : Set X.Galois := {σ | ∀ f ∈ Subtype.val Y, σ f ∈ v o ↔ f ∈ v Y}
  have hC Y : IsClosed (C Y) := by
    have := Y.2.2
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun σ hσ =>
      ⟨σ • (Y.1.fixingSubgroup : Set X.Galois), ?_, Y.1.fixingSubgroup_isOpen.smul σ,
        1, one_mem _, mul_one σ⟩)
    rintro _ ⟨τ, hτ, rfl⟩ h
    exact hσ fun f hf => by simpa [(Y.1.mem_fixingSubgroup_iff τ).1 hτ f hf] using h f hf
  have hanti Y Z (h : Y ≤ Z) : C Z ⊆ C Y := fun σ hσ f hf => (hσ f (h hf)).trans (hv Y Z h f hf)
  have hdir : Directed (· ⊇ ·) C := fun ⟨Y, hY, _⟩ ⟨Z, hZ, _⟩ =>
    ⟨⟨Y ⊔ Z, sup_le hY hZ, inferInstance⟩, hanti _ _ (le_sup_left : Y ≤ Y ⊔ Z),
      hanti _ _ (le_sup_right : Z ≤ Y ⊔ Z)⟩
  have hne Y : (C Y).Nonempty := by
    obtain ⟨σ, -, hσ⟩ := mem_fibre_iff_smul.1 (mem_fibre_comm.1 (hv o Y (bot_le : ⊥ ≤ Y.1)))
    exact ⟨σ, fun f _ => smul_eq_iff_forall.1 hσ f⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun Y => (hC Y).isCompact) hC
  exact ⟨(v o).comap (σ : X.Ω →+* X.Ω), fun Y => Set.mem_iInter.1 hσ Y⟩

variable [FiniteDimensional X.F Y] [FiniteDimensional X.F Z]

theorem exists_isSection_cover (hS : X.IsSection S) (hY : Y ≤ S) :
    ∃ S', X.ofCover Y S' = S ∧ (X.cover Y).IsSection S' := by
  simpa only [sup_bot_eq] using hS.cover (Z := Y) hY bot_le (sup_bot_eq Y).symm

theorem finrank_cover_eq {K : X.Cover} {K' : (X.cover Y).Cover} (hY : Y ⊓ X.geometric = ⊥)
    (hK : K ≤ X.geometric) (hK' : X.ofCover Y K' = Y ⊔ K) :
    Module.finrank (X.cover Y).F K' = Module.finrank X.F K := by
  obtain ⟨k', rfl⟩ := exists_baseChange_eq hK
  have h : (X.baseChange k').fixingSubgroup =
      k'.fixingSubgroup.comap X.restrictConstants.toMonoidHom :=
    Subgroup.ext fun _ => mem_fixingSubgroup_baseChange
  have hs : Y.fixingSubgroup.map X.restrictConstants.toMonoidHom = ⊤ := by
    refine eq_top_iff.2 fun γ _ => ?_
    obtain ⟨σ, rfl⟩ := X.restrictConstants_surjective γ
    obtain ⟨τ, hτ, h⟩ := exists_fixing_eqOn_constants (Z := Y) (σ := σ)
      (mem_fixingSubgroup_inf_geometric.1 (by simp [hY]))
    exact ⟨τ, hτ, restrictConstants_eq_iff.2 h⟩
  refine Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := X.F) (M := Y)) ?_
  rw [← finrank_ofCover, hK']
  simp only [IntermediateField.finrank_eq_fixingSubgroup_index]
  rw [IntermediateField.fixingSubgroup_sup, ← Subgroup.relIndex_mul_index inf_le_left,
    Subgroup.inf_relIndex_left, h, Subgroup.relIndex_comap, hs, Subgroup.relIndex_top_right,
    Subgroup.index_comap_of_surjective _ X.restrictConstants_surjective, mul_comm]

theorem neighbourhoodsPrimeTo_cover {n : ℕ} {S' : (X.cover Y).Cover} (hY : Y ⊓ X.geometric = ⊥)
    (h : X.NeighbourhoodsPrimeTo n (X.ofCover Y S')) : (X.cover Y).NeighbourhoodsPrimeTo n S' := by
  intro W hW hfin
  obtain ⟨K, hK, hn, z, hz⟩ := h _ (ofCover_le_iff.2 hW) (finiteDimensional_ofCover.2 hfin)
  obtain ⟨K', hK'⟩ := exists_ofCover_eq (le_sup_left : Y ≤ Y ⊔ K)
  refine ⟨K', ?_, by rwa [finrank_cover_eq hY hK hK'], z, ?_⟩
  · rw [← ofCover_le_iff, hK', ofCover_geometric]
    exact sup_le_sup_left hK Y
  · rwa [isRational_cover, ofCover_sup, hK', ← sup_assoc, sup_of_le_left (le_ofCover W)]

def galoisMap (h : Y ≤ Z) : (X.cover Z).Galois →* (X.cover Y).Galois where
  toFun σ := { σ.toRingEquiv with commutes' := fun f => σ.commutes ⟨f.1, h f.2⟩ }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_galoisMap (h : Y ≤ Z) : Continuous (galoisMap h) :=
  ((X.ofCoverGalois Y).continuous.isClosedEmbedding
    (AlgEquiv.restrictScalars_injective X.F)).continuous_iff.2 (X.ofCoverGalois Z).continuous

theorem galoisMap_mem_proKernel (h : Y ≤ Z) {σ : (X.cover Z).Galois}
    (hσ : σ ∈ proKernel (X.cover Z) ∅) : galoisMap h σ ∈ proKernel (X.cover Y) ∅ := by
  obtain ⟨σ, hσ, rfl⟩ := hσ
  let f : (X.cover Z).geometric.fixingSubgroup →* (X.cover Y).geometric.fixingSubgroup :=
    ((galoisMap h).comp (Subgroup.subtype _)).codRestrict _ fun τ =>
      mem_fixingSubgroup_geometric.2 fun a ha =>
        mem_fixingSubgroup_geometric.1 τ.2 a (isAlgebraic_cover.2 (isAlgebraic_cover.1 ha))
  refine ⟨f σ, map_mem_proPKernel f
    (((continuous_galoisMap h).comp continuous_subtype_val).subtype_mk _) ?_ hσ, rfl⟩
  exact fun τ ⟨w, hC, hw, hτ⟩ => ⟨w, hC, isPlace_cover.2 (isPlace_cover.1 hw), hτ⟩

theorem isProPoint_of_le (h : Y ≤ Z) {S₁ : (X.cover Y).Cover} {S₂ : (X.cover Z).Cover}
    (hS : X.ofCover Y S₁ = X.ofCover Z S₂) (hw : IsProPoint (X.cover Z) S₂ w) :
    IsProPoint (X.cover Y) S₁ w := by
  refine ⟨isPlace_cover.2 (isPlace_cover.1 hw.isPlace), fun σ hσ => ?_⟩
  obtain ⟨σ', hσ', e⟩ := mem_fixingSubgroup_ofCover.1 (hS ▸ mem_fixingSubgroup_ofCover.2 ⟨σ, hσ, rfl⟩)
  obtain rfl : galoisMap h σ' = σ := AlgEquiv.ext fun f => AlgEquiv.congr_fun e f
  obtain ⟨τ, hτw, hτ⟩ := hw.exists_smul_eq σ' hσ'
  exact ⟨galoisMap h τ, hτw, by simpa only [map_mul, map_inv] using galoisMap_mem_proKernel h hτ⟩

end Tower

open Tower in
theorem pointStep_of (hE : ProPExistence) (hU : ProPUniqueness) : PointStep := by
  intro p _ X S hp hS hN
  have hp2 : p ≠ 2 := by omega
  let I := {Y : X.Cover // Y ≤ S ∧ FiniteDimensional X.F Y}
  have (Y : I) : FiniteDimensional X.F Y.1 := Y.2.2
  have hI (f) (hf : f ∈ S) : ∃ Y : I, f ∈ Y.1 :=
    ⟨⟨X.F⟮f⟯, IntermediateField.adjoin_simple_le_iff.2 hf,
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral f)⟩,
      IntermediateField.mem_adjoin_simple_self _ f⟩
  choose T hTS hT using fun Y : I => exists_isSection_cover hS Y.2.1
  choose v hv using fun Y : I => hE p (X.cover Y.1) (T Y) hp2 (hT Y)
    (neighbourhoodsPrimeTo_cover (hS.inf_eq_bot Y.2.1) (by rwa [hTS]))
  have huniq (Y : I) (w) (hw : IsProPoint (X.cover Y.1) (T Y) w) : w ∈ X.fibre Y.1 (v Y) := by
    have h := hU p _ _ _ _ hp2 (hT Y) (hv Y) hw
    rwa [fibre_cover, ofCover_bot] at h
  obtain ⟨z, hz⟩ := exists_forall_mem_fibre (S := S) v fun Y Z h =>
    huniq Y _ (isProPoint_of_le (Y := Y.1) (Z := Z.1) h ((hTS Y).trans (hTS Z).symm) (hv Z))
  have hrat (Y : I) : X.IsRational Y.1 z := by
    have h := isRational_of_isProPoint (hT Y) (hv Y)
    rw [isRational_cover, ofCover_bot] at h
    exact h.of_mem_fibre (hz Y)
  refine ⟨z, ⟨(hrat ⟨⊥, bot_le, inferInstance⟩).isPlace, fun f hf hfz => ?_⟩, fun w hw f hf => ?_⟩
  · obtain ⟨Y, hY⟩ := hI f hf
    obtain ⟨a, ha, h⟩ := (hrat Y).value f hY hfz
    exact ⟨a, Y.2.1 ha, h⟩
  · obtain ⟨Y, hY⟩ := hI f hf
    have h := isProPoint_of_isRational (X := X.cover Y.1) (w := w) (hT Y)
      (by rwa [isRational_cover, hTS])
    exact (huniq Y w h f hY).trans (hz Y f hY).symm

end MainClauses.AnabelianReciprocity.PadicSection.Point
