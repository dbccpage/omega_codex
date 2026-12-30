import Gln.AnabelianGeometry.PadicSection.Basic.Sections
import Gln.AnabelianGeometry.PadicSection.Basic.Genus
import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.KrullTopology

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Curve
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] (X : Curve p) (Z : X.Cover) [FiniteDimensional X.F Z]

@[reducible] def cover : Curve p where
  k := algebraicClosure X.k Z
  F := Z
  Ω := X.Ω
  padicBaseAlgebra := ((algebraMap X.k (algebraicClosure X.k Z)).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  baseFiniteDimensional := by
    let := ((algebraMap X.k (algebraicClosure X.k Z)).comp (algebraMap ℚ_[p] X.k)).toAlgebra
    have : IsScalarTower ℚ_[p] X.k (algebraicClosure X.k Z) := .of_algebraMap_eq' rfl
    have := Basic.finiteDimensional_algebraicClosure X.isCurve Z
    exact .trans ℚ_[p] X.k _
  isAlgClosure := ⟨inferInstance, inferInstance⟩
  isCurve := Basic.isCurve_algebraicClosure X.isCurve Z
  two_le_genus := X.two_le_genus.trans (Basic.genus_le_genus_algebraicClosure X.isCurve Z)

def ofCover (W : (X.cover Z).Cover) : X.Cover := IntermediateField.restrictScalars X.F (L' := Z) W

def ofCoverGalois : (X.cover Z).Galois →ₜ* X.Galois where
  toFun σ := AlgEquiv.restrictScalars X.F (S := Z) σ
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_of_isOpen_stabilizer
    (.mk' (AlgEquiv.restrictScalars X.F (S := Z)) fun _ _ => rfl)
    fun f : X.Ω => stabilizer_isOpen_of_isIntegral (K := Z) f

variable {X Z} {W W' : (X.cover Z).Cover} {f : X.Ω} {w : ValuationSubring X.Ω}

@[simp] theorem mem_ofCover : f ∈ X.ofCover Z W ↔ f ∈ W := Iff.rfl

theorem ofCover_le_iff : X.ofCover Z W ≤ X.ofCover Z W' ↔ W ≤ W' := Iff.rfl

theorem ofCover_inj : X.ofCover Z W = X.ofCover Z W' ↔ W = W' := by
  simp only [le_antisymm_iff, ofCover_le_iff]

theorem le_ofCover (W : (X.cover Z).Cover) : Z ≤ X.ofCover Z W :=
  fun f hf => W.algebraMap_mem ⟨f, hf⟩

theorem exists_ofCover_eq {Y : X.Cover} (h : Z ≤ Y) : ∃ W, X.ofCover Z W = Y :=
  ⟨IntermediateField.extendScalars h, rfl⟩

@[simp] theorem ofCover_bot : X.ofCover Z ⊥ = Z := IntermediateField.restrictScalars_bot_eq_self Z

@[simp] theorem ofCover_sup : X.ofCover Z (W ⊔ W') = X.ofCover Z W ⊔ X.ofCover Z W' :=
  (IntermediateField.restrictScalars_sup ..).symm

@[simp] theorem ofCover_inf : X.ofCover Z (W ⊓ W') = X.ofCover Z W ⊓ X.ofCover Z W' := rfl

theorem ofCover_adjoin (T : Set X.Ω) :
    X.ofCover Z (.adjoin (X.cover Z).F T) = Z ⊔ .adjoin X.F T :=
  IntermediateField.restrictScalars_adjoin_eq_sup ..

theorem finrank_ofCover (W : (X.cover Z).Cover) :
    Module.finrank X.F (X.ofCover Z W) = Module.finrank X.F Z * Module.finrank (X.cover Z).F W :=
  have := Module.Free.of_divisionRing Z W
  (Module.finrank_mul_finrank X.F Z W).symm

theorem finiteDimensional_ofCover :
    FiniteDimensional X.F (X.ofCover Z W) ↔ FiniteDimensional (X.cover Z).F W :=
  ⟨fun _ : FiniteDimensional X.F W => .right X.F Z W, fun _ => FiniteDimensional.trans X.F Z W⟩

theorem mem_fixingSubgroup_ofCover {σ : X.Galois} :
    σ ∈ (X.ofCover Z W).fixingSubgroup ↔ ∃ τ ∈ W.fixingSubgroup, X.ofCoverGalois Z τ = σ := by
  refine ⟨fun h => ⟨{ σ with commutes' := fun f => h ⟨f, le_ofCover W f.2⟩ }, h, rfl⟩, ?_⟩
  rintro ⟨τ, h, rfl⟩
  exact h

theorem isAlgebraic_cover : IsAlgebraic (X.cover Z).k f ↔ IsAlgebraic X.k f := by
  have : IsScalarTower X.k (algebraicClosure X.k Z) X.Ω := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun h => h.restrictScalars X.k, fun h => h.tower_top _⟩

theorem isPlace_cover : IsPlace (X.cover Z).k w ↔ IsPlace X.k w :=
  ⟨fun h => ⟨h.ne, fun a => h.mem_of_isAlgebraic (isAlgebraic_cover.2 (isAlgebraic_algebraMap a))⟩,
    fun h => ⟨h.ne, fun a => h.mem_of_isAlgebraic (isAlgebraic_cover.1 (isAlgebraic_algebraMap a))⟩⟩

theorem exists_isPrimitiveRoot_cover {n : ℕ} (hn : n ≠ 0) (hf : f ∈ Z) (h : IsPrimitiveRoot f n) :
    ∃ ζ : (X.cover Z).k, IsPrimitiveRoot ζ n := by
  obtain ⟨ζ, rfl⟩ := exists_algebraMap_eq_of_mem_bot (X := X.cover Z) (le_ofCover ⊥ hf)
    (isAlgebraic_of_pow_eq_one (X := X.cover Z) hn h.pow_eq_one)
  exact ⟨ζ, h.of_map_of_injective (RingHom.injective _)⟩

@[simp] theorem ofCover_geometric : X.ofCover Z (X.cover Z).geometric = Z ⊔ X.geometric :=
  (ofCover_adjoin _).trans <|
    congrArg (Z ⊔ IntermediateField.adjoin X.F ·) (Set.ext fun _ => isAlgebraic_cover)

theorem fibre_cover : (X.cover Z).fibre W w = X.fibre (X.ofCover Z W) w := rfl

theorem isRational_cover : (X.cover Z).IsRational W w ↔ X.IsRational (X.ofCover Z W) w := by
  constructor <;> intro h
  · exact ⟨isPlace_cover.1 h.isPlace, fun f hf hw =>
      (h.value f hf hw).imp fun a ha => ⟨ha.1, isAlgebraic_cover.1 ha.2.1, ha.2.2⟩⟩
  · exact ⟨isPlace_cover.2 h.isPlace, fun f hf hw =>
      (h.value f hf hw).imp fun a ha => ⟨ha.1, isAlgebraic_cover.2 ha.2.1, ha.2.2⟩⟩

theorem isPadic_cover : (X.cover Z).IsPadic w ↔ X.IsPadic w := Iff.rfl

theorem isTypeTwo_cover : (X.cover Z).IsTypeTwo w ↔ X.IsTypeTwo w :=
  ⟨fun h => ⟨isPadic_cover.1 h.1, h.2⟩, fun h => ⟨isPadic_cover.2 h.1, h.2⟩⟩

theorem isGaloisFixed_cover :
    (X.cover Z).IsGaloisFixed W w ↔ X.IsGaloisFixed (X.ofCover Z W) w := by
  rw [IsGaloisFixed, fibre_cover, ofCover_sup, ofCover_geometric, ← sup_assoc,
    sup_eq_left.2 (le_ofCover W)]
  refine ⟨fun h σ hσ => ?_, fun h τ hτ => h (X.ofCoverGalois Z τ) hτ⟩
  obtain ⟨τ, hτ, rfl⟩ := mem_fixingSubgroup_ofCover.1 hσ
  exact h τ hτ

theorem genusAt_cover : (X.cover Z).genusAt W w = X.genusAt (X.ofCover Z W) w := rfl

theorem ofCover_universalCover (hZ : Z ≤ X.universalCover) :
    X.ofCover Z (X.cover Z).universalCover = X.universalCover := by
  ext f
  rw [mem_ofCover, mem_universalCover_iff (X := X), mem_universalCover_iff (X := X.cover Z)]
  refine ⟨fun h w σ hw hσ => ?_, fun h w σ hw hσ => h w (X.ofCoverGalois Z σ) (isPlace_cover.1 hw) hσ⟩
  exact h w { σ with commutes' := le_universalCover_iff.1 hZ w σ hw hσ } (isPlace_cover.2 hw) hσ

theorem isEtale_cover (hZ : Z ≤ X.universalCover) :
    (X.cover Z).IsEtale W ↔ X.IsEtale (X.ofCover Z W) := by
  have key : W ≤ (X.cover Z).universalCover ↔ X.ofCover Z W ≤ X.universalCover := by
    rw [← ofCover_le_iff, ofCover_universalCover hZ]
  exact ⟨fun h => ⟨finiteDimensional_ofCover.2 h.1, key.1 h.2⟩,
    fun h => ⟨finiteDimensional_ofCover.1 h.1, key.2 h.2⟩⟩

theorem hasOrder_cover (hZ : Z ≤ X.universalCover) (hw : IsPlace X.k w) {m : ℤ} :
    (X.cover Z).HasOrder w f m ↔ X.HasOrder w f m := by
  obtain ⟨π, hF, hπ⟩ := exists_uniformizer hw
  refine (hasOrder_iff (X := X.cover Z) ?_).trans (hasOrder_iff hπ).symm
  refine ⟨π, bot_le (a := X.ofCover Z ⊥) hF, (hπ.mem_nonunits_iff hw).2 one_pos, fun a ha h => ?_,
    (zpow_one _).symm⟩
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  obtain ⟨n, hn⟩ := exists_hasOrder hw (hZ (ofCover_bot.le ha)) h0
  exact (hn.le_iff hπ hw).2 ((hn.mem_nonunits_iff hw).1 h)

theorem hasDivisorMod_cover (hZ : Z ≤ X.universalCover) {n : ℕ} {D : Set (ValuationSubring X.Ω)} :
    (X.cover Z).HasDivisorMod n f D ↔ X.HasDivisorMod n f D :=
  forall_congr' fun _ => imp_congr_ctx isPlace_cover fun hw =>
    exists_congr fun _ => and_congr_left' (hasOrder_cover hZ hw)

theorem IsSection.cover {S Y K : X.Cover} (hS : X.IsSection S) (hY : Y ≤ S) (hK : K ≤ X.geometric)
    (hZ : Z = Y ⊔ K) : ∃ S', X.ofCover Z S' = S ⊔ K ∧ (X.cover Z).IsSection S' := by
  have hle : Z ≤ S ⊔ K := hZ.le.trans (sup_le_sup_right hY K)
  have hsup : S ⊔ K ⊔ X.geometric = X.universalCover := by rw [sup_assoc, sup_eq_right.2 hK, hS.sup]
  obtain ⟨S', hS'⟩ := exists_ofCover_eq hle
  refine ⟨S', hS', ofCover_inj.1 ?_, ofCover_inj.1 ?_⟩
  · rw [ofCover_inf, ofCover_geometric, ofCover_bot, hS', inf_comm, sup_normal_inf hle,
      sup_inf_normal hK, hS.inf, bot_sup_eq, sup_eq_left]
    exact le_sup_right.trans hZ.ge
  · rw [ofCover_sup, ofCover_geometric, hS', ← sup_assoc, sup_eq_left.2 hle, hsup,
      ofCover_universalCover (hle.trans (le_sup_left.trans hsup.le))]

end MainClauses.AnabelianReciprocity.PadicSection.Curve
