import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.RamifiedCoverDefs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Filter Topology MulAction Forms.Rigidity Descent

open scoped Pointwise

variable {p : ℕ} {k G E E' : Type} [Field k] [Group G] [TopologicalSpace G] [Field E] [Algebra k E] [Field E'] [Algebra k E']

theorem exists_limit_ring {ι : Type} (u : Ultrafilter ι) (w : ι → Place k E) :
    ∃ V : ValuationSubring E, (∀ c, algebraMap k E c ∈ V) ∧ ∀ y, ∀ᶠ i in u, y ∈ V ↔ y ∈ (w i).ring := by
  let V : ValuationSubring E :=
    { carrier := {y | ∀ᶠ i in u, y ∈ (w i).ring}
      zero_mem' := Eventually.of_forall fun _ => zero_mem _
      one_mem' := Eventually.of_forall fun _ => one_mem _
      add_mem' := fun h h' => (Eventually.and h h').mono fun _ h => add_mem h.1 h.2
      mul_mem' := fun h h' => (Eventually.and h h').mono fun _ h => mul_mem h.1 h.2
      neg_mem' := fun h => Eventually.mono h fun _ => neg_mem
      mem_or_inv_mem' := fun y => Ultrafilter.eventually_or.1 (.of_forall fun i => (w i).ring.mem_or_inv_mem y) }
  refine ⟨V, fun c => Eventually.of_forall fun i => (w i).algebraMap_mem c, fun y => ?_⟩
  by_cases h : y ∈ V
  · exact Eventually.mono h fun _ => iff_of_true h
  · exact (Ultrafilter.eventually_not.2 h).mono fun _ => iff_of_false h

theorem eventually_valuation_eq_pow [NeZero p] {ι : Type} {l : Filter ι} {S : ι → Set E} (union : ∀ y, ∀ᶠ i in l, y ∈ S i)
    {f : E} (hf : ∀ w : Place k E, ∃ u, w.ring.valuation f = w.ring.valuation u ^ p) :
    ∀ᶠ i in l, ∀ w : Place k E, ∃ u ∈ S i, w.ring.valuation f = w.ring.valuation u ^ p := by
  obtain rfl | f0 := eq_or_ne f 0
  · exact (union 0).mono fun _ h _ => ⟨0, h, by simp [NeZero.ne p]⟩
  have unit (V : ValuationSubring E) {u : E} (u0 : u ≠ 0) :
      V.valuation f = V.valuation u ^ p ↔ f / u ^ p ∈ V ∧ u ^ p / f ∈ V := by
    rw [← map_pow, le_antisymm_iff, ← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ (V.valuation.pos_iff.2 (pow_ne_zero p u0)), div_le_one₀ (V.valuation.pos_iff.2 f0)]
  refine mem_iff_ultrafilter.2 fun U le => by_contra fun h => ?_
  obtain ⟨w, hw⟩ := ((Ultrafilter.eventually_not.2 h).mono fun _ => not_forall.1).choice
  obtain ⟨V, const, limit⟩ := exists_limit_ring U w
  obtain ⟨u, hu⟩ : ∃ u, V.valuation f = V.valuation u ^ p := by
    by_cases top : V = ⊤
    exacts [⟨1, (unit V one_ne_zero).2 ⟨top.ge trivial, top.ge trivial⟩⟩, hf ⟨V, top, const⟩]
  have u0 : u ≠ 0 := fun h => f0 (by simpa [h, NeZero.ne p] using hu)
  obtain ⟨i, bad, mem, h₁, h₂⟩ :=
    (hw.and (((union u).filter_mono le).and ((limit (f / u ^ p)).and (limit (u ^ p / f))))).exists
  exact bad ⟨u, mem, (unit _ u0).2 (((unit V u0).1 hu).imp h₁.1 h₂.1)⟩

theorem valuation_eq_pow_iff {φ : E' →ₐ[k] E} {W : ValuationSubring E} {V : ValuationSubring E'} (h : ∀ z, φ z ∈ W ↔ z ∈ V)
    (f u : E') : V.valuation f = V.valuation u ^ p ↔ W.valuation (φ f) = W.valuation (φ u) ^ p := by
  rw [← map_pow, (Universal.isEquiv_comap _ W φ.toRingHom fun z => (V.valuation_le_one_iff z).trans (h z).symm).eq_iff]
  simp

variable [MulSemiringAction G E] [MulSemiringAction G E']

structure IsLevel (H : Subgroup G) (φ : E' →ₐ[k] E) : Prop where
  isOpen : ∀ y : E, IsOpen (stabilizer G y : Set G)
  map_smul : ∀ (γ : G) z, φ (γ • z) = γ • φ z
  mem_range : ∀ y, (∃ z, φ z = y) ↔ ∀ γ ∈ H, γ • y = y

namespace IsLevel

variable {H : Subgroup G} {φ : E' →ₐ[k] E} (h : IsLevel H φ)

include h

theorem smul_eq_iff {γ : G} {z : E'} : γ • z = z ↔ γ • φ z = φ z :=
  φ.injective.eq_iff.symm.trans (h.map_smul γ z).congr_left

theorem smul_eq {γ : G} (hγ : γ ∈ H) (z : E') : γ • z = z := h.smul_eq_iff.2 ((h.mem_range _).1 ⟨z, rfl⟩ γ hγ)

theorem fg_iff [SMulCommClass G k E] [SMulCommClass G k E'] {U V : Subgroup G} (hV : V = U ⊔ H) :
    (FixedPoints.intermediateField U : IntermediateField k E').FG ↔
      (FixedPoints.intermediateField V : IntermediateField k E).FG := by
  have mem (y : E) : y ∈ (FixedPoints.intermediateField V : IntermediateField k E) ↔
      U ≤ stabilizer G y ∧ H ≤ stabilizer G y := by
    rw [← sup_le_iff, ← hV]
    exact Subtype.forall
  have : (FixedPoints.intermediateField U : IntermediateField k E').map φ = FixedPoints.intermediateField V := by
    refine SetLike.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact (mem _).2 ⟨fun γ hγ => h.smul_eq_iff.1 (hz ⟨γ, hγ⟩), fun γ hγ => h.smul_eq_iff.1 (h.smul_eq hγ z)⟩
    · obtain ⟨z, rfl⟩ := (h.mem_range y).2 ((mem y).1 hy).2
      exact ⟨z, fun γ => h.smul_eq_iff.2 (((mem _).1 hy).1 γ.2), rfl⟩
  rw [← this, ← IntermediateField.essFiniteType_iff, ← IntermediateField.essFiniteType_iff]
  exact Algebra.EssFiniteType.iff_of_algEquiv (IntermediateField.equivMap _ φ)

end IsLevel

theorem RamifiedCover.mem_level (Z : RamifiedCover p k G) {U : Subgroup G} {y : Z.E} :
    y ∈ Z.level U ↔ ∀ γ ∈ U, γ • y = y := Subtype.forall

variable [IsTopologicalGroup G] [CompactSpace G]

theorem exists_smul_eq (smooth : ∀ y : E, IsOpen (stabilizer G y : Set G)) {U : Subgroup G} (hU : IsClosed (U : Set G))
    {V W : ValuationSubring E} (h : ∀ y : E, (∀ γ ∈ U, γ • y = y) → (y ∈ V ↔ y ∈ W)) : ∃ γ ∈ U, γ • V = W := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have isOpen (y : E) : IsOpen {γ : U | γ • y = y} := (smooth y).preimage continuous_subtype_val
  obtain ⟨γ, hγ⟩ := AnabelianReciprocityLaw.Degeneration.Line.exists_mapsTo isOpen fun y hy => (h y fun γ h => hy ⟨γ, h⟩).1
  obtain ⟨δ, hδ⟩ := AnabelianReciprocityLaw.Degeneration.Line.exists_mapsTo isOpen fun y hy => (h y fun γ h => hy ⟨γ, h⟩).2
  have := smul_valuationSubring_eq_iff.1 <| AnabelianReciprocityLaw.Degeneration.Line.smul_eq_of_mapsTo isOpen (g := δ * γ) (V := V)
    fun y hy => mul_smul δ γ y ▸ hδ _ (hγ y hy)
  exact ⟨γ, γ.2, smul_valuationSubring_eq_iff.2 fun y => ⟨hγ y, fun hy => (this y).2 (mul_smul δ γ y ▸ hδ _ hy)⟩⟩

variable [TotallyDisconnectedSpace G]

theorem isAlgebraic_of_invariants {F : Type} [Field F] [Algebra F E] (smooth : ∀ y : E, IsOpen (stabilizer G y : Set G))
    (h : ∀ y : E, (∀ γ : G, γ • y = y) → ∃ z, algebraMap F E z = y) : Algebra.IsAlgebraic F E := by
  let _ : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have : ContinuousSMul G E := continuousSMul_iff_stabilizer_isOpen.2 smooth
  have : Algebra.IsInvariant (FixedPoints.subfield G E) E G := ⟨fun y hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have : Algebra.IsIntegral (FixedPoints.subfield G E) E := Algebra.IsInvariant.isIntegral_of_profinite (G := G)
  obtain ⟨i, hi⟩ := Models.exists_comp_eq (F := F) (algebraMap (FixedPoints.subfield G E) E) fun y => h y y.2
  exact .ringHom_of_comp_eq i (RingHom.id E) i.injective Function.surjective_id (RingHom.ext hi)

namespace IsLevel

variable {H : Subgroup G} {φ : E' →ₐ[k] E} (h : IsLevel H φ)

include h

theorem trdeg_eq : Algebra.trdeg k E' = Algebra.trdeg k E := by
  algebraize [φ.toRingHom]
  have : Algebra.IsAlgebraic E' E := isAlgebraic_of_invariants h.isOpen fun y hy => (h.mem_range y).2 fun γ _ => hy γ
  rw [← trdeg_add_eq k E' (A := E), trdeg_eq_zero (R := E'), add_zero]

theorem exists_under (w : Place k E) : ∃ v : Place k E', ∀ z, φ z ∈ w.ring ↔ z ∈ v.ring := by
  algebraize [φ.toRingHom]
  have : Algebra.IsAlgebraic E' E := isAlgebraic_of_invariants h.isOpen fun y hy => (h.mem_range y).2 fun γ _ => hy γ
  exact ⟨⟨w.ring.comap φ.toRingHom, Models.comap_ne_top (F := E') w.ne_top, by simp [w.algebraMap_mem]⟩, fun _ => .rfl⟩

end IsLevel

theorem IsLevel.mem_ramified_iff {Z Z' : RamifiedCover p k G} {H : Subgroup G} {φ : Z'.E →ₐ[k] Z.E} (h : IsLevel H φ)
    (closed : IsClosed (H : Set G)) {γ : G} : γ ∈ Z'.ramified ↔ ∃ δ ∈ H, γ * δ ∈ Z.ramified := by
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨δ, hδ, w, hw⟩ => ?_⟩
  · obtain ⟨w, hw⟩ := Place.exists_over φ v
    obtain ⟨δ, hδ, e⟩ := exists_smul_eq h.isOpen closed (V := w.ring) (W := γ⁻¹ • w.ring) fun y hy => by
      obtain ⟨z, rfl⟩ := (h.mem_range y).2 hy
      rw [ValuationSubring.mem_inv_pointwise_smul_iff, ← h.map_smul, hw, hw]
      exact smul_valuationSubring_eq_iff.1 hv z
    exact ⟨δ, hδ, w, by rw [mul_smul, e, smul_inv_smul]⟩
  · obtain ⟨v, hv⟩ := h.exists_under w
    refine ⟨v, smul_valuationSubring_eq_iff.2 fun z => ?_⟩
    rw [← hv, ← hv, smul_valuationSubring_eq_iff.1 hw (φ z), ← h.map_smul, mul_smul, h.smul_eq hδ]

namespace RamifiedCover

variable (Z : RamifiedCover p k G)

instance isAlgebraic (U : Subgroup G) : Algebra.IsAlgebraic (Z.level U) Z.E :=
  isAlgebraic_of_invariants Z.isOpen fun y hy => ⟨⟨y, Z.mem_level.2 fun γ _ => hy γ⟩, rfl⟩

instance isFunctionField (U : OpenSubgroup G) : IsFunctionField k (Z.level U.toSubgroup) :=
  (isFunctionField_iff k _).2 ⟨IntermediateField.essFiniteType_iff.2 (Z.fg U), by
    rw [← Z.trdeg, ← trdeg_add_eq k (Z.level U.toSubgroup) (A := Z.E), trdeg_eq_zero (R := Z.level U.toSubgroup), add_zero]⟩

variable [IsAlgClosed k]

theorem valuation_sub_lt_one {w : Place k Z.E} {γ : G} (h : γ • w.ring = w.ring) {y : Z.E} (hy : y ∈ w.ring) :
    w.ring.valuation (γ • y - y) < 1 :=
  Universal.valuation_sub_lt_one (Z.level (⊤ : OpenSubgroup G).toSubgroup) w (MulSemiringAction.toAlgHom k Z.E γ)
    (smul_valuationSubring_eq_iff.1 h) hy

theorem isClosed_ramified : IsClosed Z.ramified := by
  refine isClosed_iff_ultrafilter.2 fun γ u le mem => ?_
  obtain ⟨w, hw⟩ := Eventually.choice (r := fun δ (w : Place k Z.E) => δ • w.ring = w.ring) (l := (u : Filter G)) mem
  obtain ⟨V, const, limit⟩ := exists_limit_ring u w
  have near (y : Z.E) : ∀ᶠ δ in (u : Filter G), δ • y = γ • y := by
    filter_upwards [le (((Z.isOpen y).preimage (continuous_const_mul γ⁻¹)).mem_nhds (by simp))] with δ h
    exact inv_smul_eq_iff.1 ((mul_smul ..).symm.trans h)
  by_cases top : V = ⊤
  · refine ⟨w γ, smul_valuationSubring_eq_iff.2 fun y => ?_⟩
    obtain ⟨δ, fix, eq, h₁, h₂⟩ := (hw.and ((near y).and ((limit y).and (limit (γ • y - y)⁻¹)))).exists
    have lt := Z.valuation_sub_lt_one fix (h₁.1 (top.ge trivial))
    rw [eq, AnabelianReciprocityLaw.Layers.Places.valuation_lt_one_iff, sub_eq_zero] at lt
    rw [lt.resolve_right (not_not.2 (h₂.1 (top.ge trivial)))]
  · refine ⟨⟨V, top, const⟩, smul_valuationSubring_eq_iff.2 fun y => ?_⟩
    obtain ⟨δ, fix, eq, h₁, h₂⟩ := (hw.and ((near y).and ((limit y).and (limit (γ • y))))).exists
    exact h₁.trans ((eq ▸ smul_valuationSubring_eq_iff.1 fix y).trans h₂.symm)

theorem smul_root {w : Place k Z.E} {γ : G} (hγ : γ • w.ring = w.ring) {n : ℕ} (hn : 0 < n) {r u : Z.E}
    (h : γ • r ^ n = r ^ n) (hu : γ • u = u) (hv : w.ring.valuation r = w.ring.valuation u) : γ • r = r := by
  obtain rfl | h0 := eq_or_ne r 0
  · simp
  have hk : IsAlgebraic k (γ • r / r) := .of_pow hn <| by
    rw [div_pow, ← smul_pow', h, div_self (pow_ne_zero n h0)]
    exact isAlgebraic_one
  have h₁ : w.ring.valuation (r / u) = 1 := by rw [map_div₀, ← hv, div_self (by simpa)]
  have h₂ := Z.valuation_sub_lt_one hγ (w.ring.mem_of_valuation_le_one _ h₁.le)
  rw [smul_div₀', hu, ← div_mul_div_cancel₀ (a := γ • r) h0, ← sub_one_mul, map_mul, h₁, mul_one,
    AnabelianReciprocityLaw.Layers.Places.valuation_lt_one_iff, sub_eq_zero, div_eq_one_iff_eq h0] at h₂
  exact h₂.resolve_right (not_not.2 (AnabelianReciprocityLaw.Layers.Places.mem_of_isAlgebraic w.algebraMap_mem (hk.sub isAlgebraic_one).inv))

theorem exists_isLevel [NeZero p] (H : Subgroup G) [normal : H.Normal]
    (generated : ∀ U : OpenSubgroup G, (∀ γ ∈ H, γ ∈ Z.ramified → γ ∈ U) → H ≤ U) :
    ∃ (Z' : RamifiedCover p k G) (φ : Z'.E →ₐ[k] Z.E), IsLevel H φ := by
  obtain ⟨E, _, _, _, φ, h⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : MulSemiringAction G E)
      (φ : E →ₐ[k] Z.E), IsLevel H φ := by
    have : IsInvariantSubfield G (Z.level H).toSubfield := ⟨fun δ y hy => Z.mem_level.2 fun γ hγ => by
      simpa [mul_smul, inv_smul_eq_iff] using Z.mem_level.1 hy _ (normal.conj_mem' γ hγ δ)⟩
    let a : MulSemiringAction G (Z.level H) := IsInvariantSubfield.toMulSemiringAction G (Z.level H).toSubfield
    exact ⟨Z.level H, inferInstance, inferInstance, a, (Z.level H).val, Z.isOpen, fun _ _ => rfl, fun y =>
      Iff.trans (by simp) Z.mem_level⟩
  have : SMulCommClass G k E := ⟨fun γ c z => φ.injective <| show φ _ = φ _ by
    rw [h.map_smul, map_smul, map_smul, h.map_smul, smul_comm]⟩
  refine ⟨⟨E, fun z => ?_, h.trdeg_eq.trans Z.trdeg, fun U => (h.fg_iff rfl).2
    (Z.fg ⟨U ⊔ H, Subgroup.isOpen_mono le_sup_left U.isOpen⟩), fun f hf => ?_⟩, φ, h⟩
  · exact Subgroup.isOpen_mono (fun _ => h.smul_eq_iff.2) (Z.isOpen (φ z))
  have key (w : Place k Z.E) : ∃ u, w.ring.valuation (φ f) = w.ring.valuation (φ u) ^ p :=
    (h.exists_under w).elim fun v hv => (hf v).imp fun u => (valuation_eq_pow_iff hv f u).1
  obtain ⟨r, hr⟩ := Z.exists_root (φ f) fun w => (key w).elim fun _ hu => ⟨_, hu⟩
  obtain ⟨u, rfl⟩ := (h.mem_range r).2 <| generated ⟨stabilizer G r, Z.isOpen r⟩ fun γ hγ ⟨w, hw⟩ => by
    obtain ⟨u, hu⟩ := key w
    rw [hr, map_pow, pow_left_inj₀ zero_le zero_le (NeZero.ne p)] at hu
    exact Z.smul_root hw (NeZero.pos p) (hr ▸ h.smul_eq_iff.1 (h.smul_eq hγ f)) (h.smul_eq_iff.1 (h.smul_eq hγ u)) hu
  exact ⟨u, φ.injective (hr.trans (map_pow φ u p).symm)⟩

end RamifiedCover

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
