import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Weil.Cover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps.Weil
open Filter Topology MulAction Forms.Rigidity Forms.Moduli Descent Descent.Weil
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

variable {p : ℕ} {G K k₀ k B : Type} [Group G] [Field K] [Field k₀] [Field k] [Field B]

theorem valuation_eq_one {E : Type} [Field E] {φ : B →+* E} {W : ValuationSubring E} (h : ∀ b, φ b ∈ W) {b : B}
    (hb : b ≠ 0) : W.valuation (φ b) = 1 :=
  have le (a) : W.valuation (φ a) ≤ 1 := W.valuation_le_one ⟨_, h a⟩
  (le b).antisymm ((W.valuation.one_le_val_iff ((map_ne_zero φ).2 hb)).2 (map_inv₀ φ b ▸ le b⁻¹))

open AnabelianReciprocityLaw.Degeneration.Line in
theorem exists_smul_mem_iff [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MulSemiringAction G B]
    (isOpen : ∀ b : B, IsOpen {γ : G | γ • b = b}) {V W : ValuationSubring B}
    (h : ∀ b, (∀ γ : G, γ • b = b) → (b ∈ V ↔ b ∈ W)) : ∃ γ : G, ∀ b, b ∈ V ↔ γ • b ∈ W := by
  obtain ⟨γ, hγ⟩ := exists_mapsTo isOpen fun b hb => (h b hb).1
  obtain ⟨δ, hδ⟩ := exists_mapsTo isOpen fun b hb => (h b hb).2
  have := smul_valuationSubring_eq_iff.1 <| smul_eq_of_mapsTo isOpen (g := δ * γ) (V := V)
    fun b hb => mul_smul δ γ b ▸ hδ _ (hγ b hb)
  exact ⟨γ, fun b => ⟨hγ b, fun hb => (this b).2 (mul_smul δ γ b ▸ hδ _ hb)⟩⟩

variable {X : Extension K} [Algebra k₀ B] [MulSemiringAction X.Δ B] [SMulCommClass X.Δ k₀ B]

variable (k₀ B) in
def invariants (N : OpenNormalSubgroup X.E) : IntermediateField k₀ B :=
  FixedPoints.intermediateField (geometricPart N).toSubgroup

structure IsForm (ι : k₀ →+* k) (Y : PuncturedCover p X k) (φ : B →+* Y.E) : Prop where
  map_algebraMap : ∀ c, φ (algebraMap k₀ B c) = algebraMap k Y.E (ι c)
  map_smul : ∀ (γ : X.Δ) b, φ (γ • b) = γ • φ b
  deep : ∀ᶠ N in atBot, ∃ ε : invariants k₀ B N →+* Y.level (geometricPart N).toSubgroup,
    (∀ b, ε b = φ b) ∧ IsConstantExtension ι ε ∧ IsFunctionField k₀ (invariants k₀ B N)

variable {ι : k₀ →+* k} {Y : PuncturedCover p X k} {φ : B →+* Y.E}

namespace IsForm
variable (h : IsForm ι Y φ)
include h

theorem isOpen (b : B) : IsOpen (stabilizer X.Δ b : Set X.Δ) := by
  convert Y.isOpen (φ b) using 2
  ext γ
  simp only [mem_stabilizer_iff, ← h.map_smul, φ.injective.eq_iff]

theorem eq_one {γ : X.Δ} (hγ : ∀ b : B, γ • b = b) : γ = 1 := faithfulSMul_iff.1 Y.faithful γ fun y => by
  obtain ⟨N, hy, ε, coe, hε, -⟩ := ((Y.eventually_mem_level y).and h.deep).exists
  exact hε.mem_subfield ((FixedBy.subfield Y.E γ).comap (algebraMap _ Y.E)) (smul_algebraMap γ (A := Y.E))
    (fun b => show γ • (ε b).1 = ε b by rw [coe, ← h.map_smul, hγ]) ⟨y, hy⟩

theorem trdeg_eq_one_and_fg :
    Algebra.trdeg k₀ B = 1 ∧ (FixedPoints.intermediateField X.Δ : IntermediateField k₀ B).FG := by
  obtain ⟨N, -, -, -, hN⟩ := h.deep.exists
  let F : IntermediateField k₀ B := FixedPoints.intermediateField X.Δ
  have : IsGaloisGroup X.Δ F B := ⟨faithfulSMul_iff.2 fun _ => h.eq_one,
    ⟨fun γ c b => (smul_mul' γ c.1 b).trans (congrArg (· * _) (c.2 γ))⟩, ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩⟩
  have := Levels.isGalois F h.isOpen
  let L : IntermediateField F B := FixedPoints.intermediateField (geometricPart N).toSubgroup
  have : IsFunctionField k₀ L := hN
  obtain ⟨fg, one⟩ := (isFunctionField_iff k₀ F).1 (.of_isAlgebraic k₀ F L)
  exact ⟨by rw [← trdeg_add_eq k₀ F, one, trdeg_eq_zero, add_zero], IntermediateField.essFiniteType_iff.1 fg⟩

theorem eventually_exists_under (v : Place k₀ B) :
    ∀ᶠ N : OpenNormalSubgroup X.E in atBot, ∃ u : Place k₀ (invariants k₀ B N), ∀ b, b ∈ u.ring ↔ b.1 ∈ v.ring := by
  obtain ⟨a, ha⟩ := SetLike.exists_not_mem_of_ne_top v.ring v.ne_top rfl
  filter_upwards [eventually_geometricPart_subset ((h.isOpen a).mem_nhds (one_mem _))] with N hN
  exact ⟨⟨v.ring.comap (algebraMap _ B), fun e => ha (e.ge (ValuationSubring.mem_top ⟨a, fun γ => hN γ γ.2⟩)),
    v.algebraMap_mem⟩, fun _ => .rfl⟩

theorem trivial_or_exists_under (w : Place k Y.E) :
    (∀ b, φ b ∈ w.ring) ∨ ∃ v : Place k₀ B, ∀ b, φ b ∈ w.ring ↔ b ∈ v.ring :=
  (eq_or_ne (w.ring.comap φ) ⊤).imp (fun e b => e.ge (ValuationSubring.mem_top b)) fun ne =>
    ⟨⟨_, ne, fun c => show φ _ ∈ w.ring from h.map_algebraMap c ▸ w.algebraMap_mem _⟩, fun _ => .rfl⟩

theorem stabilizer_eq_bot [IsAlgClosed k] {w : Place k Y.E} (hw : ∀ b, φ b ∈ w.ring) : stabilizer X.Δ w.ring = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun γ hγ => h.eq_one fun b => by_contra fun ne =>
    (Y.valuation_sub_lt_one hγ (hw b)).ne <| by rw [← h.map_smul, ← map_sub, valuation_eq_one hw (sub_ne_zero.2 ne)]

variable [IsAlgClosed k₀]

theorem place_unique {v : Place k₀ B} {w w' : Place k Y.E} (hw : ∀ b, φ b ∈ w.ring ↔ b ∈ v.ring)
    (hw' : ∀ b, φ b ∈ w'.ring ↔ b ∈ v.ring) : w = w' := by
  ext y
  obtain ⟨N, hy, ⟨u, hu⟩, ε, coe, hε, _⟩ :=
    ((Y.eventually_mem_level y).and ((h.eventually_exists_under v).and h.deep)).exists
  have same := hε.place_unique (v := u) (w := w.under _) (w' := w'.under _)
    (fun b => show (ε b).1 ∈ w.ring ↔ _ by rw [coe, hw, hu]) fun b => show (ε b).1 ∈ w'.ring ↔ _ by rw [coe, hw', hu]
  exact SetLike.ext_iff.1 (congrArg Place.ring same) ⟨y, hy⟩

theorem stabilizer_eq {v : Place k₀ B} {w : Place k Y.E} (hw : ∀ b, φ b ∈ w.ring ↔ b ∈ v.ring) :
    stabilizer X.Δ w.ring = stabilizer X.Δ v.ring := by
  ext γ
  simp only [mem_stabilizer_iff, smul_valuationSubring_eq_iff]
  refine ⟨fun hγ b => by rw [← hw, hγ, ← h.map_smul, hw], fun hγ y => ?_⟩
  obtain ⟨w', hw' : ∀ y, γ • y ∈ w'.ring ↔ y ∈ w.ring⟩ := w.exists_over (MulSemiringAction.toAlgHom k Y.E γ)
  rw [← hw' y, h.place_unique (w' := w') hw <| (MulAction.surjective γ).forall.2 fun b => by
    rw [h.map_smul, hw', hw, hγ]]

theorem exists_pow_eq (hp : 0 < p) {f : B} (hf : ∀ v : Place k₀ B, stabilizer X.Δ v.ring = ⊥ →
    ∃ u, v.ring.valuation f = v.ring.valuation u ^ p) : ∃ u, φ f = u ^ p := by
  obtain rfl | ne := eq_or_ne f 0
  · exact ⟨0, by simp [hp.ne']⟩
  refine Y.exists_root _ fun w free => ?_
  obtain hw | ⟨v, hw⟩ := h.trivial_or_exists_under w
  · exact ⟨1, by rw [valuation_eq_one hw ne, map_one, one_pow]⟩
  obtain ⟨u, hu⟩ := hf v (h.stabilizer_eq hw ▸ free)
  have := Universal.isEquiv_comap v.ring.valuation w.ring φ fun b => (v.ring.valuation_le_one_iff b).trans (hw b).symm
  exact ⟨φ u, by simpa using this.eq_iff.1 (hu.trans (map_pow _ u p).symm)⟩

variable [CharZero k]

theorem exists_over (v : Place k₀ B) : ∃ w : Place k Y.E, ∀ b, φ b ∈ w.ring ↔ b ∈ v.ring := by
  have := ι.charZero
  obtain ⟨N, ⟨u, hu⟩, ε, coe, hε, _⟩ := ((h.eventually_exists_under v).and h.deep).exists
  obtain ⟨u', hu'⟩ := hε.exists_over u
  obtain ⟨w, hw⟩ := u'.exists_over (Y.level _).val
  have := Levels.compactSpace_openSubgroup (geometricPart N).toOpenSubgroup
  obtain ⟨γ, hγ⟩ := exists_smul_mem_iff (G := (geometricPart N).toSubgroup) (V := w.ring.comap φ) (W := v.ring)
    (fun b => (h.isOpen b).preimage continuous_subtype_val) fun b hb =>
      (iff_of_eq (congrArg (· ∈ w.ring) (coe ⟨b, hb⟩).symm)).trans ((hw _).trans ((hu' _).trans (hu _)))
  obtain ⟨w', hw'⟩ := w.exists_over (MulSemiringAction.toAlgHom k Y.E γ.1)
  exact ⟨w', (MulAction.surjective γ.1).forall.2 fun b => h.map_smul γ b ▸ (hw' _).trans (hγ b)⟩

variable [IsAlgClosed k]

theorem mem_cuspGroups (I : Subgroup X.E) :
    I ∈ X.cuspGroups ↔ I ≠ ⊥ ∧ ∃ v : Place k₀ B, (stabilizer X.Δ v.ring).map X.Δ.subtype = I := by
  refine (Y.mem_cuspGroups I).trans <| and_congr_right fun ne =>
    ⟨fun ⟨w, e⟩ => ?_, fun ⟨v, e⟩ => (h.exists_over v).imp fun w hw => by rw [h.stabilizer_eq hw, e]⟩
  obtain hw | ⟨v, hw⟩ := h.trivial_or_exists_under w
  · exact absurd (by rw [← e, h.stabilizer_eq_bot hw, Subgroup.map_bot]) ne
  · exact ⟨v, by rw [← h.stabilizer_eq hw, e]⟩

def toPuncturedCover (hp : 0 < p) (root : ∀ u, u ^ p ∈ Set.range φ → u ∈ Set.range φ) : PuncturedCover p X k₀ where
  E := B
  faithful := faithfulSMul_iff.2 fun _ => h.eq_one
  isOpen := h.isOpen
  trdeg := h.trdeg_eq_one_and_fg.1
  fg := h.trdeg_eq_one_and_fg.2
  mem_cuspGroups := h.mem_cuspGroups
  exists_root f hf := by
    obtain ⟨u, hu⟩ := h.exists_pow_eq hp hf
    obtain ⟨u, rfl⟩ := root u ⟨f, hu⟩
    exact ⟨u, φ.injective (by rw [hu, map_pow])⟩

end IsForm

variable [IsAlgClosed k₀] [IsAlgClosed k] [CharZero k] [MulSemiringAction G k] [MulSemiringAction G Y.E]
  [SMulDistribClass G k Y.E] (hg : ∀ᶠ N in atBot, 2 ≤ genus k (Y.level (geometricPart N).toSubgroup))
  (stable : ∀ N (g : G), ∀ y ∈ Y.level (geometricPart N).toSubgroup, g • y ∈ Y.level (geometricPart N).toSubgroup)
  (hk : ∀ c, c ∈ finiteOrbits G k ↔ c ∈ Set.range ι)
include hg stable hk

theorem isForm_of_finiteOrbits (hι : ∀ c, φ (algebraMap k₀ B c) = algebraMap k Y.E (ι c))
    (hΔ : ∀ (γ : X.Δ) b, φ (γ • b) = γ • φ b) (hφ : ∀ y, y ∈ finiteOrbits G Y.E ↔ y ∈ Set.range φ) : IsForm ι Y φ := by
  refine ⟨hι, hΔ, hg.mono fun N hN => ?_⟩
  obtain ⟨_, _, h⟩ := exists_action (stable N)
  obtain ⟨x, hx⟩ := Weierstrass.functions_nonempty hN
  have mem (b) : φ b ∈ Y.level (geometricPart N).toSubgroup ↔ b ∈ invariants k₀ B N := forall_congr' fun γ =>
    show γ.1 • φ b = φ b ↔ γ.1 • b = b by rw [← hΔ, φ.injective.eq_iff]
  let ε : invariants k₀ B N →+* Y.level (geometricPart N).toSubgroup := φ.restrict _ _ fun b => (mem b).2
  have hε : IsConstantExtension ι ε := ⟨fun c => Subtype.ext (hι c), top_unique <|
    (adjoin_finiteOrbits (G := G) (functions_subset_finiteOrbits hx) (Weierstrass.transcendental hx)).ge.trans <|
      IntermediateField.adjoin.mono _ _ _ fun y hy =>
        let ⟨b, hb⟩ := (hφ y).1 ((h y).1 hy)
        ⟨⟨b, (mem b).1 (hb ▸ y.2)⟩, Subtype.ext hb⟩⟩
  exact ⟨ε, fun _ => rfl, hε, isFunctionField_of_isConstantExtension hε <|
    (trdeg_le hε.map_const (fun c => (hk c).1) fun b => (h _).2 ((hφ _).2 ⟨b, rfl⟩)).trans (Y.trdeg_level _).le⟩

theorem exists_puncturedCover (hp : 0 < p) (deck : ∀ γ : X.Δ, ∃ g : G, ∀ y : Y.E, g • y = γ • y) :
    ∃ (Z : PuncturedCover p X k₀) (φ : Z.E →+* Y.E) (ρ : G →* Z.E ≃+* Z.E),
      IsForm ι Y φ ∧ (∀ g b, φ (ρ g b) = g • φ b) ∧ ∀ b, φ b ∈ finiteOrbits G Y.E := by
  obtain ⟨B, _, _, _, φ, ρ, hι, hΔ, hρ, hφ⟩ : ∃ (B : Type) (_ : Field B) (_ : Algebra k₀ B) (_ : MulSemiringAction X.Δ B)
      (φ : B →+* Y.E) (ρ : G →* B ≃+* B), (∀ c, φ (algebraMap k₀ B c) = algebraMap k Y.E (ι c)) ∧
      (∀ (γ : X.Δ) b, φ (γ • b) = γ • φ b) ∧ (∀ g b, φ (ρ g b) = g • φ b) ∧
      ∀ y, y ∈ finiteOrbits G Y.E ↔ y ∈ Set.range φ := by
    have : IsInvariantSubfield X.Δ (finiteOrbits G Y.E) :=
      ⟨fun γ y hy => (deck γ).elim fun g h => h y ▸ IsInvariantSubfield.smul_mem g hy⟩
    have mem (c) : algebraMap k Y.E (ι c) ∈ finiteOrbits G Y.E := mem_finiteOrbits.2 <|
      (mem_finiteOrbits.1 ((hk _).2 ⟨c, rfl⟩)).mono fun g h => by rw [← algebraMap.smul', h]
    exact ⟨finiteOrbits G Y.E, inferInstance, (((algebraMap k Y.E).comp ι).codRestrict _ mem).toAlgebra, inferInstance,
      Subfield.subtype _, MulSemiringAction.toRingAut G _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by simp⟩
  have : SMulCommClass X.Δ k₀ B := ⟨fun γ c b => φ.injective (by simp [Algebra.smul_def, hΔ, hι])⟩
  have h := isForm_of_finiteOrbits hg stable hk hι hΔ hφ
  exact ⟨h.toPuncturedCover hp fun u hu => (hφ u).1 (mem_finiteOrbits_of_pow hp ((hφ _).2 hu)), φ, ρ, h, hρ,
    fun b => (hφ _).2 ⟨b, rfl⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Cusps.Weil
