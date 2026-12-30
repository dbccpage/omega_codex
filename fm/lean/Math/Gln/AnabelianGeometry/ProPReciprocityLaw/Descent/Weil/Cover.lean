import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Weil.FiniteOrbits

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent.Weil
open Filter Topology IntermediateField Forms.Rigidity Forms.Moduli
open scoped Pointwise

variable {p : ℕ} {G P k₀ k B E : Type} [Group G] [Group P] [TopologicalSpace P] [Field k₀] [Field k] [Field B]
  [Algebra k₀ B] [Field E] [Algebra k E] {ι : k₀ →+* k}

theorem exists_valuation_eq_pow (hp : 0 < p) {φ : B →+* E} (hι : ∀ c, φ (algebraMap k₀ B c) = algebraMap k E (ι c))
    {f : B} (h : ∀ V : ValuationSubring B, V ≠ ⊤ → (∀ c, algebraMap k₀ B c ∈ V) → ∃ u, V.valuation f = V.valuation u ^ p)
    (W : ValuationSubring E) (hW : ∀ c, algebraMap k E c ∈ W) : ∃ u, W.valuation (φ f) = W.valuation u ^ p := by
  obtain rfl | hf := eq_or_ne f 0
  · exact ⟨0, by simp [hp.ne']⟩
  by_cases top : W.comap φ = ⊤
  · have le (a) : W.valuation (φ a) ≤ 1 := W.valuation_le_one ⟨_, top.ge (ValuationSubring.mem_top a)⟩
    refine ⟨1, ?_⟩
    rw [map_one, one_pow]
    exact (le f).antisymm ((W.valuation.one_le_val_iff ((map_ne_zero φ).2 hf)).2 (map_inv₀ φ f ▸ le f⁻¹))
  obtain ⟨u, hu⟩ := h _ top fun c => show φ _ ∈ W from hι c ▸ hW _
  have : (W.comap φ).valuation.IsEquiv (W.valuation.comap φ) := Valuation.isEquiv_iff_val_le_one.2 <|
    (ValuationSubring.valuation_le_one_iff _ _).trans (W.valuation_le_one_iff _).symm
  exact ⟨φ u, by simpa using this.eq_iff.1 (hu.trans (map_pow _ u p).symm)⟩

variable [MulSemiringAction G k]

theorem exists_action [MulSemiringAction G E] [SMulDistribClass G k E] {L : IntermediateField k E}
    (hL : ∀ g : G, ∀ y ∈ L, g • y ∈ L) : ∃ (_ : MulSemiringAction G L) (_ : SMulDistribClass G k L),
      ∀ y : L, y ∈ finiteOrbits G L ↔ y.1 ∈ finiteOrbits G E :=
  have : IsInvariantSubfield G L.toSubfield := ⟨fun g _ => hL g _⟩
  let i : MulSemiringAction G L := IsInvariantSubfield.toMulSemiringAction G L.toSubfield
  ⟨i, ⟨fun g c y => Subtype.ext (smul_distrib_smul g c y.1)⟩,
    fun _ => by simp only [mem_finiteOrbits, Subtype.ext_iff]; rfl⟩

variable [IsAlgClosed k₀] [IsAlgClosed k] [CharZero k] [IsTopologicalGroup P] [CompactSpace P]
  {Y : UniversalCover p k P} [MulSemiringAction G Y.E] [SMulDistribClass G k Y.E]
  (hg : 2 ≤ genus k Y.F) (hF : ∀ g : G, ∀ y ∈ Y.F, g • y ∈ Y.F) (hk : ∀ c, c ∈ finiteOrbits G k ↔ c ∈ Set.range ι)
include hg hF hk

section
variable [MulSemiringAction P B] [SMulCommClass P k₀ B] {φ : B →+* Y.E}
  (hι : ∀ c, φ (algebraMap k₀ B c) = algebraMap k Y.E (ι c)) (hP : ∀ (γ : P) b, φ (γ • b) = γ • φ b)
  (hφ : ∀ y, y ∈ finiteOrbits G Y.E ↔ y ∈ Set.range φ)
include hι hP hφ

theorem exists_isConstantExtension (U : Subgroup P) [IsFunctionField k (Y.level U)]
    (hU : ∀ g : G, ∀ y ∈ Y.level U, g • y ∈ Y.level U) :
    ∃ ε : (FixedPoints.intermediateField U : IntermediateField k₀ B) →+* Y.level U, (∀ b, ε b = φ b) ∧
      IsConstantExtension ι ε ∧ IsFunctionField k₀ (FixedPoints.intermediateField U : IntermediateField k₀ B) := by
  obtain ⟨x, hx, tr⟩ : ∃ x : Y.level U, x.1 ∈ finiteOrbits G Y.E ∧ Transcendental k x := by
    obtain ⟨_, _, h⟩ := exists_action hF
    obtain ⟨x, hx⟩ := Weierstrass.functions_nonempty hg
    exact ⟨inclusion (Y.level_antitone le_top) x, (h x).1 (functions_subset_finiteOrbits hx),
      (isAlgebraic_algHom_iff _ (inclusion_injective _)).not.2 (Weierstrass.transcendental hx)⟩
  obtain ⟨_, _, h⟩ := exists_action hU
  let L : IntermediateField k₀ B := FixedPoints.intermediateField U
  have mem (b) : φ b ∈ Y.level U ↔ b ∈ L := forall_congr' fun γ : U =>
    show γ.1 • φ b = φ b ↔ γ.1 • b = b by rw [← hP, φ.injective.eq_iff]
  let ε : L →+* Y.level U := φ.restrict L _ fun b => (mem b).2
  have hε : IsConstantExtension ι ε := ⟨fun c => Subtype.ext (hι c), top_unique <|
    (adjoin_finiteOrbits ((h x).2 hx) tr).ge.trans <| adjoin.mono _ _ _ fun y hy =>
      let ⟨b, hb⟩ := (hφ y).1 ((h y).1 hy)
      ⟨⟨b, (mem b).1 (hb ▸ y.2)⟩, Subtype.ext hb⟩⟩
  exact ⟨ε, fun _ => rfl, hε, isFunctionField_of_isConstantExtension hε <|
    (trdeg_le hε.map_const (fun c => (hk c).1) fun b => (h _).2 ((hφ _).2 ⟨b, rfl⟩)).trans
      ((isFunctionField_iff _ _).1 ‹_›).2.le⟩

theorem mem_of_smul_valuationSubring_eq [CharZero k₀] (N : OpenNormalSubgroup P)
    (hN : ∀ g : G, ∀ y ∈ Y.level N.toSubgroup, g • y ∈ Y.level N.toSubgroup) {V : ValuationSubring B}
    (hV : ∀ c, algebraMap k₀ B c ∈ V) {a : B} (ha : a ∉ V) (fixed : ∀ γ ∈ N, γ • a = a) {γ : P} (hγ : γ • V = V) :
    γ ∈ N := by
  obtain ⟨ε, coe, hε, _⟩ := exists_isConstantExtension hg hF hk hι hP hφ N.toSubgroup hN
  let L : IntermediateField k₀ B := FixedPoints.intermediateField N.toSubgroup
  let v : Place k₀ L := ⟨V.comap (algebraMap L B),
    fun h => ha (h.ge (ValuationSubring.mem_top ⟨a, fun γ => fixed γ γ.2⟩)), hV⟩
  obtain ⟨w, hw⟩ := hε.exists_over v
  obtain ⟨W, hW⟩ := w.exists_over (Y.level N.toSubgroup).val
  have key (b : B) (hb : φ b ∈ Y.level N.toSubgroup) : φ b ∈ W.ring ↔ b ∈ V := by
    let c : L := ⟨b, fun γ => φ.injective ((hP γ b).trans (hb γ))⟩
    exact (show _ = φ b from coe c) ▸ (hW (ε c)).trans (hw c)
  let W' : Place k Y.E := ⟨γ • W.ring, fun h => W.ne_top (top_unique fun y _ =>
    ValuationSubring.smul_mem_pointwise_smul_iff.1 (h.ge (ValuationSubring.mem_top (γ • y)))),
    fun c => ⟨_, W.algebraMap_mem c, smul_algebraMap γ c⟩⟩
  have same : W'.under (Y.level N.toSubgroup) = w := hε.place_unique (v := v) (fun b => by
    change (ε b).1 ∈ γ • W.ring ↔ b.1 ∈ V
    have := Y.smul_mem_level γ⁻¹ (ε b).2
    rw [coe, ← hP] at this
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, coe, ← hP, key _ this,
      ← ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hγ]) hw
  obtain ⟨δ, hδ, e⟩ := Y.exists_smul_place_eq N.toOpenSubgroup (w := W) (w' := W') fun y hy =>
    (hW ⟨y, hy⟩).trans (same ▸ .rfl)
  rwa [inv_mul_eq_one.1 (Y.unramified W.ring W.ne_top W.algebraMap_mem (γ⁻¹ * δ)
    (by rw [mul_smul, inv_smul_eq_iff]; exact e))]

end

theorem exists_universalCover [T1Space P] (hp : 0 < p) (deck : ∀ γ : P, ∃ g : G, ∀ y : Y.E, g • y = γ • y)
    (stable : ∀ S ∈ 𝓝 (1 : P), ∃ N : OpenNormalSubgroup P, ↑N ⊆ S ∧
      ∀ g : G, ∀ y ∈ Y.level N.toSubgroup, g • y ∈ Y.level N.toSubgroup) :
    ∃ (Z : UniversalCover p k₀ P) (φ : Z.E →+* Y.E) (ρ : G →* Z.E ≃+* Z.E),
      (∀ c, φ (algebraMap k₀ Z.E c) = algebraMap k Y.E (ι c)) ∧ (∀ (γ : P) b, φ (γ • b) = γ • φ b) ∧
      (∀ g b, φ (ρ g b) = g • φ b) ∧ ∀ b, φ b ∈ finiteOrbits G Y.E := by
  have := ι.charZero
  obtain ⟨B, _, _, _, φ, ρ, hι, hP, hρ, hφ⟩ : ∃ (B : Type) (_ : Field B) (_ : Algebra k₀ B) (_ : MulSemiringAction P B)
      (φ : B →+* Y.E) (ρ : G →* B ≃+* B), (∀ c, φ (algebraMap k₀ B c) = algebraMap k Y.E (ι c)) ∧
      (∀ (γ : P) b, φ (γ • b) = γ • φ b) ∧ (∀ g b, φ (ρ g b) = g • φ b) ∧
      ∀ y, y ∈ finiteOrbits G Y.E ↔ y ∈ Set.range φ := by
    have : IsInvariantSubfield P (finiteOrbits G Y.E) :=
      ⟨fun γ y hy => (deck γ).elim fun g h => h y ▸ IsInvariantSubfield.smul_mem g hy⟩
    have mem (c) : algebraMap k Y.E (ι c) ∈ finiteOrbits G Y.E := mem_finiteOrbits.2 <|
      (mem_finiteOrbits.1 ((hk _).2 ⟨c, rfl⟩)).mono fun g h => by rw [← algebraMap.smul', h]
    exact ⟨finiteOrbits G Y.E, inferInstance, (((algebraMap k Y.E).comp ι).codRestrict _ mem).toAlgebra, inferInstance,
      Subfield.subtype _, MulSemiringAction.toRingAut G _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by simp⟩
  have : SMulCommClass P k₀ B := ⟨fun γ c b => φ.injective (by simp [Algebra.smul_def, hP, hι])⟩
  have mem (b) := (hφ _).2 ⟨b, rfl⟩
  have isOpen (b : B) : IsOpen (MulAction.stabilizer P b : Set P) := by
    convert Y.isOpen (φ b) using 2
    ext γ
    simp only [MulAction.mem_stabilizer_iff, ← hP, φ.injective.eq_iff]
  obtain ⟨-, -, -, h⟩ := exists_isConstantExtension hg hF hk hι hP hφ ⊤ hF
  obtain ⟨fg, one⟩ := (isFunctionField_iff _ _).1 h
  refine ⟨⟨B, isOpen, ((trdeg_le hι (fun c => (hk c).1) mem).trans Y.trdeg.le).antisymm
    (one.ge.trans (trdeg_le_of_injective (val _) Subtype.val_injective)), ?_, fun V top hV γ hγ => ?_, fun f hf => ?_⟩,
    φ, ρ, hι, hP, hρ, mem⟩
  · convert essFiniteType_iff.1 fg using 1
    exact SetLike.ext fun b => by simp [FixedPoints.mem_intermediateField_iff]
  · by_contra ne
    obtain ⟨a, ha⟩ := SetLike.exists_not_mem_of_ne_top V top rfl
    obtain ⟨N, le, hN⟩ := stable _ (inter_mem ((isOpen a).mem_nhds (one_smul P a)) (compl_singleton_mem_nhds (Ne.symm ne)))
    exact (le (mem_of_smul_valuationSubring_eq hg hF hk hι hP hφ N hN hV ha (fun _ h => (le h).1) hγ)).2 rfl
  · obtain ⟨u, hu⟩ := Y.exists_root (φ f) fun W _ => exists_valuation_eq_pow hp hι hf W
    obtain ⟨u, rfl⟩ := (hφ u).1 (mem_finiteOrbits_of_pow hp (hu ▸ mem f))
    exact ⟨u, φ.injective (by rw [hu, map_pow])⟩

end MainClauses.AnabelianReciprocity.ProP.Descent.Weil
