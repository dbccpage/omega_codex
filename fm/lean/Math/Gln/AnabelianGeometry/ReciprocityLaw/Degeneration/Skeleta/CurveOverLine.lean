import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.CurveGroups
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Curve
open Filter Topology Function MulAction Pointwise IntermediateField Layers.Places Weights.CurvePlace

theorem isGalois_of_isAlgClosed {K Ω : Type} [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] (h : Algebra.IsAlgebraic K Ω) : IsGalois K Ω :=
  have : IsAlgClosure K Ω := ⟨inferInstance, h⟩
  inferInstance

section
variable (k Ω : Type) [Field k] [Field Ω] [Algebra (RatFunc k) Ω]

def coordinate : Ω := algebraMap (RatFunc k) Ω RatFunc.X

variable {k} [Algebra k Ω]

def placesOver (D : Finset k) : Set (ValuationSubring Ω) :=
  {V | IsPlace k V ∧ (coordinate k Ω ∉ V ∨ ∃ a ∈ D, V.valuation (coordinate k Ω - algebraMap k Ω a) < 1)}

variable {Ω} [IsScalarTower k (RatFunc k) Ω]

theorem ratFunc_mem (S : Subfield Ω) (hk : ∀ c, algebraMap k Ω c ∈ S) (ht : coordinate k Ω ∈ S)
    (f : RatFunc k) : algebraMap _ Ω f ∈ S :=
  have le : k⟮RatFunc.X⟯ ≤ (S.toIntermediateField hk).comap (IsScalarTower.toAlgHom k (RatFunc k) Ω) :=
    adjoin_simple_le_iff.2 ht
  le (RatFunc.adjoin_X.ge (mem_top (x := f)))

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] in
theorem isPlace_comap (N : Type) [Field N] [Algebra k N] [Algebra N Ω] [IsScalarTower k N Ω]
    [Algebra.IsAlgebraic N Ω] {V : ValuationSubring Ω} :
    IsPlace k (V.comap (algebraMap N Ω)) ↔ IsPlace k V :=
  and_congr (not_congr ⟨fun e => valuationSubring_eq_top N fun m => e.ge (ValuationSubring.mem_top m),
    fun e => e ▸ rfl⟩) (by simp [← IsScalarTower.algebraMap_apply])

end

variable {q : ℕ} [Fact q.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  [Algebra (PadicAlgCl q) Ω] [Algebra (RatFunc (PadicAlgCl q)) Ω]

structure IsLineGroup (π : Gal(Ω/K) →* LocalGalois q) : Prop where
  continuous : Continuous π
  semilinear : ∀ s c, s (algebraMap _ Ω c) = algebraMap _ Ω (π s c)
  fixes : ∀ s : Gal(Ω/K), s (coordinate (PadicAlgCl q) Ω) = coordinate (PadicAlgCl q) Ω
  exists_eq : ∀ (T : Ω ≃+* Ω) (σ : LocalGalois q), (∀ c, T (algebraMap _ Ω c) = algebraMap _ Ω (σ c)) →
    T (coordinate (PadicAlgCl q) Ω) = coordinate (PadicAlgCl q) Ω → ∃ s : Gal(Ω/K), ∀ z, s z = T z

theorem IsLineGroup.isPlace_smul {π : Gal(Ω/K) →* LocalGalois q} (h : IsLineGroup π) (s : Gal(Ω/K))
    {V : ValuationSubring Ω} (hV : IsPlace (PadicAlgCl q) V) : IsPlace (PadicAlgCl q) (s • V) :=
  ⟨fun e => hV.1 (top_unique fun x _ => by simpa using (mem_smul_iff s V (s x)).1 (e.ge trivial)),
    fun c => by simpa only [mem_smul_iff, h.semilinear] using hV.2 _⟩

theorem IsLineGroup.smul_mem_placesOver {π : Gal(Ω/K) →* LocalGalois q} (h : IsLineGroup π)
    {D : Finset (PadicAlgCl q)} (hD : ∀ σ : LocalGalois q, ∀ a ∈ D, σ a ∈ D) (s : Gal(Ω/K))
    (V : ValuationSubring Ω) (hV : V ∈ placesOver Ω D) : s • V ∈ placesOver Ω D := by
  refine ⟨h.isPlace_smul s hV.1, hV.2.imp (by simp [mem_smul_iff, h.fixes]) fun ⟨a, ha, e⟩ =>
    ⟨_, hD (π s) a ha, ?_⟩⟩
  rwa [valuation_smul_lt_one_iff, map_sub, h.fixes, ← h.semilinear, s.symm_apply_apply]

theorem exists_stable_superset (D₀ : Finset (PadicAlgCl q)) :
    ∃ D, D₀ ⊆ D ∧ ∀ σ : LocalGalois q, ∀ a ∈ D, σ a ∈ D := by
  have fin := D₀.finite_toSet.biUnion fun a _ => (isLocallyConstant_apply (F := ℚ_[q]) a).range_finite
  refine ⟨fin.toFinset, fun a ha => fin.mem_toFinset.2 (Set.mem_biUnion ha ⟨1, rfl⟩), fun σ a ha => ?_⟩
  obtain ⟨b, hb, τ, rfl⟩ := Set.mem_iUnion₂.1 (fin.mem_toFinset.1 ha)
  exact fin.mem_toFinset.2 (Set.mem_biUnion hb ⟨σ * τ, rfl⟩)

variable [IsScalarTower (PadicAlgCl q) (RatFunc (PadicAlgCl q)) Ω]

theorem IsLineGroup.exists_inclusion {π : Gal(Ω/K) →* LocalGalois q} (h : IsLineGroup π) :
    ∃ i : Gal(Ω/RatFunc (PadicAlgCl q)) →* Gal(Ω/K), (∀ γ z, i γ z = γ z) ∧ i.range = π.ker := by
  have const (γ : Gal(Ω/RatFunc (PadicAlgCl q))) := (γ.restrictScalars (PadicAlgCl q)).commutes
  choose i hi using fun γ : Gal(Ω/RatFunc (PadicAlgCl q)) =>
    h.exists_eq γ.toRingEquiv 1 (const γ) (γ.commutes _)
  refine ⟨.mk' i fun a b => AlgEquiv.ext fun z => by simp [hi], hi, le_antisymm ?_ fun s hs => ?_⟩
  · rintro _ ⟨γ, rfl⟩
    exact AlgEquiv.ext fun c => (algebraMap (PadicAlgCl q) Ω).injective
      ((h.semilinear _ c).symm.trans ((hi γ _).trans (const γ c)))
  · refine ⟨.ofRingEquiv (f := s.toRingEquiv) (ratFunc_mem
      (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)) (fun c => (h.semilinear s c).trans ?_) (h.fixes s)),
      AlgEquiv.ext (hi _)⟩
    rw [show π s = 1 from hs]
    rfl

variable [IsGalois (RatFunc (PadicAlgCl q)) Ω]

variable (q Ω) in
theorem exists_isLineGroup [IsAlgClosed Ω] : ∃ (K : Type) (_ : Field K) (_ : Algebra K Ω)
    (_ : IsGalois K Ω) (π : Gal(Ω/K) →* LocalGalois q), IsLineGroup π := by
  let _ : Algebra ℚ_[q] Ω := ((algebraMap (PadicAlgCl q) Ω).comp (algebraMap ℚ_[q] _)).toAlgebra
  have : IsScalarTower ℚ_[q] (PadicAlgCl q) Ω := .of_algebraMap_eq' rfl
  let K := ℚ_[q]⟮coordinate (PadicAlgCl q) Ω⟯
  let t : K := AdjoinSimple.gen ℚ_[q] _
  have : IsGalois K Ω := isGalois_of_isAlgClosed <| isAlgebraic_of_range (RatFunc (PadicAlgCl q)) fun f =>
    mem_algebraicClosure_iff.1 <| ratFunc_mem (algebraicClosure K Ω).toSubfield
      (fun c => mem_algebraicClosure_iff.2
        ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[q]) c).algebraMap.tower_top K))
      ((algebraicClosure K Ω).algebraMap_mem t) f
  obtain ⟨π, hπ⟩ : ∃ π : Gal(Ω/K) →* LocalGalois q,
      ∀ s c, s (algebraMap _ Ω c) = algebraMap _ Ω (π s c) :=
    ⟨(AlgEquiv.restrictNormalHom _).comp (AlgEquiv.restrictScalarsHom ℚ_[q]),
      fun s c => ((s.restrictScalars ℚ_[q]).restrictNormal_commutes _ c).symm⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, π, ?_, hπ, fun s => s.commutes t,
    fun T σ hT ht => ⟨.ofRingEquiv (f := T) fun z => ?_, fun _ => rfl⟩⟩
  · refine continuous_of_isOpen_preimage π (fun c : PadicAlgCl q => stabilizer _ c)
      stabilizer_isOpen_of_isIntegral (fun _ h => AlgEquiv.ext fun c => h c) fun c => ?_
    convert stabilizer_isOpen_of_isIntegral (K := K) (algebraMap _ Ω c) using 1
    ext s
    simp [hπ]
  · exact adjoin_simple_le_iff (K := (RingHom.eqLocusField (T : Ω →+* Ω) (.id Ω)).toIntermediateField
      fun c : ℚ_[q] => (hT _).trans (congrArg _ (σ.commutes c))).2 ht z.2

variable [IsGalois K Ω] {π : Gal(Ω/K) →* LocalGalois q} {L L' : Type} [Fintype L]
  {S : Set (ValuationSubring Ω)} {W : L → ValuationSubring Ω}

theorem IsLineGroup.skeleton_quotient (line : LineSkeleton) (h : IsLineGroup π)
    (ho : IsOpen (Set.range π)) (hW : Represents π.ker W S) (hS : ∀ V ∈ S, IsPlace (PadicAlgCl q) V)
    (infinite : ∃ l, coordinate (PadicAlgCl q) Ω ∉ W l) (finite : ∃ l, coordinate (PadicAlgCl q) Ω ∈ W l)
    (R : Subgroup Gal(Ω/K)) [hn : R.Normal] (hR : IsClosed (R : Set Gal(Ω/K))) (hle : R ≤ π.ker)
    (pro : ∀ y ∈ π.ker, IsProElement q y → y ∈ R)
    (inertia : ∀ V ∉ S, IsPlace (PadicAlgCl q) V → ∀ s ∈ π.ker, s • V = V → s ∈ R) :
    ∃ (B : ProfiniteGrp.{0}) (φ : Gal(Ω/K) →* B) (π₁ : B →* LocalGalois q), Continuous φ ∧
      Surjective φ ∧ φ.ker = R ∧ Continuous π₁ ∧ π₁.comp φ = π ∧
      Nonempty (Skeleton π₁ π₁.ker (fun l => (stabilizer _ (W l)).map φ) (Fintype.card L - 2)) := by
  obtain ⟨N, rfl⟩ : ∃ N : IntermediateField K Ω, N.fixingSubgroup = R :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨R, hR⟩⟩
  have := (InfiniteGalois.normal_iff_isGalois N).1 hn
  obtain ⟨φ, hφ, hs, hker, apply⟩ : ∃ φ : Gal(Ω/K) →* Gal(N/K), Continuous φ ∧ Surjective φ ∧
      φ.ker = N.fixingSubgroup ∧ ∀ s z, (φ s z : Ω) = s z :=
    ⟨_, InfiniteGalois.restrictNormalHom_continuous N, AlgEquiv.restrictNormalHom_surjective Ω,
      N.restrictNormalHom_ker, AlgEquiv.restrictNormalHom_apply N⟩
  have mem {z : Ω} (hz : ∀ s, π s = 1 → s z = z) : z ∈ N :=
    (InfiniteGalois.fixedField_fixingSubgroup N).le fun s => hz s (hle s.2)
  let _ : Algebra (PadicAlgCl q) N := ((algebraMap (PadicAlgCl q) Ω).codRestrict N fun c =>
    mem fun s hs => by rw [h.semilinear, hs, AlgEquiv.one_apply]).toAlgebra
  have : IsScalarTower (PadicAlgCl q) N Ω := .of_algebraMap_eq' rfl
  obtain ⟨t, ht⟩ : ∃ t : N, t = coordinate (PadicAlgCl q) Ω := ⟨⟨_, mem fun s _ => h.fixes s⟩, rfl⟩
  have orbit (g : Gal(N/K)) (V V' : ValuationSubring Ω) :
      g • V.comap (algebraMap N Ω) = V'.comap (algebraMap N Ω) ↔ ∃ s, s • V = V' ∧ φ s = g := by
    have e (s) : φ s • V.comap (algebraMap N Ω) = (s • V).comap (algebraMap N Ω) := by
      ext z
      simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_comap,
        ← map_inv, AlgEquiv.smul_def, IntermediateField.algebraMap_apply, apply]
    refine ⟨fun hg => ?_, fun ⟨s, h1, h2⟩ => h1 ▸ h2 ▸ e s⟩
    obtain ⟨s, rfl⟩ := hs g
    obtain ⟨u, hu⟩ := exists_smul_eq_of_comap_eq ((e s).symm.trans hg) rfl
    refine ⟨u.restrictScalars K * s, (mul_smul _ _ _).trans hu, ?_⟩
    rw [map_mul, mul_eq_right]
    exact hker.ge fun z => u.commutes z
  have stab (V : ValuationSubring Ω) : (stabilizer _ V).map φ = stabilizer _ (V.comap (algebraMap N Ω)) :=
    Subgroup.ext fun g => (orbit g V V).symm
  obtain ⟨π₁, hπ₁, rfl⟩ := exists_factor hφ hs h.continuous (hker.le.trans hle)
  suffices Nonempty (Skeleton π₁ π₁.ker (fun l => (stabilizer _ (W l)).map φ) (Fintype.card L - 2)) from
    ⟨.of Gal(N/K), φ, π₁, hφ, hs, hker, hπ₁, rfl, this⟩
  simp only [stab]
  refine line q _ N L π₁ t _ hπ₁ (hs.range_comp π₁ ▸ ho) ?_ (stabilizer_isOpen_of_isIntegral (K := K))
    (hs.forall.2 fun s c => Subtype.ext ((apply _ _).trans (h.semilinear s c)))
    (fun _ h => AlgEquiv.ext fun z => h z) ?_
    (hs.forall.2 fun s => Subtype.ext ((apply _ _).trans (ht ▸ h.fixes s))) (fun z hz => ?_)
    (fun l => (isPlace_comap N).2 (hS _ (hW.mem l))) (by rwa [← ht] at infinite)
    (by rwa [← ht] at finite) (fun l l' g hg e => ?_) fun V hV => ?_
  · rw [← Subgroup.map_comap_eq_self_of_surjective hs π₁.ker]
    exact isPrimeTo_map hφ (isClosed_singleton.preimage h.continuous) fun y hy p => hker.ge (pro y hy p)
  · rw [← transcendental_algebraMap_iff (algebraMap N Ω).injective, N.algebraMap_apply, ht]
    exact (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X
  · obtain ⟨i, hi, range⟩ := h.exists_inclusion
    obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (z : Ω)).2 fun γ =>
      (hi γ z).symm.trans ((apply _ z).symm.trans (congrArg _ (hz _ (range.le ⟨γ, rfl⟩))))
    obtain ⟨w, hw, e⟩ := ratFunc_mem ((PadicAlgCl q)⟮t⟯.toSubfield.map (algebraMap N Ω))
      (fun c => ⟨_, (PadicAlgCl q)⟮t⟯.algebraMap_mem c, rfl⟩) ⟨t, mem_adjoin_simple_self _ t, ht⟩ f
    exact Subtype.ext (e.trans hf) ▸ hw
  · obtain ⟨s, e', rfl⟩ := (orbit _ _ _).1 e
    exact hW.eq_of_smul l l' s hg e'
  · obtain ⟨V, rfl⟩ := exists_comap_eq (algebraMap N Ω) V
    refine (em (V ∈ S)).imp (fun hVS => ?_) fun hVS g hg e => ?_
    · obtain ⟨l, s, hs, e⟩ := hW.exists_smul V hVS
      exact ⟨l, φ s, hs, (orbit _ _ _).2 ⟨s, e, rfl⟩⟩
    · obtain ⟨s, e', rfl⟩ := (orbit _ _ _).1 e
      exact hker.ge (inertia V hVS ((isPlace_comap N).1 hV) s hg e')

theorem IsLineGroup.skeleton_cover (line : LineSkeleton) (cover : SkeletonCover) (image : SkeletonImage)
    (h : IsLineGroup π) (ho : IsOpen (Set.range π)) (hW : Represents π.ker W S)
    (hS : ∀ V ∈ S, IsPlace (PadicAlgCl q) V) (stable : ∀ s : Gal(Ω/K), ∀ V ∈ S, s • V ∈ S)
    (infinite : ∃ l, coordinate (PadicAlgCl q) Ω ∉ W l) (finite : ∃ l, coordinate (PadicAlgCl q) Ω ∈ W l)
    {H G : Type} [Group H] [TopologicalSpace H] [CompactSpace H] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Finite L']
    {j : H →* Gal(Ω/K)} {F : H →* G} {π' : G →* LocalGalois q} {W' : L' → ValuationSubring Ω}
    (hj : IsOpenEmbedding j) (hF : Continuous F) (hπ' : Continuous π') (comm : ∀ p, π' (F p) = π (j p))
    (hW' : Represents (j.range ⊓ π.ker) W' S) (degree : j.range.relIndex π.ker < q)
    (prime : IsPrimeTo q ((π.ker.comap j).map F))
    (inertia : ∀ V ∉ S, IsPlace (PadicAlgCl q) V → ∀ s ∈ π.ker, s • V = V → s ∈ F.ker.map j) :
    Nonempty (Skeleton π' ((π.ker.comap j).map F) (fun i => ((stabilizer _ (W' i)).comap j).map F)
      (j.range.relIndex π.ker * (Fintype.card L - 2))) := by
  have pro (y) (hy : y ∈ π.ker) (p : IsProElement q y) : y ∈ F.ker.map j := by
    obtain ⟨y, rfl⟩ := p.mem_of_relIndex_lt hj.isOpen_range degree hy
    exact ⟨y, ((p.of_map hj.isInducing).map F hF).eq_one prime ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨B, φ, π₁, hφ, hs, hker, hπ₁, rfl, ⟨T⟩⟩ :=
    h.skeleton_quotient line ho hW hS infinite finite (F.ker.map j).normalCore
      (Subgroup.normalCore_isClosed _ (hj.continuous.isClosedMap _ (isClosed_singleton.preimage hF)))
      ((Subgroup.normalCore_le _).trans <| Subgroup.map_le_iff_le_comap.2 fun p (e : F p = 1) => by
        simp [← comm, e])
      (fun y hy p g => pro _ (π.normal_ker.conj_mem y hy g) (p.conj g))
      fun V hVS hV s hs e g => inertia (g • V) (fun hg => hVS (by simpa using stable g⁻¹ _ hg))
        (h.isPlace_smul g hV) _ (π.normal_ker.conj_mem s hs g) (by simp [mul_smul, e])
  have le := hker.le.trans (Subgroup.normalCore_le _)
  exact skeleton_of_orbits cover image hφ hs hj.continuous hj.isOpen_range hF hπ₁ hπ' comm
    (le.trans (Subgroup.map_le_range _ _)) (fun p hp => (Subgroup.mem_map_iff_mem hj.injective).1 (le hp))
    stable hW hW' T

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Curve
