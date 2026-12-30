import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ProPExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Example
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open IntermediateField
abbrev MdT : Type 1 := ∀ (p : ℕ) [Fact p.Prime] (K Q E : Type) [Field K] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E], (Q →* E) → (E → ℤ_[p]) → Prop
def HigherDimensionalExampleExists (S : MdT) (b : Prop) (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  ∃ (K Ω Q E : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (_ : Algebra.IsAlgebraic L Ω)
    (A : Finset Ω) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q) (_ : Group E)
    (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (j : Q →* E) (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω))
    (φ : (Ω ≃ₐ[L] Ω) →* E), Algebra.trdeg K L = 1 + n ∧ (b → ¬ Function.Surjective φ) ∧
    (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ Continuous j ∧ Function.Injective j ∧ π.ker = j.range ∧
    L = adjoin K A ∧ algebraicClosure K L = ⊥ ∧ Continuous φ ∧ IsOpen (φ.range : Set E) ∧ (∀ s c, (π (φ s) c : Ω) = s c) ∧
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) ∧
    S p K Q E j fun g => (cyclotomicCharacter _ p (π g).toRingEquiv : ℤ_[p]ˣ)
theorem exists_curve_embedding_higher_trdeg {S S' : MdT} (h : VarietyExtensionTheorem S') (w : ∀ p i K Q E a b c d e j χ, @S p i K Q E a b c d e j χ → @S' p i K Q E a b c d e j χ) {b p} [Fact p.Prime] {n} (h2 : p ≠ 2) (m : HigherDimensionalExampleExists S b p n) :
    ∃ (K Ω Ω' : Type) (_ : Field K) (_ : Field Ω) (_ : Algebra K Ω) (_ : Field Ω') (_ : Algebra K Ω') (L : IntermediateField K Ω) (M : IntermediateField K Ω') (D : _),
      Algebra.trdeg K L = 1 + n ∧ Cv M D ∧ Nonempty (M →ₐ[K] L) := by
  obtain ⟨K, Ω, Q, E, _, _, _, _, _, L, _, A, _, _, _, _, _, _, _, _, _, j, π, φ, d, -, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := m
  obtain ⟨Ω', _, _, _, M, D, i, e, c, -, -, -, -, f, -⟩ := h p K Ω Q E L A j π φ h2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (w _ _ _ _ _ _ _ _ _ _ _ _ a11)
  exact ⟨K, Ω, Ω', _, _, _, _, _, L, M, D, d, c, ⟨f⟩⟩

theorem higherDimensionalExampleExists_of_extension {S : MdT} {b : Prop} {p : ℕ} [Fact p.Prime] (n : ℕ) {K Θ Q E : Type} [Field K] [CharZero K] [Field Θ] [Algebra K Θ] [IsAlgClosed Θ]
    {M : IntermediateField K Θ} {C} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : Q →* E} {ψ : (Θ ≃ₐ[M] Θ) →* E} (cv : Cv M C)
    (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (j1 : Continuous j) (j2 : Function.Injective j) (j3 : j.range.Normal) (f1 : Continuous ψ)
    (e1 : j.range ⊔ ψ.range = ⊤) (e2 : j.range.comap ψ = Ge M) (f2 : IsOpen (ψ.range : Set E)) (f3 : ∀ s ∈ MaxProPUnramifiedKernel M C p, ψ s.1 = 1)
    (hb : b → ¬ Function.Surjective ψ) (hS : ∀ χ : E → ℤ_[p], (∀ x s, χ (j x * ψ s) = (cyclotomicCharacter Θ p s.toRingEquiv : ℤ_[p]ˣ)) → S p K Q E j χ) :
    HigherDimensionalExampleExists S b p n := by
  classical
  have ⟨⟨S0, m⟩, d, bt, _, fc⟩ := cv
  choose c hc using fun W : ValuationSubring M => show ∃ c, c ∈ W → W = ⊤ from (em (W = ⊤)).elim (fun e => ⟨0, fun _ => e⟩) fun e =>
    (not_forall.1 fun o => e (top_unique fun x _ => o x)).imp fun _ o => (absurd · o)
  obtain ⟨Ω, _, _, t, _, tb⟩ := mvX Θ n
  let := ((algebraMap Θ Ω).comp (algebraMap K Θ)).toAlgebra
  have : IsScalarTower K Θ Ω := .of_algebraMap_eq fun _ => rfl
  let T := S0 ∪ fc.toFinset.image fun W => (c W).1
  obtain ⟨L, hL⟩ : ∃ L, L = adjoin K (algebraMap Θ Ω '' (T : Set Θ) ∪ Set.range t) := ⟨_, rfl⟩
  obtain ⟨_, ρ, r0, r1, r2, r3⟩ := mvS tb (S := T) (M := M) (le_antisymm (adjoin_le_iff.2 fun x o => (Finset.mem_union.1 o).elim (fun o => m.le (subset_adjoin _ _ o))
    fun o => let ⟨W, _, e⟩ := Finset.mem_image.1 o; e ▸ (c W).2) (m.ge.trans (adjoin.mono _ _ _ Finset.subset_union_left))) hL
  obtain ⟨e, he⟩ := mvE (K := K) (Θ := Θ) (Ω := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero Θ := charZero_of_injective_algebraMap (algebraMap K Θ).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  let f := (QuotientGroup.mk' j.range).comp (ψ.comp ρ)
  have dec : ∀ g, ∃ x s, g = j x * ψ (ρ s) := fun g => by
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨u, rfl⟩, h⟩ := Subgroup.mem_sup_of_normal_left.1 (e1.ge (Subgroup.mem_top g))
    obtain ⟨s, rfl⟩ := r2 u
    exact ⟨x, s, h.symm⟩
  have q1 : ∀ x, QuotientGroup.mk' j.range (j x) = 1 := fun x => (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩
  have fs : Function.Surjective f := (QuotientGroup.mk'_surjective _).forall.2 fun g => by
    obtain ⟨x, s, rfl⟩ := dec g
    exact ⟨s, by rw [map_mul, q1, one_mul]; rfl⟩
  have fk : ∀ s, ψ (ρ s) ∈ j.range ↔ restrictToConstants L s = 1 := fun s => by
    rw [← Subgroup.mem_comap, e2, hs_mem]
    refine ⟨fun h => AlgEquiv.ext (e.surjective.forall.2 fun x => Subtype.ext ?_), fun h x hx => (algebraMap Θ Ω).injective ?_⟩
    · show s (e x) = e x
      rw [he, ← r3, h _ (mem_algebraicClosure_iff.1 x.2)]
    · rw [r3, ← he ⟨x, mem_algebraicClosure_iff.2 hx⟩]
      exact congrArg Subtype.val (DFunLike.congr_fun h _)
  obtain ⟨π0, p0⟩ : ∃ π0 : _ →* _, ∀ s, π0 (f s) = restrictToConstants L s := ⟨f.liftOfSurjective fs ⟨restrictToConstants L, fun s h => (fk s).1 ((QuotientGroup.eq_one_iff _).1 h)⟩,
    fun s => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ s⟩
  let π := π0.comp (QuotientGroup.mk' j.range)
  have p1 : ∀ s, π (ψ (ρ s)) = restrictToConstants L s := p0
  have p2 : ∀ x, π (j x) = 1 := fun x => by rw [MonoidHom.comp_apply, q1, map_one]
  have rg : (ψ.comp ρ).range = ψ.range := by rw [MonoidHom.range_comp, ρ.range_eq_top.2 r2, ← MonoidHom.range_eq_map]
  refine ⟨K, Ω, Q, E, _, ‹_›, _, _, ‹_›, L, ‹_›, T.image (algebraMap Θ Ω) ∪ Finset.univ.image t, _, _, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, j, π, ψ.comp ρ,
    d ▸ r0, fun o u => hb o (Function.Surjective.of_comp (g := ρ) u), hP, j1, j2, SetLike.ext fun g => ?_, by simp [hL], bot_unique fun z hz => ?_, f1.comp r1, rg ▸ f2,
    fun s c => by rw [show π ((ψ.comp ρ) s) = _ from p1 s]; rfl, fun V v1 v2 s v3 => ?_, hS _ fun x u => ?_⟩
  · obtain ⟨x, s, rfl⟩ := dec g
    rw [MonoidHom.mem_ker, map_mul, p2, one_mul, p1, ← fk, mul_mem_cancel_left (show j x ∈ j.range from ⟨x, rfl⟩)]
  · have : IsGalois K (algebraicClosure K Θ) := {}
    obtain ⟨y, hy⟩ := e.surjective ⟨z, mem_algebraicClosure_iff.2 (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hz))⟩
    have hz : algebraMap Θ Ω y = z := (he y).symm.trans (congrArg Subtype.val hy)
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) y).2 fun σ => by
      obtain ⟨u, rfl⟩ := restrictToConstants_surjective₂ M bt σ
      obtain ⟨s, rfl⟩ := r2 u
      exact Subtype.ext ((algebraMap Θ Ω).injective ((r3 s y).trans (by rw [hz]; exact s.commutes z)))
    exact ⟨c, Subtype.ext (by rw [← hz, ← hc]; rfl)⟩
  · have i : ∀ x ∈ V.comap (algebraMap Θ Ω), (V.comap (algebraMap Θ Ω)).valuation (ρ s x - x) < 1 := fun x w => by
      have := v3 _ w
      rw [← r3, ← map_sub, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀] at this
      rwa [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    have f : ∀ x ∈ V.comap (algebraMap Θ Ω), (ρ s x - x)⁻¹ ∈ V.comap (algebraMap Θ Ω) → ρ s x = x := fun x w u => sub_eq_zero.1
      (((ValuationSubring.mem_nonunits_iff_or _).1 ((ValuationSubring.mem_nonunits_iff _).2 (i x w))).resolve_right (· u))
    have al : ∀ x, IsAlgebraic K x → x ∈ V.comap (algebraMap Θ Ω) := fun x w => mem_valuationSubring_of_isIntegral_base (V.comap (algebraMap Θ Ω)) v1 w.isIntegral
    by_cases w : V.comap (algebraMap Θ Ω) = ⊤
    · rw [MonoidHom.comp_apply, show ρ s = 1 from AlgEquiv.ext fun x => f x (w.ge trivial) (w.ge trivial), map_one]
    exact f3 ⟨ρ s, fun x => f x (al _ x.2) (al _ ((IsAlgebraic.algHom ((ρ s).restrictScalars K).toAlgHom x.2).sub x.2).inv)⟩ (Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ ⟨w, al⟩ (fun q => w
      (top_unique fun x _ => mem_valuationSubring_of_isIntegral_base (K := M) (V.comap (algebraMap Θ Ω)) (fun y => (hc ((V.comap (algebraMap Θ Ω)).comap (algebraMap M Θ)) (v2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (fc.mem_toFinset.2 q))))))).ge (ValuationSubring.mem_top y)) (Algebra.IsIntegral.isIntegral x))) _ i)
  · obtain ⟨s, rfl⟩ := r2 u
    rw [map_mul, p2, one_mul, p1, ← CurvesBelowTowersStatements.chi_eq p (algebraMap _ Ω) (restrictToConstants L s).toRingEquiv s.toRingEquiv fun _ => rfl,
      CurvesBelowTowersStatements.chi_eq p (algebraMap Θ Ω) (ρ s).toRingEquiv s.toRingEquiv (r3 s)]

def SurfaceExtensionCondition (g : ℕ) : MdT := fun p _ K Q E _ _ _ _ _ j χ => IsSubPadic p K ∧ ∃ a b : Fin g → Q, IsProPSurfaceGroup p a b ∧ ∀ (s : E) (c : Q → Q), (∀ x, j (c x) = s * j x * s⁻¹) →
  ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (c ∘ a) (c ∘ b) l m = χ s * om p a b l m
def FreeSubPadicExampleCondition (r : ℕ) : MdT := fun p _ K Q E _ _ _ _ _ j χ => (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ IsSubPadic p K ∧ ∃ a : Fin r → Q, IsFreeProPOn₃ p a ∧
  ∀ N : OpenSubgroup Q, ∃ (O : Subgroup Q) (w : ℕ) (U : OpenSubgroup E), O ≤ N ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal ∧ O.index * (r - 1) + 1 ≤ 2 * w ∧
    ∀ s ∈ U, ∀ c : Q → Q, (∀ x, j (c x) = s * j x * s⁻¹) → ActsOnExteriorPowerBy p O (O.index * (r - 1) + 1) c (χ s ^ w)
def SurfaceExampleCondition (g : ℕ) : MdT := fun p _ K Q _ _ _ _ _ _ _ _ => (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ ∃ a b : Fin g → Q, IsProPSurfaceGroup p a b
def HigherDimensionalExamplesAllTypes : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ), p ≠ 2 → 2 ≤ g → HigherDimensionalExampleExists (SurfaceExtensionCondition g) True p n ∧ HigherDimensionalExampleExists (FreeSubPadicExampleCondition g) False p n ∧ HigherDimensionalExampleExists (SurfaceExampleCondition g) False p n

theorem higherDimensionalExamplesAllTypes_holds : HigherDimensionalExamplesAllTypes := by
  intro p hp g n h2 hg
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K, Ω, Q, E, _, _, _, _, _, L, C, _, _, _, _, _, _, _, _, _, a, b, j, φ, o, cv, sf, hP, j1, j2, j3, f1, e1, e2, f2, f3, sp, h⟩ := memip_main p g h2 hg
    refine higherDimensionalExampleExists_of_extension n cv hP j1 j2 j3 f1 e1 e2 f2 f3 (fun _ => o) fun χ x => ⟨sp, a, b, sf, fun s c hc l m l1 m1 => ?_⟩
    obtain ⟨_, ⟨q, rfl⟩, _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (e1.ge (Subgroup.mem_top s))
    rw [x, ← h u (fun y => q⁻¹ * c y * q) (fun y => by simp [hc, mul_assoc]) l m l1 m1]
    simp [om]
  · by_contra v
    refine FreeGroupTowers.freeProPExtensionExample_holds p g hp.out h2 hg ?_
    rintro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ _ cv fe hP j1 j2 j3 f1 e1 e2 f2 f3 rfl rfl sp fg ι - - - hd
    refine (v (higherDimensionalExampleExists_of_extension n cv hP j1 j2 j3 f1 e1 e2 f2 f3 False.elim fun χ x => ⟨fg, sp, a, fe, fun N => ?_⟩)).elim
    obtain ⟨O, w, U, o1, o2, o3, o4, o5⟩ := hd N
    have := cv.2.2.2.1
    have := isGalois_of_isAlgClosed_of_charZero L
    have rc : Continuous φ.rangeRestrict := f1.subtype_mk _
    have ro := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (rc.isClosedMap.isQuotientMap rc φ.rangeRestrict_surjective)).isOpenMap
    refine ⟨O, w, ⟨U.toSubgroup.map φ, (f2.isOpenMap_subtype_val.comp ro) _ U.isOpen⟩, o1, o2, o3, o4.le, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ c hc
    have := x 1 s
    rw [map_one, one_mul] at this
    exact this ▸ o5 s hs trivial c hc
  · by_contra v
    refine cm_IM p g hp.out h2 hg ?_
    rintro p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h _ cv sf qt rfl rfl nf
    have := cv.2.2.2.1
    have := isGalois_of_isAlgClosed_of_charZero L
    obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt L qt
    obtain ⟨E, _, _, _, _, j, φ, k1, k2, k3, k4, k5, k6, k7, k8, -⟩ := exists_extensionGroup_of_quotient (Ge L) (Ge_normal₃ L) (isClosed_Ge L) h qt.1 qt.2.1 qt.2.2.2 (MonoidHom.id _)
      continuous_id (by rw [MonoidHom.range_eq_top.2 Function.surjective_id]; exact isOpen_univ)
    obtain ⟨s, hs⟩ := intermediateField_fg_of_finiteDimensional (⊤ : IntermediateField ℚ K)
    refine (v (higherDimensionalExampleExists_of_extension n cv (exists_index_openSubgroup_eq_pow_of_proP hp.out hP) k1 k2 k3 k4 k5 (k6.trans (Subgroup.comap_id _)) k7 (fun s o => k8 _ s (qt.2.2.1 o) rfl) False.elim
      fun _ _ => ⟨⟨s, top_unique fun x _ => ?_⟩, a, b, sf⟩)).elim
    exact (adjoin_le_iff (T := (Subfield.closure (s : Set K)).toIntermediateField fun c => by simp).2 Subfield.subset_closure) (hs.ge mem_top)

example (de : SurfaceExtensionSubPadic) (ds : FreeSubPadicVarietyExtension) (dg : ExtensionFinitelyGeneratedField) (p : ℕ) [Fact p.Prime] (g n : ℕ) (h2 : p ≠ 2) (hg : 2 ≤ g) : True := by
  obtain ⟨a, b, c⟩ := higherDimensionalExamplesAllTypes_holds p g n h2 hg
  have := exists_curve_embedding_higher_trdeg de (fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨h.1, g, h.2⟩) h2 a
  have := exists_curve_embedding_higher_trdeg ds (fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨h.2.1, g, h.2.2⟩) h2 b
  have := exists_curve_embedding_higher_trdeg dg (fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨h.1, .inr ⟨g, h.2.2.imp fun _ o => o.1⟩⟩) h2 b
  have := exists_curve_embedding_higher_trdeg dg (fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨h.1, .inl ⟨g, h.2⟩⟩) h2 c
  trivial
end ProPGrothendieck.HigherDimensionalSources
