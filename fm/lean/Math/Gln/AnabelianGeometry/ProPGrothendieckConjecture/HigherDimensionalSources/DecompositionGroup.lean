import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open Polynomial ProPGrothendieck.FinitelyGeneratedFields
open scoped Pointwise

def DC' : Prop :=
  ∀ (K Ω Ω₀ : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω₀] [Algebra K Ω₀] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω]
    (V : ValuationSubring Ω) (r : V →+* Ω₀) (L₀ : IntermediateField K Ω₀),
    Function.Surjective r →
    (∀ k : K, ∃ h : algebraMap K Ω k ∈ V, r ⟨_, h⟩ = algebraMap K Ω₀ k) →
    (∀ y : Ω₀, y ∈ L₀ ↔ ∃ z : V, (z : Ω) ∈ L ∧ r z = y) →
    IsAlgClosed Ω₀ ∧ Algebra.IsAlgebraic L₀ Ω₀ ∧
    ∃ (D : Subgroup (Ω ≃ₐ[L] Ω)) (q : D →* (Ω₀ ≃ₐ[L₀] Ω₀))
      (e : algebraicClosure K Ω₀ ≃ₐ[K] algebraicClosure K Ω),
      (∀ s, s ∈ D ↔ ∀ z, s z ∈ V ↔ z ∈ V) ∧ IsClosed (D : Set (Ω ≃ₐ[L] Ω)) ∧
      Continuous q ∧ Function.Surjective q ∧
      (∀ (s : D) (z w : V), (w : Ω) = (s : Ω ≃ₐ[L] Ω) z → r w = q s (r z)) ∧
      (∀ x, ∃ h : (e x : Ω) ∈ V, r ⟨_, h⟩ = x)

example : DC' ↔ DecompositionGroupSurjective :=
  ⟨fun h K Ω Ω0 _ _ _ _ _ _ _ L _ V r L0 e => h K Ω Ω0 L V r L0 e.1 e.2.1 e.2.2,
   fun h K Ω Ω0 _ _ _ _ _ _ _ L _ V r L0 a b c => h K Ω Ω0 L V r L0 ⟨a, b, c⟩⟩

theorem exists_smul_inducing_residue_aut {G B k : Type} [Group G] [CommRing B] [MulSemiringAction G B] [TopologicalSpace G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] [TopologicalSpace B]
    [DiscreteTopology B] [ContinuousSMul G B] [Field k] (f : B →+* k) (hf : Function.Surjective f)
    (σ : k ≃+* k) (h : ∀ b, (∀ g : G, g • b = b) → σ (f b) = f b) :
    ∃ g : G, ∀ b, f (g • b) = σ (f b) := by
  have : Algebra.IsInvariant (FixedPoints.subring B G) B G := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let u := RingHom.quotientKerEquivOfSurjective hf
  have hu : ∀ b, u (Ideal.Quotient.mk _ b) = f b := fun _ => rfl
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G)
    ((RingHom.ker f).under (FixedPoints.subring B G)) (RingHom.ker f)
    (AlgEquiv.ofRingEquiv (f := (u.trans σ).trans u.symm) (by
      rintro ⟨a⟩
      change u.symm (σ (u (Ideal.Quotient.mk _ a.1))) = Ideal.Quotient.mk _ a.1
      rw [hu, h _ a.2, ← hu, RingEquiv.symm_apply_apply]))
  refine ⟨g, fun b => ?_⟩
  have : Ideal.Quotient.mk _ (g.1 • b) = u.symm (σ (u (Ideal.Quotient.mk _ b))) :=
    DFunLike.congr_fun hg (Ideal.Quotient.mk _ b)
  rw [← hu, this, RingEquiv.apply_symm_apply, hu]

section
variable {Ω k : Type} [Field Ω] [Field k] {V : ValuationSubring Ω} {r : V →+* k}

theorem residue_eq_zero_iff_valuation_lt_one₇ (hr : Function.Surjective r) (z : V) : r z = 0 ↔ V.valuation z < 1 := by
  rw [← V.valuation_lt_one_iff, ← IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective r hr), RingHom.mem_ker]

theorem mem_valuationSubring_of_isIntegral₄ {x : Ω} (hx : IsIntegral V x) : x ∈ V := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

theorem isAlgClosed_residue_of_surjective₂ [IsAlgClosed Ω] (hr : Function.Surjective r) : IsAlgClosed k := by
  refine IsAlgClosed.of_exists_root k fun p hp hi => ?_
  obtain ⟨q, rfl, hd, hq⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts (f := r) p).2 (map_surjective r hr p)) hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q
    (hd ▸ (degree_pos_of_irreducible hi).ne')
  have hV : x ∈ V := mem_valuationSubring_of_isIntegral₄ ⟨q, hq, hx⟩
  refine ⟨r ⟨x, hV⟩, ?_⟩
  have : q.eval ⟨x, hV⟩ = 0 := by
    apply Subtype.val_injective
    have := aeval_algebraMap_apply_eq_algebraMap_eval (A := Ω) (⟨x, hV⟩ : V) q
    exact this.symm.trans hx
  rw [eval_map, eval₂_at_apply, this, map_zero]

variable {F F0 : Type} [Field F] [Field F0] [Algebra F Ω] [Algebra F0 k]

theorem residue_automorphism_lifts_decomposition [IsGalois F Ω] (hr : Function.Surjective r)
    (h : ∀ y, (∃ a, algebraMap F0 k a = y) ↔ ∃ z : V, (∃ a, algebraMap F Ω a = z) ∧ r z = y) :
    Algebra.IsAlgebraic F0 k ∧ ∀ σ : k ≃ₐ[F0] k, ∃ g : Ω ≃ₐ[F] Ω, (∀ z, g z ∈ V ↔ z ∈ V) ∧
      ∀ y, ∃ z z' : V, r z = y ∧ (z' : Ω) = g z ∧ r z' = σ y := by
  set A := V.comap (algebraMap F Ω) with hA
  have hV : V.comap (algebraMap F Ω) = A := rfl
  have : IsInvariantSubring (Ω ≃ₐ[F] Ω) (cjB Ω A) := ⟨fun g _ hx => map_mem_iInf_valuationSubring_over g hx⟩
  let _ : TopologicalSpace (cjB Ω A) := ⊥
  have : DiscreteTopology (cjB Ω A) := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) (cjB Ω A) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := F) (x : Ω)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  have : Algebra.IsInvariant (FixedPoints.subring (cjB Ω A) (Ω ≃ₐ[F] Ω)) (cjB Ω A)
    (Ω ≃ₐ[F] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hB : ∀ x ∈ cjB Ω A, x ∈ V := fun _ hx => mem_iInf_valuationSubring_over_iff.1 hx V hV
  let f : cjB Ω A →+* k := r.comp (Subring.inclusion (S := cjB Ω A) (T := V.toSubring) hB)
  have hf : ∀ b, f b = r ⟨b, hB _ b.2⟩ := fun _ => rfl
  have fx : ∀ b : cjB Ω A, (∀ g : Ω ≃ₐ[F] Ω, g • b = b) → ∃ a, algebraMap F0 k a = f b :=
    fun b hb => (h _).2 ⟨⟨b, hB _ b.2⟩,
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (b : Ω)).2
        fun g => congrArg Subtype.val (hb g), (hf b).symm⟩
  have hi : ∀ b, IsIntegral F0 (f b) := by
    intro b
    obtain ⟨p, hp, e⟩ := (Algebra.IsInvariant.isIntegral_of_profinite
      (A := FixedPoints.subring (cjB Ω A) (Ω ≃ₐ[F] Ω)) (G := Ω ≃ₐ[F] Ω)).1 b
    obtain ⟨q, h1, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap F0 k)
      (p := p.map (f.comp (algebraMap _ _))) ((lifts_iff_coeff_lifts _).2 fun n => by
        rw [coeff_map]; exact fx _ (p.coeff n).2) (hp.map _)
    refine ⟨q, hq, ?_⟩
    rw [← eval_map, h1, eval_map, ← hom_eval₂, e, map_zero]
  let S : Subalgebra F0 k :=
    { f.rangeS with
      algebraMap_mem' := fun a => by
        obtain ⟨z, ⟨c, hc⟩, hz⟩ := (h _).1 ⟨a, rfl⟩
        refine ⟨⟨z, mem_iInf_valuationSubring_over_iff.2 fun U hU => ?_⟩, hz⟩
        rw [← hc, ← ValuationSubring.mem_comap, hU, ValuationSubring.mem_comap, hc]
        exact z.2 }
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := hr y
    obtain ⟨s, hs, h1, h2⟩ := exists_denom_mul_mem_iInf_valuationSubring_over (A := A) V x x.2
    have s0 : f ⟨s, hs⟩ ≠ 0 := fun e => h1 ((residue_eq_zero_iff_valuation_lt_one₇ hr ⟨s, hB _ hs⟩).1 e)
    obtain ⟨t, ht⟩ : (f ⟨s, hs⟩)⁻¹ ∈ S :=
      S.inv_mem_of_algebraic (x := ⟨f ⟨s, hs⟩, ⟨_, rfl⟩⟩) (hi _).isAlgebraic
    refine ⟨t * ⟨_, h2⟩, ?_⟩
    have : f ⟨_, h2⟩ = f ⟨s, hs⟩ * r x := by rw [hf, hf, ← map_mul]; rfl
    rw [map_mul, this, ht, inv_mul_cancel_left₀ s0]
  refine ⟨⟨fun y => ?_⟩, fun σ => ?_⟩
  · obtain ⟨b, rfl⟩ := hs y
    exact (hi b).isAlgebraic
  obtain ⟨g, hg⟩ := exists_smul_inducing_residue_aut (G := Ω ≃ₐ[F] Ω) f hs σ.toRingEquiv fun b hb => by
    obtain ⟨a, ha⟩ := fx b hb
    rw [← ha]; exact σ.commutes a
  have key : ∀ b ∈ cjB Ω A, V.valuation (g b) < 1 ↔ V.valuation b < 1 := by
    intro b hb
    rw [← residue_eq_zero_iff_valuation_lt_one₇ hr ⟨b, hB _ hb⟩, ← residue_eq_zero_iff_valuation_lt_one₇ hr ⟨g b, hB _ (map_mem_iInf_valuationSubring_over g hb)⟩]
    change f (g • ⟨b, hb⟩) = 0 ↔ f ⟨b, hb⟩ = 0
    rw [hg, map_eq_zero]
  refine ⟨g, fun x => ⟨fun hx => ?_, map_mem_valuationSubring_of_valuation_lt_one_imp V V hV g (fun b hb => (key b hb).1) x⟩, fun y => ?_⟩
  · have := map_mem_valuationSubring_of_valuation_lt_one_imp V V hV g.symm
      (fun b hb h => by simpa using (key _ (map_mem_iInf_valuationSubring_over g.symm hb)).2 h) _ hx
    simpa using this
  · obtain ⟨b, rfl⟩ := hs y
    exact ⟨⟨b, hB _ b.2⟩, ⟨g b, hB _ (map_mem_iInf_valuationSubring_over g b.2)⟩, rfl, rfl, hg b⟩

theorem exists_residue_algEquiv_of_stabilizes [Algebra.IsAlgebraic F Ω] (hr : Function.Surjective r)
    (h : ∀ a, ∃ z : V, (∃ a, algebraMap F Ω a = z) ∧ r z = algebraMap F0 k a)
    (s : Ω ≃ₐ[F] Ω) (hs : ∀ z, s z ∈ V ↔ z ∈ V) :
    ∃ σ : k ≃ₐ[F0] k, ∀ z z' : V, (z' : Ω) = s z → r z' = σ (r z) := by
  let t : V →+* V := (s : Ω →+* Ω).restrict V V fun z hz => (hs z).2 hz
  let u : k →+* k := r.liftOfSurjective hr ⟨r.comp t, fun z hz => by
    rw [RingHom.mem_ker, residue_eq_zero_iff_valuation_lt_one₇ hr] at hz
    rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff_valuation_lt_one₇ hr]
    exact (valuation_map_eq_of_stabilizes₂ V s hs z).trans_lt hz⟩
  have hu : ∀ z z' : V, (z' : Ω) = s z → r z' = u (r z) := fun z z' e => by
    rw [show z' = t z from Subtype.ext e]
    exact (RingHom.liftOfRightInverse_comp_apply r _ _ (⟨r.comp t, _⟩ : {g : V →+* k // _}) z).symm
  refine ⟨AlgEquiv.ofBijective ⟨u, fun a => ?_⟩ ⟨u.injective, fun y => ?_⟩, hu⟩
  · obtain ⟨z, ⟨c, hc⟩, hz⟩ := h a
    rw [← hz]
    exact (hu z z (by rw [← hc, s.commutes])).symm
  · obtain ⟨z, rfl⟩ := hr y
    exact ⟨r ⟨s.symm z, (hs _).1 (by simp)⟩, (hu _ z (by simp)).symm⟩

theorem exists_algebraicClosure_equiv_residue [Algebra F k] [IsAlgClosed Ω]
    (h : ∀ c, ∃ h, r ⟨algebraMap F Ω c, h⟩ = algebraMap F k c) :
    ∃ e : algebraicClosure F k ≃ₐ[F] algebraicClosure F Ω, ∀ x, ∃ h, r ⟨e x, h⟩ = x := by
  let _ : Algebra F V := ((algebraMap F Ω).codRestrict V fun c => (h c).1).toAlgebra
  have : IsScalarTower F V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hV : ∀ x : algebraicClosure F Ω, (x : Ω) ∈ V := fun x =>
    mem_valuationSubring_of_isIntegral₄ (mem_algebraicClosure_iff'.1 x.2).tower_top
  let a : algebraicClosure F Ω →ₐ[F] k :=
    ⟨r.comp ((algebraMap (algebraicClosure F Ω) Ω).codRestrict V hV), fun c => (h c).2⟩
  let b : algebraicClosure F Ω →ₐ[F] algebraicClosure F k :=
    a.codRestrict (algebraicClosure F k).toSubalgebra fun x => mem_algebraicClosure_iff'.2
      ((Algebra.IsIntegral.isIntegral (R := F) x).map a)
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosure.isAlgClosed F
  have hb : Function.Bijective b := IsAlgClosed.ringHom_bijective_of_isIntegral b.toRingHom
    (RingHom.IsIntegral.tower_top (algebraMap F _) _ (by
      rw [show b.toRingHom.comp (algebraMap F _) = algebraMap F _ from b.comp_algebraMap]
      exact fun x => Algebra.IsIntegral.isIntegral x))
  refine ⟨(AlgEquiv.ofBijective b hb).symm, fun x => ⟨hV _, ?_⟩⟩
  exact congrArg Subtype.val ((AlgEquiv.ofBijective b hb).apply_symm_apply x)

theorem isClopen_apply_mem [Algebra.IsAlgebraic F Ω] (z : Ω) (T : Set Ω) :
    IsClopen {s : Ω ≃ₐ[F] Ω | s z ∈ T} := by
  let _ : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) Ω :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => stabilizer_isOpen_of_isIntegral (K := F) x
  exact (isClopen_discrete T).preimage (continuous_id.smul continuous_const :
    Continuous fun s : Ω ≃ₐ[F] Ω => s • z)

theorem continuous_decomposition_to_residue [Algebra.IsAlgebraic F Ω] (hr : Function.Surjective r) (D : Subgroup (Ω ≃ₐ[F] Ω))
    (q : D →* (k ≃ₐ[F0] k)) (hq : ∀ (s : D) (z z' : V), (z' : Ω) = s.1 z → r z' = q s (r z)) :
    Continuous q := by
  refine continuous_of_continuousAt_one q fun U hU => ?_
  rw [map_one] at hU
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff F0 k U).1 hU
  let b := Module.finBasis F0 E
  choose z hz using fun i => hr (b i)
  have : ∀ᶠ s : D in nhds 1, ∀ i, s.1 (z i) = z i := Filter.eventually_all.2 fun i =>
    ((isClopen_apply_mem (F := F) (z i : Ω) {(z i : Ω)}).isOpen.preimage continuous_subtype_val).mem_nhds rfl
  refine Filter.mem_map.2 (Filter.mem_of_superset this fun s hs => hE ?_)
  have e : (q s).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => by
    have := hq s (z i) (z i) (hs i).symm
    rw [hz] at this
    exact this.symm
  exact fun x => LinearMap.congr_fun e x
end

theorem dc : DecompositionGroupSurjective := by
  intro K Ω Ω0 _ _ _ _ _ _ _ L _ V r L0 ⟨hr, hK, hL⟩
  have : CharZero L := algebraRat.charZero L
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois L Ω := {}
  have h : ∀ y, (∃ a, algebraMap L0 Ω0 a = y) ↔
      ∃ z : V, (∃ a, algebraMap L Ω a = z) ∧ r z = y := fun y => by
    simpa using hL y
  obtain ⟨h1, h2⟩ := residue_automorphism_lifts_decomposition hr h
  obtain ⟨e, he⟩ := exists_algebraicClosure_equiv_residue hK
  let D : Subgroup (Ω ≃ₐ[L] Ω) :=
    { carrier := {s | ∀ z, s z ∈ V ↔ z ∈ V}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun ha hb z => (ha _).trans (hb z)
      inv_mem' := fun {a} ha z => (ha _).symm.trans (by simp [AlgEquiv.aut_inv]) }
  choose q hq using fun s : D => exists_residue_algEquiv_of_stabilizes hr (fun a => (h _).1 ⟨a, rfl⟩) s.1 s.2
  let q' : D →* (Ω0 ≃ₐ[L0] Ω0) := MonoidHom.mk' q fun s t => by
    ext y
    obtain ⟨z, rfl⟩ := hr y
    rw [AlgEquiv.mul_apply, ← hq t z ⟨_, (t.2 z).2 z.2⟩ rfl,
      ← hq (s * t) z ⟨_, ((s * t).2 z).2 z.2⟩ rfl]
    exact hq s _ _ rfl
  refine ⟨isAlgClosed_residue_of_surjective₂ hr, h1, D, q', e, fun _ => Iff.rfl, ?_, continuous_decomposition_to_residue hr D q' hq, fun σ => ?_, hq, he⟩
  · change IsClosed {s : Ω ≃ₐ[L] Ω | ∀ z, s z ∈ V ↔ z ∈ V}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun z => (isClopen_apply_mem z {w | w ∈ V ↔ z ∈ V}).isClosed
  · obtain ⟨g, hg, H⟩ := h2 σ
    refine ⟨⟨g, hg⟩, AlgEquiv.ext fun y => ?_⟩
    obtain ⟨z, z', rfl, a, b⟩ := H y
    exact (hq ⟨g, hg⟩ z z' a).symm.trans b

theorem trivial_place_complex_example : Algebra.IsAlgebraic (⊥ : IntermediateField ℝ ℂ) ℂ ∧
    IsResidueData (⊥ : IntermediateField ℝ ℂ) (⊤ : ValuationSubring ℂ) (ValuationSubring.subtype ⊤)
      (⊥ : IntermediateField ℝ ℂ) :=
  ⟨inferInstance, fun y => ⟨⟨y, trivial⟩, rfl⟩, fun _ => ⟨trivial, rfl⟩,
    fun y => ⟨fun hy => ⟨⟨y, trivial⟩, hy, rfl⟩, fun ⟨_, a, b⟩ => b ▸ a⟩⟩

example : IsAlgClosed ℂ := (dc ℝ ℂ ℂ ⊥ ⊤ _ ⊥ trivial_place_complex_example.2).1
end ProPGrothendieck.HigherDimensionalSources
