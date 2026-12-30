import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.CoordinateAllLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.PlaceAvoidance

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
theorem u1_gal (P : Set ℕ) (s : ProPGrothendieck.Ge L) (h : ∀ z, (∀ u ∈ NuS L C P, u.1 z = z) → s.1 z = z) : s ∈ NuS L C P := by
  have := hs_gal L
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨(NuS L C P).map (ProPGrothendieck.Ge L).subtype, (isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _
    (by rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)⟩
  exact (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 (e.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => h z fun u hu => hz ⟨u.1, u, hu, rfl⟩))
theorem u1_co (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) (n : V.comap (algebraMap L Ω) ∉ C) :
    ∃ x ∈ GeometricFunctionField L, ∃ B : Finset (algebraicClosure K Ω), Algebra.IsAlgebraic (algebraicClosure K Ω)⟮x⟯ Ω ∧ V.valuation x < 1 ∧ 0 ∉ B ∧ ∀ W, IsPlaceTrivialOnConstants K W → x ∈ W → ∃ c : algebraicClosure K Ω,
      W.valuation (x - c) < 1 ∧ (c ∉ B → W.comap (algebraMap L Ω) ∉ C ∧ ∀ σ : Ω →+* Ω, (∀ a : algebraicClosure K Ω, σ a = a) → σ x = x → (∀ z ∈ W, σ z ∈ W) → ∀ z ∈ L, σ z = z) := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have hb := isAlgebraic_constant_extension (L := L)
  obtain ⟨t, ht⟩ := f
  obtain ⟨x₀, hxL, hx, hxa⟩ := exists_transcendental_over_algebraicClosure L d
  obtain ⟨g, hn⟩ := exists_genus_of_adjoin_finset x₀ hx t _ (adjoin_algebraicClosure_eq ht) (subset_adjoin _ _ hxL)
  have hS : {V : Place (algebraicClosure K Ω) (GeometricFunctionField L) | V.1.comap (geometricFunctionFieldInclusion L) ∈ C}.Finite := by
    let _ : Algebra L (GeometricFunctionField L) := (geometricFunctionFieldInclusion L).toAlgebra
    have : IsScalarTower L (GeometricFunctionField L) Ω := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic L (GeometricFunctionField L) := .tower_bot_of_injective (A := Ω) (algebraMap (GeometricFunctionField L) Ω).injective
    exact finite_places_comap_mem hn C c
  obtain ⟨_, _, _, -⟩ := hn
  have ck : ∀ {W}, IsPlaceTrivialOnConstants K W → ∀ a : algebraicClosure K Ω, algebraMap _ Ω a ∈ W := fun w a => w.2 _ (mem_algebraicClosure_iff.1 a.2)
  have pl : ∀ {W}, IsPlaceTrivialOnConstants K W → ∃ Q : Place (algebraicClosure K Ω) (GeometricFunctionField L), Q.1 = W.comap (algebraMap (GeometricFunctionField L) Ω) := fun {W} w => ⟨⟨W.comap (algebraMap (GeometricFunctionField L) Ω), ck w, fun e => w.1
    (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField L) W fun a => (show a ∈ W.comap (algebraMap (GeometricFunctionField L) Ω) from e ▸ trivial))⟩, rfl⟩
  have al : ∀ {W : ValuationSubring Ω}, IsPlaceTrivialOnConstants K W → ∀ π : Ω, π ≠ 0 → W.valuation π < 1 → Algebra.IsAlgebraic (algebraicClosure K Ω)⟮π⟯ Ω := fun w π a b => isAlgebraic_adjoin_simple_of_transcendental₂ _ x₀ hxa π fun e =>
    ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 b).elim a (· (w.2 _ ((isAlgebraic_algebraicClosure_iff_base _).1 e.inv)))
  obtain ⟨P, hP⟩ := pl v
  obtain ⟨x, B, x1, b0, h⟩ := u1_x P hS (show P.1.comap (geometricFunctionFieldInclusion L) ∉ C from hP ▸ n)
  have l : V.valuation x.1 < 1 := (u1_cm V (algebraMap (GeometricFunctionField L) Ω) x).1 (hP ▸ (val_lt_one_iff P x).2 (.inr x1.ge))
  have nc : ∀ c, x - algebraMap (algebraicClosure K Ω) (GeometricFunctionField L) c ≠ 0 := fun c e => by rw [sub_eq_zero.1 e, ord_const] at x1; omega
  refine ⟨x, x.2, B, al v _ (by simpa using nc 0) l, l, b0, fun W w m => ?_⟩
  have hr := rational_residue_of_isAlgebraic _ Ω x₀ hxa ⟨W, ck w, w.1⟩
  obtain ⟨a, ha⟩ := hr x m
  obtain ⟨Q, hQ⟩ := pl w
  have lt : ∀ z : GeometricFunctionField L, W.valuation z.1 < 1 → z = 0 ∨ 1 ≤ ord Q z := fun z o => (val_lt_one_iff Q z).1 (hQ ▸ (u1_cm W (algebraMap (GeometricFunctionField L) Ω) z).2 o)
  refine ⟨a, ha, fun o => ?_⟩
  obtain ⟨o1, o2⟩ := h Q a o ((lt _ ha).resolve_left (nc a))
  obtain ⟨π, e⟩ : ∃ π, π = x - algebraMap (algebraicClosure K Ω) (GeometricFunctionField L) a := ⟨_, rfl⟩
  have e' : π.1 = x.1 - a.1 := e ▸ rfl
  have π0 : π ≠ 0 := e ▸ nc a
  have π1 : π.1 ≠ 0 := by simpa using π0
  refine ⟨fun k => o2 (show Q.1.comap (geometricFunctionFieldInclusion L) ∈ C from hQ ▸ k), fun σ s1 s2 s3 z hz => SenTheoryCharts.ringHom_fixes_of_fixes_uniformizer (L := GeometricFunctionField L) (π := π) ⟨ck w, hr, fun π a b y => isAlgebraic_adjoin_iff.1 ((al w π a b).isAlgebraic y)⟩
    ⟨π.2, π1, e' ▸ ha, fun y m o => ?_⟩ σ s1 (by rw [e', map_sub, s1, s2]) s3 z (subset_adjoin _ _ hz)⟩
  rcases eq_or_ne (⟨y, m⟩ : GeometricFunctionField L) 0 with z | z
  · simp [show y = 0 from congrArg Subtype.val z]
  have := (lt ⟨y, m⟩ o).resolve_left z
  have : ⟨y, m⟩ / π ∈ Q.1 := by rw [mem_iff_ord, ord_div _ z π0, e, o1]; omega
  rw [hQ] at this
  rw [← div_le_one₀ ((Valuation.pos_iff _).2 π1), ← map_div₀, ValuationSubring.valuation_le_one_iff]
  simpa using this
end
theorem u1_sub {Ω Ω' : Type} [Field Ω] [Field Ω'] (i j : Ω →+* Ω') (W : ValuationSubring Ω') (h : ∀ a, i a ∈ W) : ∃ E : Subfield Ω, ∀ f, f ∈ E ↔ W.valuation (j f - i f) < 1 := by
  have m : ∀ {a b}, a ∈ W → W.valuation b < 1 → W.valuation (a * b) < 1 := fun {a b} x y => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 x)).trans_lt y
  have k : ∀ {f}, W.valuation (j f - i f) < 1 → j f ∈ W := fun {f} x => by simpa using add_mem ((W.valuation_le_one_iff _).1 x.le) (h f)
  refine ⟨{ carrier := {f | W.valuation (j f - i f) < 1}, mul_mem' := fun {a b} x y => ?_, one_mem' := by simp, add_mem' := fun {a b} x y => ?_, zero_mem' := by simp, neg_mem' := fun {a} x => ?_, inv_mem' := fun a x => ?_ }, fun _ => .rfl⟩
  · exact lt_of_eq_of_lt (congrArg W.valuation (by rw [map_mul, map_mul]; ring)) (W.valuation.map_add_lt (m (k x) y) (m (h b) x))
  · exact lt_of_eq_of_lt (congrArg W.valuation (by rw [map_add, map_add]; ring)) (W.valuation.map_add_lt x y)
  · show W.valuation _ < 1
    rwa [map_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
  · show W.valuation _ < 1
    rcases eq_or_ne a 0 with rfl | o
    · simp
    have u : (j a)⁻¹ ∈ W := by_contra fun n => by
      have := W.valuation.map_sub_lt ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr n)) x
      rw [sub_sub_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, map_eq_zero] at this
      exact this.elim o (· (h _))
    have := m u (m (h a⁻¹) x)
    have a1 := (map_ne_zero i).2 o
    have a2 := (map_ne_zero j).2 o
    rwa [Valuation.map_sub_swap, show i a⁻¹ - j a⁻¹ = (j a)⁻¹ * (i a⁻¹ * (j a - i a)) by rw [map_inv₀, map_inv₀]; field_simp]
theorem u1_of (_gs : SubPadicGaloisFieldClass) (_sm : TrivialCentraliserInfiniteImageUp) (_cf : TrivialActionPreservesCusps) (r1p : R1') : U1 := by
  classical
  intro p _ P K Ω _ _ _ _ _ L _ C _ _ _ f d c _ _ Ω' _ _ _ F J M D ⟨lF, jk, hM, dM, aM, _, hD⟩ V s v n hs
  obtain ⟨x, xL, B, ax, xV, b0, hx⟩ := u1_co f d c v n
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  have aF := hs_alg lF
  have ak : ∀ a : algebraicClosure K Ω, IsAlgebraic K a.1 := fun a => mem_algebraicClosure_iff.1 a.2
  have ind : ∀ (S : Set Ω) (E : Subfield Ω), (∀ a : algebraicClosure K Ω, a.1 ∈ E) → S ⊆ E → ∀ z ∈ adjoin (algebraicClosure K Ω) S, z ∈ E := fun S E a b =>
    (adjoin_le_iff.2 b : _ ≤ E.toIntermediateField a)
  have mM : ∀ E : Subfield Ω', (∀ a, algebraMap Ω Ω' a ∈ E) → (∀ z ∈ L, J z ∈ E) → ∀ z ∈ M, z ∈ E := fun E a b =>
    (hM.le.trans (adjoin_le_iff.2 (by rintro _ ⟨z, m, rfl⟩; exact b z m)) : M ≤ E.toIntermediateField fun z => a z.1)
  have al : ∀ E : Subfield Ω', J x ∈ E → (∀ a ∈ GeometricFunctionField L, algebraMap Ω Ω' a ∈ E) → Algebra.IsAlgebraic E Ω' := fun E a b => by
    have : Algebra.IsAlgebraic (algebraicClosure E Ω') Ω' := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) _ fun z => mM (algebraicClosure E Ω').toSubfield
      (fun a => mem_algebraicClosure_iff'.2 (u1_int (A := L) E _ (fun a => b _ (subset_adjoin _ _ a.2)) a)) (fun z _ => mem_algebraicClosure_iff'.2 (u1_int (A := (algebraicClosure K Ω)⟮x⟯) E J
        (fun w => ind {x} (E.comap J) (fun c => show J c ∈ E from (jk _ (ak c)).symm ▸ b _ ((GeometricFunctionField L).algebraMap_mem c)) (Set.singleton_subset_iff.2 a) _ w.2) z)) z z.2
    exact .trans E (algebraicClosure E Ω') Ω'
  have cst : ∀ z : Ω', IsAlgebraic F z ↔ ∃ a, algebraMap Ω Ω' a = z := fun z => ⟨fun h => minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (h.tower_top Ω).isIntegral)), by rintro ⟨a, rfl⟩; exact (aF.isAlgebraic a).algebraMap⟩
  have ht : Transcendental Ω (J x) := fun h => by
    have : Algebra.IsAlgebraic (algebraicClosure F Ω') Ω' := al (algebraicClosure F Ω').toSubfield (mem_algebraicClosure_iff.2 (h.restrictScalars F)) fun a _ =>
      mem_algebraicClosure_iff.2 ((cst _).2 ⟨a, rfl⟩)
    have : Algebra.IsAlgebraic F Ω' := .trans F (algebraicClosure F Ω') Ω'
    rw [hs_tr, trdeg_eq_zero] at dM
    exact zero_ne_one dM
  have ay : Algebra.IsAlgebraic Ω⟮J x⟯ Ω' := al Ω⟮J x⟯.toSubfield (mem_adjoin_simple_self _ _) fun a _ => Ω⟮J x⟯.algebraMap_mem a
  have rs : ∀ δ : Ω' →+* Ω', (∀ a : algebraicClosure K Ω, δ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a) → δ (J x) = J x → ∃ σ : Ω →+* Ω, (∀ z, J (σ z) = δ (J z)) ∧
      (∀ a : algebraicClosure K Ω, σ a = a) ∧ σ x = x := fun δ a b => by
    have e : ∀ c : algebraicClosure K Ω, δ (J c) = J c := fun c => by rw [jk _ (ak c), a]
    obtain ⟨σ, h⟩ := u1_rng (A := (algebraicClosure K Ω)⟮x⟯) J (δ.comp J) fun w => ind {x} (RingHom.eqLocusField (δ.comp J) J) e (Set.singleton_subset_iff.2 b) _ w.2
    exact ⟨σ, h, fun c => J.injective ((h _).trans (e c)), J.injective ((h _).trans b)⟩
  have tv : ∀ {W : ValuationSubring Ω'}, W.comap J = ⊤ → ∀ a b, W.valuation (J a - J b) < 1 → J a = J b := fun {W} e a b h => by
    rw [← map_sub, ← u1_cm, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, e] at h
    rw [sub_eq_zero.1 (h.resolve_right (· trivial))]
  have mk : ∀ δ : Ω' ≃+* Ω', (∀ a, δ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a) → (∀ z ∈ L, δ (J z) = J z) → ∃ u : ProPGrothendieck.Ge M, ∀ z, u.1 z = δ z := fun δ a b =>
    ⟨⟨.ofRingEquiv (f := δ) fun z => mM (RingHom.eqLocusField δ.toRingHom (.id _)) a b z z.2, (hs_mem _).2 fun z h => let ⟨c, e⟩ := (cst z).1 h; e ▸ a c⟩, fun _ => rfl⟩
  have ur : ∀ z, (∀ u ∈ NuS M D P, u.1 z = z) → unramifiedOverPuncturedLine (J x) (insert x (B.image Subtype.val)) z := fun z hz W w1 a w2 w3 δ d1 d2 d3 => by
    have one : ∀ b, W.valuation (J x - algebraMap Ω Ω' b) < 1 → a = b := fun b h => by
      have := W.valuation.map_sub_lt h w3
      rw [sub_sub_sub_cancel_left, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
      exact this.resolve_right (· (w1 _))
    have wt : W ≠ ⊤ := fun e => ht (sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 w3).resolve_right (· (e.ge trivial))) ▸ isAlgebraic_algebraMap a)
    have ie := (mem_iff_map_mem_iff_valuation_sub_lt_one W δ d1 (rational_residue_of_isAlgebraic Ω Ω' _ ay ⟨W, w1, wt⟩)).1 fun z => (d3 z).symm
    have pw : IsPlaceTrivialOnConstants F W := ⟨wt, fun z h => let ⟨c, e⟩ := (cst z).1 h; e ▸ w1 c⟩
    have key := fun o : W.comap J ≠ ⊤ => (hx (W.comap J) ⟨o, fun z h => show J z ∈ W from (jk z h).symm ▸ w1 z⟩ (by
      simpa using add_mem ((W.valuation_le_one_iff _).1 w3.le) (w1 a))).elim fun b h => h.2 fun m => w2 (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨b, m,
        (one b (by have := (u1_cm _ _ _).1 h.1; rwa [map_sub, jk _ (ak b)] at this)).symm⟩))
    obtain ⟨σ, s1, s2, s3⟩ := rs δ (fun a => d1 a) d2
    obtain ⟨u, hu⟩ := mk δ d1 fun z m => by
      by_cases o : W.comap J = ⊤
      · exact (s1 z).symm.trans (tv o _ _ ((s1 z).symm ▸ ie _ (o.ge trivial)))
      · exact (s1 z).symm.trans (congrArg J ((key o).2 σ s2 s3 (fun w m => show J (σ w) ∈ W from (s1 w).symm ▸ (d3 _).2 m) z m))
    refine (hu z).symm.trans (hz u (Subgroup.mem_sInf.2 fun U h => h.2.2.2 W pw (fun m => ?_) u fun w m => (hu w).symm ▸ ie w m))
    rcases (hD W pw).1 m with ⟨o, m⟩ | m
    · exact (key o).1 m
    · obtain ⟨E, hE⟩ := u1_sub (algebraMap Ω Ω') J W w1
      exact w2 (one x ((hE x).1 (ind L E (fun c => (hE _).2 (by simp [jk _ (ak c)])) (fun z o => (hE z).2 (m z o)) x xL)) ▸ Finset.mem_insert_self _ _)
  have un : ∀ a : algebraicClosure K Ω, V.valuation a.1 < 1 → a = 0 := fun a h => Subtype.ext (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 h).resolve_right (· (v.2 _ (ak a).inv)))
  have nx : ∀ a ∈ B, ¬ V.valuation (x - a.1) < 1 := fun a m h => b0 (un a (by simpa using V.valuation.map_sub_lt xV h) ▸ m)
  have : Algebra.IsAlgebraic (GeometricFunctionField L).toSubfield Ω := isAlgebraic_constant_extension (L := L)
  have := al (Subfield.closure (insert (J x) (algebraMap Ω Ω' '' (GeometricFunctionField L).toSubfield))) (Subfield.subset_closure (.inl rfl)) fun a m => Subfield.subset_closure (.inr ⟨a, m, rfl⟩)
  obtain ⟨τ, t1, t2⟩ := u1_core r1p ht (GeometricFunctionField L).toSubfield rfl V (fun n => v.2 _ (isAlgebraic_nat n).inv) (insert x (B.image Subtype.val)) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
      exact ⟨⟨(V.valuation_le_one_iff _).1 xV.le, fun _ => trivial, fun a m h => (nx a m h).elim⟩, fun a m => ⟨v.2 _ (ak a), fun h => (nx a m (by rwa [Valuation.map_sub_swap])).elim,
        fun b _ h => congrArg Subtype.val (sub_eq_zero.1 (un (a - b) h))⟩⟩) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
      exact ⟨xL, fun a _ => (GeometricFunctionField L).algebraMap_mem a⟩) s.1.toRingEquiv hs (geometricGroup_apply_eq_of_mem_constantExtension L s) (Set.range J) fun R r1 r2 => by
    have o : R.comap J = ⊤ := by_contra fun o => (hx (R.comap J) ⟨o, fun z h => show J z ∈ R from (jk z h).symm ▸ (r1 z (v.2 z h)).1⟩ r2).elim fun b h =>
      (r1 b (v.2 _ (ak b))).2 (by have := (u1_cm _ _ _).1 h.1; rwa [map_sub, jk _ (ak b)] at this)
    rintro _ ⟨z, rfl⟩
    refine ⟨o.ge trivial, fun σ h => ?_⟩
    obtain ⟨ρ, s1, -⟩ := rs σ (fun a => σ.commutes ⟨_, Subfield.subset_closure (.inr ⟨a, (GeometricFunctionField L).algebraMap_mem a, rfl⟩)⟩) (σ.commutes ⟨_, Subfield.subset_closure (.inl rfl)⟩)
    exact (s1 z).symm.trans (tv o _ _ ((s1 z).symm ▸ h))
  have g1 : ∀ (u : ProPGrothendieck.Ge M) a, u.1 (algebraMap Ω Ω' a) = algebraMap Ω Ω' a := fun u a => (hs_mem _).1 u.2 _ ((cst _).2 ⟨a, rfl⟩)
  have g2 : ∀ u : ProPGrothendieck.Ge M, ∀ z ∈ L, u.1 (J z) = J z := fun u z m => u.1.commutes ⟨_, hM.ge (subset_adjoin _ _ ⟨z, m, rfl⟩)⟩
  have t3 : ∀ z ∈ L, τ (J z) = J z := fun z m => (t2 _ (ur _ fun u _ => g2 u z m)).1 ⟨z, rfl⟩
  have cm : ∀ u w : ProPGrothendieck.Ge M, (∀ z, u.1 (τ z) = τ (w.1 z)) → u * w⁻¹ ∈ NuS M D P := fun u w e => u1_gal P _ fun z hz =>
    ((congrArg u.1 (τ.apply_symm_apply _).symm).trans (e _)).trans ((t2 z (ur z hz)).2 w.1.toRingEquiv (g1 w)
      (ind L (RingHom.eqLocusField ((w.1 : Ω' →+* Ω').comp J) J) (fun c => show w.1 (J c) = J c by rw [jk _ (ak c), g1]) (g2 w) x xL))
  refine ⟨τ, t1, t3, fun u => ?_⟩
  obtain ⟨a, ha⟩ := mk (τ * u.1.toRingEquiv * τ.symm) (fun a => show τ (u.1 (τ.symm _)) = _ by
    rw [← s.1.toRingEquiv.apply_symm_apply a, ← t1, τ.symm_apply_apply, g1]) fun z m => show τ (u.1 (τ.symm _)) = _ by rw [τ.symm_apply_eq.2 (t3 z m).symm, g2 u z m, t3 z m]
  obtain ⟨b, hb⟩ := mk (τ.symm * u.1.toRingEquiv * τ) (fun a => τ.symm_apply_eq.2 (show u.1 (τ _) = _ by rw [t1, g1])) fun z m => τ.symm_apply_eq.2 (show u.1 (τ _) = _ by rw [t3 z m, g2 u z m])
  have e1 : ∀ z, a.1 (τ z) = τ (u.1 z) := fun z => (ha _).trans (congrArg (fun w => τ (u.1 w)) (τ.symm_apply_apply z))
  have e2 : ∀ z, u.1 (τ z) = τ (b.1 z) := fun z => τ.symm_apply_eq.1 (hb z).symm
  exact ⟨a, b, fun z => ⟨e1 z, e2 z⟩, cm a u e1, by simpa using inv_mem (cm u b e2)⟩
end ProPGrothendieck.HyperbolicCurves
