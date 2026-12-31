import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.ChangeOfConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial AbsoluteGrothendieck
variable {K A Ω : Type} [Field K] [CharZero K] [Field A] [CharZero A] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsAlgClosed Ω] {t : Ω}
theorem fixes_transcendental_of_preserves_places_key [IsAlgClosed K] (d : Algebra.trdeg K Ω = 1) (n : Transcendental K t) {τ : Ω ≃+* Ω} (h : preservesFieldAndFourPlaces t (0 : K) τ) (h' : preservesFieldAndFourPlaces t (0 : K) τ.symm) : τ t = t := by
  have n' : Transcendental K (τ t) := fun o => by
    obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := algebraicClosure K Ω)).2 ⟨_, mem_algebraicClosure_iff.2 o⟩
    obtain ⟨c', e'⟩ := h'.1 c
    rw [show algebraMap K Ω c = τ t from congrArg Subtype.val e, τ.symm_apply_apply] at e'
    exact n (e' ▸ isAlgebraic_algebraMap c')
  obtain ⟨P, hP⟩ := exists_eq_aeval_of_forall_valuationSubring_mem d n h.2.1 fun V b m => (h'.2.2 (V.comap (τ : Ω →+* Ω)) fun c => let ⟨c', e⟩ := h.1 c; show τ _ ∈ V from e ▸ b c').1 (show τ _ ∈ V by rwa [τ.apply_symm_apply])
  obtain ⟨Q, hQ⟩ := exists_eq_aeval_of_forall_valuationSubring_mem (y := t) d n' (fun g u v => τ.symm.injective (by
    simpa using h'.2.1 ((τ.trans g).trans τ.symm) (fun c => let ⟨c', e⟩ := h.1 c; τ.symm_apply_eq.2 (show g (τ _) = τ _ by rw [e, u])) (τ.symm_apply_eq.2 v))) fun V b => (h.2.2 V b).1
  have e : Q.comp P = X := transcendental_iff_injective.1 n (by rw [aeval_comp, ← hP, ← hQ, aeval_X])
  have e1 := congrArg natDegree e
  rw [natDegree_comp, natDegree_X] at e1
  obtain ⟨α, β, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.eq_one_of_mul_eq_one_left e1).le
  have k : ∀ c, c = 0 ∨ c = 1 ∨ c = 0 → τ (algebraMap K Ω c) = algebraMap K Ω c → α * c + β = c := fun c hc e => by
    obtain ⟨V, b, v⟩ := exists_valuationSubring_inv_sub_notMem n c
    have := ((valuation_aeval_lt_one_iff_eval_eq_zero b v).2 (C α * X + C β - C c)).1 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by
      rw [map_sub, ← hP, aeval_C, ← e, ← map_sub, ← map_inv₀]; exact mt ((h.2.2 V b).2 c hc) v)))
    simpa [sub_eq_zero] using this
  obtain rfl : β = 0 := by simpa using k 0 (.inl rfl) (by simp)
  obtain rfl : α = 1 := by simpa using k 1 (.inr (.inl rfl)) (by simp)
  simpa using hP
theorem ir_of_not_iu_tripod {p : ℕ} [Fact p.Prime] {P : Set ℕ} (p2 : p ≠ 2) (pP : p ∈ P) (gs : IsGaloisOverSubPadic p K) (n : Transcendental K t) (d : Algebra.trdeg K Ω = 1) (i : ¬ HasInfiniteOuterImage₂ P K⟮t⟯ (tripodPlaces K t)) (s : Ω ≃ₐ[K⟮t⟯] Ω) : ActsByInnerAutomorphism P _ (tripodPlaces K t) s := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  obtain ⟨d1, _⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K t) n
  have f : K⟮t⟯.FG := fg_adjoin_of_finite (by simp)
  have na := exists_commutator_notMem_nuS_tripod p n d (auxiliaryStatement_holds₃ p K K gs).1
  obtain ⟨θ, h1, h2⟩ := j_fg p _ K Ω _ _ p2 pP gs f d1 (finite_tripodPlaces n) na i (s.restrictScalars K) ⟨t, mem_adjoin_simple_self K t, n, s.commutes (AdjoinSimple.gen K t)⟩
    (fun x => ⟨fun m => s.injective (s.commutes ⟨_, m⟩) ▸ m, fun m => (s.commutes ⟨x, m⟩ : s x = x).symm ▸ m⟩) fun V => iff_of_eq (congrArg _ (comap_algEquiv_comap_algebraMap_eq _ V s).symm)
  have fx : ∀ s ∈ NuS K⟮t⟯ (tripodPlaces K t) P, s.1 t = t := fun s _ => s.1.commutes (AdjoinSimple.gen K t)
  have H : ∀ τ : Ω ≃ₐ[K] Ω, ActsTriviallyOnProGroup P K⟮t⟯ (tripodPlaces K t) τ.toRingEquiv → preservesFieldAndFourPlaces t (0 : algebraicClosure K Ω) τ.toRingEquiv := fun τ h => by
    have c := tracesFixedStatement_holds p _ K Ω _ _ p2 pP gs f d1 (finite_tripodPlaces n) na τ.toRingEquiv (fun x => isAlgebraic_algHom_iff τ.toAlgHom τ.injective) h
    refine ⟨fun c => ⟨⟨τ c, (map_mem_algebraicClosure_iff τ.toAlgHom).2 c.2⟩, rfl⟩, fun g u v => (c t fx).1 (.ofRingEquiv (f := g) fun y =>
      ringEquiv_fixes_adjoin_of_fixes_generators g {t} (fun c => u (algebraMap K _ c)) (by simpa using v) _ y.2) ((mem_Ge_iff_fixes_algebraic ..).2 fun y m => u ⟨y, mem_algebraicClosure_iff.2 m⟩) v, fun V b => ?_⟩
    have k : ∀ w, (∀ s ∈ NuS K⟮t⟯ (tripodPlaces K t) P, s.1 w = w) → (V.valuation t = 1 ∧ V.valuation (1 - t) = 1 → w ∈ V) → τ w ∈ V → w ∈ V := fun w u v m => by
      by_contra o
      have pl : IsPlaceTrivialOnConstants K V := ⟨fun e => o (e.ge trivial), fun y m => b ⟨y, mem_algebraicClosure_iff.2 m⟩⟩
      exact o (((c w u).2 V pl (by_contra fun z => o (v (valuation_mul_one_sub_eq_one_iff.1 (valuation_mul_one_sub_eq_one_of_notMem_tripodPlaces n pl z))))).1 m)
    refine ⟨k t fx fun a => (mem_and_inv_mem_of_valuation_eq_one₂ a.1).1, fun c hc => k _ (fun s m => by rw [map_inv₀, map_sub, fx s m, (mem_Ge_iff_fixes_algebraic ..).1 s.2 (algebraMap _ Ω c) (mem_algebraicClosure_iff.1 c.2)]) fun u => (mem_and_inv_mem_of_valuation_eq_one₂ ?_).2⟩
    rcases hc with rfl | rfl | rfl
    exacts [by simpa using u.1, by rw [map_one, V.valuation.map_sub_swap, u.2], by simpa using u.1]
  have e : θ (s t) = t := fixes_transcendental_of_preserves_places_key (by rw [← d, ← trdeg_add_eq K (algebraicClosure K Ω) (A := Ω), trdeg_eq_zero (R := K), zero_add]) n.algebraicClosure
    (H (θ * s.restrictScalars K) h2) (H (θ * s.restrictScalars K).symm (sa_symm h2))
  rw [show s t = t from s.commutes (AdjoinSimple.gen K t)] at e
  obtain ⟨g, b⟩ : ∃ g : Ω ≃ₐ[K⟮t⟯] Ω, ∀ x, g x = θ x := ⟨.ofRingEquiv (f := θ.toRingEquiv) fun y => ringEquiv_fixes_adjoin_of_fixes_generators θ.toRingEquiv {t} θ.commutes (by simpa using e) _ y.2, fun _ => rfl⟩
  refine ⟨g, (mem_Ge_iff_fixes_algebraic ..).2 fun x o => (b x).trans (h1 x o), fun u o => ?_⟩
  obtain ⟨v, w, q, r, -⟩ := h2 ⟨u, o⟩
  have : v.1 * (g * s) = g * s * u := AlgEquiv.ext fun x => by
    simp only [AlgEquiv.mul_apply, b]
    exact (q x).1
  exact ⟨_, r, by rw [← this, mul_inv_cancel_right]; rfl⟩
omit [CharZero K] [CharZero A] [IsAlgClosed Ω] in
theorem exists_commutator_notMem_nuS_descend {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {M : IntermediateField A Ω} [Algebra.IsAlgebraic M Ω] {C : Set (ValuationSubring L)} {D : Set (ValuationSubring M)}
    (al : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic A x) (m3 : ∀ x ∈ M, x ∈ L) (m4 : L ≤ adjoin K M) (m7 : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C)) (P : Set ℕ) :
    (∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D P) → ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C P := by
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (L := M) (C := D) (M := L) al ((algebraMap M Ω).codRestrict L fun x => m3 x x.2) fun _ => rfl
  replace r3 : ρ ⁻¹' klJ M D = klJ L C := r3.trans (Set.ext fun u => exists_congr fun V => and_congr_right fun v => and_congr_left' (not_congr (m7 V v)))
  have r5 : Function.Surjective ρ := fun g => r4 g fun x m => (adjoin_le_iff.2 fun z w => g.1.commutes ⟨z, w⟩ : adjoin K (M : Set Ω) ≤
    (RingHom.eqLocusField (g.1 : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : K => (hs_mem _).1 g.2 _ ((al _).1 (isAlgebraic_algebraMap c))) (m4 m)
  rintro ⟨x, y, ab⟩
  obtain ⟨x, rfl⟩ := r5 x
  obtain ⟨y, rfl⟩ := r5 y
  rw [klE] at ab ⊢
  exact ⟨x, y, fun o => ab (by simpa using klA ρ r1 r3.ge o)⟩
theorem exists_isGalois_ir_iff_fixes_constants (P : Set ℕ) {M : IntermediateField A Ω} {D : Set (ValuationSubring M)} (cv : Cv M D) : ∃ F : IntermediateField A (algebraicClosure A Ω), IsGalois A F ∧
    ∀ g : Ω ≃ₐ[M] Ω, ActsByInnerAutomorphism P M D g ↔ ∀ c : F, g c.1.1 = c.1.1 := by
  have := cv.2.2.2.1
  have := Ge_normal₃ M
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, nm, cl, -⟩ := kl_main 2 P A Ω M M le_rfl D _ cv.1 cv.1 cv.2.1 cv.2.2.2.2 rfl
  obtain ⟨Z, zc, z⟩ := exists_closed_subgroup_mem_iff_commutator_mem (ProPGrothendieck.Ge M) cl
  have zn : Z.Normal := ⟨fun s m g => (z _).2 fun u o => by
    convert nm.conj_mem _ ((z s).1 m _ (Subgroup.Normal.conj_mem' ‹_› u o g)) g using 1
    group⟩
  have e : (fixedField (Z.map (restrictToConstants M))).fixingSubgroup = Z.map (restrictToConstants M) := InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_map_restrictToConstants M Z zc⟩
  refine ⟨fixedField (Z.map (restrictToConstants M)), (InfiniteGalois.normal_iff_isGalois _).1 (e.symm ▸ zn.map _ (restrictToConstants_surjective₂ M cv.2.2.1)), fun g => ⟨fun ⟨u, a, b⟩ c => ?_, fun h => ?_⟩⟩
  · refine ((hs_mem _).1 a _ (mem_algebraicClosure_iff.1 (restrictToConstants M g c).2)).symm.trans ?_
    exact congrArg Subtype.val ((mem_fixedField_iff _ _).1 c.2 _ ⟨_, (z _).2 b, rfl⟩)
  · obtain ⟨y, a, b⟩ := e.le ((IntermediateField.mem_fixingSubgroup_iff _ (restrictToConstants M g)).2 fun c o => Subtype.ext (h ⟨c, o⟩))
    refine ⟨y * g⁻¹, (hs_mem _).2 fun x o => ?_, (z _).1 (by rwa [inv_mul_cancel_right])⟩
    have : restrictToConstants M (y * g⁻¹) = 1 := by rw [map_mul, map_inv, b, mul_inv_cancel]
    exact (congrArg Subtype.val (DFunLike.congr_fun this ⟨x, mem_algebraicClosure_iff.2 o⟩) :)
theorem not_hasInfiniteOuterImage_tripod_of_inner {p : ℕ} [Fact p.Prime] {P : Set ℕ} (p2 : p ≠ 2) (hP : P = {p} ∨ P = Set.univ) [Algebra A K] [IsScalarTower A K Ω] [Algebra.IsAlgebraic A K] (gs : IsGaloisOverSubPadic p K) {M : IntermediateField A Ω} {D : Set (ValuationSubring M)}
    (cv : Cv M D) (na : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p}) (h : ∀ g : Ω ≃ₐ[M] Ω, (∀ c, g (algebraMap K Ω c) = algebraMap K Ω c) → ActsByInnerAutomorphism P M D g) (d : Algebra.trdeg K Ω = 1)
    (n : Transcendental K t) : ¬ HasInfiniteOuterImage₂ P K⟮t⟯ (tripodPlaces K t) := fun i => by
  have := cv.2.2.2.1
  obtain ⟨S, hS⟩ := cv.1
  have m3 : ∀ x ∈ M, x ∈ adjoin K (S : Set Ω) := (hS.ge.trans (adjoin_le_iff.2 (subset_adjoin K _)) : M ≤ (adjoin K (S : Set Ω)).restrictScalars A)
  have m4 : adjoin K (S : Set Ω) ≤ adjoin K M := adjoin.mono _ _ _ (hS ▸ subset_adjoin A _)
  have f := fg_adjoin_finset (F := K) S
  generalize adjoin K (S : Set Ω) = L at m3 m4 f
  have : Algebra.IsAlgebraic L Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) L fun a => m3 a a.2
  have d1 := (hs_tr L).trans d
  obtain ⟨T, t1, t2⟩ := fg_fin f d1 (F := M) (fun x => m3 x x.2) cv.2.2.2.2
  have m7 : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ T ∩ {W | W.comap ((algebraMap M Ω).codRestrict L fun x => m3 x x.2) ∈ D}) :=
    fun V v => ⟨fun o => ⟨t2 V v o, o⟩, And.right⟩
  obtain ⟨s, -, e⟩ := and_surfaceFunctionFieldExample.1 p P K Ω L _ t _ p2 hP gs f d1 (t1.inter_of_left _) (exists_commutator_notMem_nuS_descend (isAlgebraic_iff_of_constantExtension A K) m3 m4 m7 _ na) (isThreePointSet_of_transcendental n) i ⊤
  obtain ⟨u, a, b⟩ := ((actsByInnerAutomorphism_iff_change_constants (isAlgebraic_iff_of_constantExtension A K) m3 m4 m7 P).2 s (.ofRingEquiv (f := s.toRingEquiv) fun z => s.commutes ⟨z, m3 z z.2⟩) fun _ => rfl).2 (h _ (s.restrictScalars K).commutes)
  obtain ⟨v, c, o⟩ := e u a
  exact o (b v c)
theorem exists_field_trdeg_one_not_iu_tripod {p : ℕ} [Fact p.Prime] {P : Set ℕ} (p2 : p ≠ 2) (hP : P = {p} ∨ P = Set.univ) (sp : IsSubPadic p A) {M : IntermediateField A Ω} {D : Set (ValuationSubring M)}
    (cv : Cv M D) (na : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p}) {s : Ω ≃ₐ[M] Ω} (h : ActsByInnerAutomorphism P M D s) : ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Algebra A F) (_ : Algebra F Ω) (_ : IsScalarTower A F Ω),
      Algebra.IsAlgebraic A F ∧ IsGaloisOverSubPadic p F ∧ Algebra.trdeg F Ω = 1 ∧ (∀ c, s (algebraMap F Ω c) = algebraMap F Ω c) ∧ ∀ t : Ω, Transcendental F t → ¬ HasInfiniteOuterImage₂ P F⟮t⟯ (tripodPlaces F t) := by
  obtain ⟨F, g, f⟩ := exists_isGalois_ir_iff_fixes_constants P cv
  have := cv.2.2.2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap A F).injective
  have : IsScalarTower A F Ω := .of_algebraMap_eq fun _ => rfl
  have d : Algebra.trdeg F Ω = 1 := by rw [← cv.2.1, hs_tr, ← trdeg_add_eq A F (A := Ω), trdeg_eq_zero (R := A), zero_add]
  exact ⟨F, _, inferInstance, _, _, this, inferInstance, ⟨A, _, _, g, sp⟩, d, (f s).1 h, fun t => not_hasInfiniteOuterImage_tripod_of_inner p2 hP ⟨A, _, _, g, sp⟩ cv na (fun g => (f g).2) d⟩
theorem constantsFixedByKernel_ft_holds : FT := by
  rintro p _ P K Ω _ _ _ _ _ L C s p2 hP ⟨k, _, _, _, sp⟩ ⟨f, d, -, _, c⟩ na ir
  have pP : p ∈ P := by rcases hP with rfl | rfl <;> trivial
  obtain ⟨_, _⟩ : ∃ _ : Algebra k Ω, IsScalarTower k K Ω := let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra; ⟨_, .of_algebraMap_eq fun _ => rfl⟩
  have : CharZero k := (algebraMap k K).charZero
  have tK := (hs_tr L).symm.trans d
  have tr : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k K, trdeg_eq_zero, zero_add, tK]
  obtain ⟨⟨y, y1⟩, y2⟩ := (trdeg_ne_zero_iff.1 (d.trans_ne one_ne_zero)).1
  replace y2 : Transcendental k y := fun o => y2 (isAlgebraic_iff.2 (o.tower_top K))
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem tr _ (mem_adjoin_simple_self k y) y2).2
  obtain ⟨A, _, _, _, _, M, D, _, sA, cv, -, m3, m4, m7⟩ := exists_curve_model_over_subfield sp f d c y1
  have := cv.2.2.2.1
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  have ak : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic A x := fun x => (isAlgebraic_iff_of_constantExtension k K x).trans (isAlgebraic_iff_of_constantExtension k A x).symm
  obtain ⟨F, _, _, _, _, _, _, gs, dF, fx, ni⟩ := exists_field_trdeg_one_not_iu_tripod p2 hP sA cv ((actsByInnerAutomorphism_iff_change_constants ak m3 m4 m7 _).1 na)
    (((actsByInnerAutomorphism_iff_change_constants ak m3 m4 m7 P).2 s (.ofRingEquiv (f := s.toRingEquiv) fun z => s.commutes ⟨z, m3 z z.2⟩) fun _ => rfl).1 ir)
  replace fx : ∀ c, s (algebraMap F Ω c) = algebraMap F Ω c := fx
  have aF : ∀ x : Ω, IsAlgebraic F x ↔ IsAlgebraic K x := fun x => (isAlgebraic_iff_of_constantExtension A F x).trans (ak x).symm
  refine ⟨fun t E r tp e => ?_, ?_⟩
  · have tk : Transcendental k t := mt (isAlgebraic_iff_of_constantExtension k K t).2 tp.1
    have tA : Transcendental A t := mt (ak t).2 tp.1
    have tF : Transcendental F t := mt (aF t).1 tp.1
    have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem tr _ (mem_adjoin_simple_self k t) tk).2
    have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem tK _ (mem_adjoin_simple_self K t) tp.1).2
    have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem dF _ (mem_adjoin_simple_self F t) tF).2
    have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((hs_tr M).symm.trans cv.2.1) _ (mem_adjoin_simple_self A t) tA).2
    have rF : ∀ c, r (algebraMap F Ω c) = algebraMap F Ω c := fun c => (e _ ((aF _).1 (isAlgebraic_algebraMap c))).trans (fx c)
    have w : ∀ (B : Type) [Field B] [Algebra B Ω], (∀ c, r (algebraMap B Ω c) = algebraMap B Ω c) → ∃ u : Ω ≃ₐ[B⟮t⟯] Ω, ∀ x, u x = r x := fun B _ _ h =>
      ⟨.ofRingEquiv (f := r.toRingEquiv) fun y => ringEquiv_fixes_adjoin_of_fixes_generators r.toRingEquiv {t} h (fun _ o => o ▸ r.commutes (AdjoinSimple.gen K t)) _ y.2, fun _ => rfl⟩
    obtain ⟨r1, e1⟩ := w F rF
    obtain ⟨r2, e2⟩ := w A fun c => by rw [IsScalarTower.algebraMap_apply A F, rF]
    obtain ⟨r3, e3⟩ := w k fun c => by rw [IsScalarTower.algebraMap_apply k K]; exact (r.restrictScalars K).commutes _
    refine ((actsByInnerAutomorphism_iff_change_constants (fun _ => .rfl) (fun _ => id) (subset_adjoin _ _) (fun V v => not_iff_not.1 ((tp.2 V v).trans ((isThreePointSet_of_transcendental tp.1).2 V v).symm)) P).2 r r fun _ => rfl).1 ?_
    exact (actsByInnerAutomorphism_tripod_iff tk P r r3 e3).2 ((actsByInnerAutomorphism_tripod_iff tk P r2 r3 fun x => (e3 x).trans (e2 x).symm).1 ((actsByInnerAutomorphism_tripod_iff tA P r1 r2 fun x => (e2 x).trans (e1 x).symm).1 (ir_of_not_iu_tripod p2 pP gs tF dF (ni t tF) r1)))
  rintro rfl x ⟨q, q0, q1⟩
  have yF : Transcendental F y := mt ((aF y).trans (isAlgebraic_iff_of_constantExtension k K y)).1 y2
  by_contra o
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  refine ni y yF (hasInfiniteOuterImage_tripodPlaces j_fg by_holds tracesFixedStatement_holds p p2 gs yF dF (exists_commutator_notMem_nuS_tripod p yF dF (auxiliaryStatement_holds₃ p F F gs).1) ⟨q, natDegree_pos_of_aeval_root q0 q1 fun z => by simp, fun a => o ?_⟩)
  obtain ⟨c, rfl⟩ := a.mem_range_of_isRoot (i := algebraMap F Ω) (x := x) ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 q0) (by
    rwa [IsRoot, eval_map_algebraMap, ← algebraMap_int_eq, aeval_map_algebraMap])
  exact fx c
end ProPGrothendieck.HyperbolicCurves
