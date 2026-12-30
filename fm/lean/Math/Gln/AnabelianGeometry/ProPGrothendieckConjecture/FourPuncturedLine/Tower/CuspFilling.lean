import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LargestFreeTower

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
def localCoordinatesZeroOneInfinity {F : Type} [Field F] (u : F) : Fin 3 → F := ![u, u - 1, u⁻¹]
section
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] {u : F}
theorem cu_castSucc_eq_sbc (x : F) (i : Fin 3) : cu u x i.castSucc = localCoordinatesZeroOneInfinity u i := by fin_cases i <;> rfl
theorem map_tripodCoordinate (f : F →+* F') (i : Fin 3) : f (localCoordinatesZeroOneInfinity u i) = localCoordinatesZeroOneInfinity (f u) i := by fin_cases i <;> simp [localCoordinatesZeroOneInfinity]
theorem valuation_comap_lt_one_iff₁₉ (f : F →+* F') (V : ValuationSubring F') (z : F) : (V.comap f).valuation z < 1 ↔ V.valuation (f z) < 1 := by
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ValuationSubring.mem_comap, map_inv₀]
theorem valuation_mul_one_sub_ne_one_iff (V : ValuationSubring F) : V.valuation (u * (1 - u)) ≠ 1 ↔ ∃ i, V.valuation (localCoordinatesZeroOneInfinity u i) < 1 := by
  rw [Fin.exists_fin_succ, Fin.exists_fin_two, map_mul, Valuation.map_sub_swap]
  change _ ↔ V.valuation u < 1 ∨ V.valuation (u - 1) < 1 ∨ V.valuation u⁻¹ < 1
  rcases lt_trichotomy (V.valuation u) 1 with a | a | a
  · rw [Valuation.map_sub_eq_of_lt_right _ (by simpa using a), map_one, mul_one]
    exact iff_of_true a.ne (.inl a)
  · have := V.valuation.map_sub_le a.le (map_one _).le
    simp [a, this.lt_iff_ne]
  · rw [Valuation.map_sub_eq_of_lt_left _ (by simpa using a)]
    exact iff_of_true (one_lt_mul'' a a).ne' (.inr (.inr (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ a)))
theorem tripod_cusp_unique (V : ValuationSubring F) (h : u ≠ 0) {i j : Fin 3} (a : V.valuation (localCoordinatesZeroOneInfinity u i) < 1) (b : V.valuation (localCoordinatesZeroOneInfinity u j) < 1) : i = j := by
  have o : 0 < V.valuation u := by simpa [pos_iff_ne_zero]
  have l : V.valuation (u - 1) < 1 → V.valuation u = 1 := fun c => by simpa using V.valuation.map_one_add_of_lt c
  have m : V.valuation u⁻¹ < 1 → 1 < V.valuation u := fun c => by rwa [map_inv₀, inv_lt_one₀ o] at c
  fin_cases i <;> fin_cases j
  exacts [rfl, (a.ne (l b)).elim, (a.asymm (m b)).elim, (b.ne (l a)).elim, rfl, ((m b).ne' (l a)).elim, (b.asymm (m a)).elim, ((m a).ne' (l b)).elim, rfl]
theorem existsUnique_place_tripod_cusp (n : Transcendental k u) (a : k⟮u⟯ = ⊤) (i : Fin 3) : ∃! V : ValuationSubring F, (∀ c, algebraMap k F c ∈ V) ∧ V.valuation (localCoordinatesZeroOneInfinity u i) < 1 := by
  have m : u ∈ k⟮localCoordinatesZeroOneInfinity u i⟯ := by
    have := mem_adjoin_simple_self k (localCoordinatesZeroOneInfinity u i)
    fin_cases i
    exacts [this, by simpa [localCoordinatesZeroOneInfinity] using add_mem this (one_mem _), by simpa [localCoordinatesZeroOneInfinity] using inv_mem this]
  have n' : Transcendental k (localCoordinatesZeroOneInfinity u i) := fun o => n (isAlgebraic_iff.1 ((isAlgebraic_adjoin_simple o.isIntegral).1 ⟨u, m⟩))
  refine (existsUnique_congr fun V => and_congr_right' ?_).1 (existsUnique_place_at_zero n' (top_unique (a.ge.trans (adjoin_simple_le_iff.2 m))))
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, or_iff_right fun e : localCoordinatesZeroOneInfinity u i = 0 => n' (e ▸ isAlgebraic_zero)]
theorem existsUnique_place_sbc_lt_one (n : Transcendental k u) {M : IntermediateField k F} (e : M = k⟮u⟯) {w : M} (o : w = u) (i : Fin 3) :
    ∃! V : ValuationSubring M, (∀ c, algebraMap k M c ∈ V) ∧ V.valuation (localCoordinatesZeroOneInfinity w i) < 1 := by
  subst e
  exact existsUnique_place_tripod_cusp (fun a => n (o ▸ isAlgebraic_iff.1 a)) (lift_injective _ (by simp [o])) i
theorem ne_top_of_valuation_tripodCoordinate_lt_one {V : ValuationSubring F} (h : u ≠ 0) (h' : u ≠ 1) {i} (a : V.valuation (localCoordinatesZeroOneInfinity u i) < 1) : V ≠ ⊤ := by
  rintro rfl
  have := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 a).resolve_right (· trivial)
  fin_cases i <;> simp_all [localCoordinatesZeroOneInfinity, sub_eq_zero]
end
section
variable (p : ℕ) [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {t : Ω} (n : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω]
include n
theorem exists_tripod_proP_group (hι : Nonempty (Ω →+* PadicAlgCl p)) : (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : Pf G) (y : Fin 2 → G) (h : Ge K⟮t⟯ →* G),
    (∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ ξ : Fin 2 → P, ∃! t : G →* P, IsLocallyConstant t ∧ t ∘ y = ξ) ∧ Continuous h ∧ Function.Surjective h ∧
      h.ker = MaxProPUnramifiedKernel K⟮t⟯ {V | V.valuation (AdjoinSimple.gen K t * (1 - AdjoinSimple.gen K t)) ≠ 1} p) ∧
    (∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge K⟮t⟯, (∀ z, z ∈ V ↔ s.1 z ∈ V) ↔ ∀ x ∈ V, V.valuation (s.1 x - x) < 1) ∧
    ∀ i V W, IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K W → V.valuation (localCoordinatesZeroOneInfinity t i) < 1 → W.valuation (localCoordinatesZeroOneInfinity t i) < 1 → ∃ s : Ge K⟮t⟯, ∀ x, s.1 x ∈ W ↔ x ∈ V := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨a, b, c, d, -⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t n
  have cv : Cv K⟮t⟯ (⋃ c, {V | (∀ c, algebraMap K _ c ∈ V) ∧ V.valuation (localCoordinatesZeroOneInfinity (AdjoinSimple.gen K t) c) < 1}) := ⟨a, b, c, d, Set.finite_iUnion fun c =>
    Set.Subsingleton.finite fun _ u _ => (existsUnique_place_sbc_lt_one n rfl rfl c).unique u⟩
  obtain ⟨⟨m, hm⟩, hA, hx, hi, ψ, S, -, hψ, -, s, hN⟩ := geometricGroup_comparison p K Ω _ _ cv
  have pc := existsUnique_place_sbc_lt_one n.algebraicClosure (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}) (w := CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t)) rfl
  refine ⟨?_, hi, fun i V W a b c d => ?_⟩
  swap
  · have := isGalois_of_isAlgClosed_of_charZero K⟮t⟯
    have q : ∀ V, IsPlaceTrivialOnConstants K V → V.valuation (localCoordinatesZeroOneInfinity t i) < 1 → _ := fun V a c => (pc i).choose_spec.2 (V.comap (algebraMap _ Ω))
      ⟨fun z => a.2 _ (mem_algebraicClosure_iff.1 z.2), by rw [valuation_comap_lt_one_iff₁₉, map_tripodCoordinate]; exact c⟩
    obtain ⟨s, e, f⟩ := rep_conj _ (isClosed_Ge K⟮t⟯) V W fun x e => SetLike.ext_iff.1 ((q V a c).trans (q W b d).symm) ⟨x, (hx x).2 fun s => e s.1 s.2⟩
    exact ⟨⟨s, e⟩, f⟩
  choose V v1 v2 using pc
  have t0 : CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t) ≠ 0 := fun e => n ((show t = 0 from congrArg Subtype.val e) ▸ isAlgebraic_zero)
  have t1 : CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t) ≠ 1 := fun e => n ((show t = 1 from congrArg Subtype.val e) ▸ isAlgebraic_one)
  have e : S.card = 2 + 1 := by
    refine (Finset.card_bij (s := .univ) (fun (c : Fin 3) _ => ⟨V c, (v1 c).1, ne_top_of_valuation_tripodCoordinate_lt_one t0 t1 (v1 c).2⟩) (fun c _ => (s _).2 (Set.mem_iUnion.2 ⟨c, fun z => (v1 c).1 (algebraMap K _ z),
      by rw [valuation_comap_lt_one_iff₁₉, map_tripodCoordinate]; exact (v1 c).2⟩)) (fun a _ b _ o => tripod_cusp_unique _ t0 (v1 a).2 ((show V a = V b from congrArg Subtype.val o) ▸ (v1 b).2)) fun W o =>
        let ⟨c, u⟩ := Set.mem_iUnion.1 ((s W).1 o)
        ⟨c, Finset.mem_univ _, Subtype.ext (v2 c _ ⟨W.2.1, by rw [← map_tripodCoordinate, ← valuation_comap_lt_one_iff₁₉]; exact u.2⟩).symm⟩).symm.trans (Fintype.card_fin _)
  obtain rfl : m = 0 := ((gn_holds₂ _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _) ((RatFunc.algEquivOfTranscendental t n.algebraicClosure).trans
    (equivOfEq (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}).symm)).toRingEquiv (AlgEquiv.commutes _) m).1 hm
  obtain ⟨Q, _, _, _, _, π, α, β, x, hπ, h⟩ := exists_grp_and_pre p hA ⟨hι.some.comp (algebraMap _ Ω)⟩ hm S
  obtain ⟨y, f⟩ := exists_free_proP_basis h rfl e
  have k : (π.comp ψ.symm.toMonoidHom).ker = MaxProPUnramifiedKernel _ _ p := Subgroup.ext (ψ.surjective.forall.2 fun γ => .trans (by simp) ((hπ.2.2 γ).trans (hN γ).symm))
  have q : IsStableUnramifiedProPQuotient _ _ p _ := ⟨hπ.1.comp hψ, hπ.2.1.comp ψ.symm.surjective, k.ge, k ▸ normal_map_Nu ..⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt _ q
  refine ⟨Q, _, _, {}, y, _, f, q.1, q.2.1, k.trans (congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right'
      (and_congr_right' (forall₂_congr fun V hV => imp_congr_left (not_congr ?_))))))⟩
  rw [Set.mem_iUnion, Set.mem_ofPred_eq, valuation_mul_one_sub_ne_one_iff]
  exact exists_congr fun i => and_iff_right fun c => hV.2 _ (isAlgebraic_algebraMap c)
end
section
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group G] [TopologicalSpace G] [Pf G] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q)
theorem mem_procyclic_iff_mem_range (c : Multiplicative ℤ_[p] →ₜ* Q) (d : Q) : d ∈ ProcyclicUniformWeights.Cyc (c (ofAdd 1)) ↔ ∃ a, c a = d := by
  refine ⟨fun h => Subgroup.topologicalClosure_minimal _ (t := c.toMonoidHom.range) (Subgroup.zpowers_le.2 ⟨_, rfl⟩) (isCompact_range c.continuous).isClosed h, ?_⟩
  rintro ⟨a, rfl⟩
  refine PadicInt.denseRange_intCast.induction_on (p := fun a => c (ofAdd a) ∈ ProcyclicUniformWeights.Cyc (c (ofAdd 1))) a.toAdd
    ((Subgroup.isClosed_topologicalClosure _).preimage (c.continuous.comp continuous_ofAdd)) fun m => Subgroup.le_topologicalClosure _ ⟨m, ?_⟩
  simp only [← map_zpow, ← ofAdd_zsmul, zsmul_one]
omit [Pf Q] in
theorem map_cusp_relation {D : Type} [Group D] (t : Q →* D) : t (S.c 0 (ofAdd 1)) * (t (S.c 1 (ofAdd 1)) * (t (S.c 2 (ofAdd 1)) * t (S.c 3 (ofAdd 1)))) = 1 := by
  simpa [CuspidalExtension.rel, List.ofFn_succ] using congrArg t S.one
omit [Pf Q] in
theorem cusp_generator_ne_one₄ (i : Fin 3) : S.c i.castSucc (ofAdd 1) ≠ 1 := fun e => by
  obtain ⟨t, ⟨-, -, -, h⟩, -⟩ := S.univ _ (CurveSurfaceGroup.as_zmodp (p := p)) 1 1 ![ofAdd 1, ofAdd 1, ofAdd 1, ofAdd (-3)] (by
    simp [CuspidalExtension.rel, List.ofFn_succ, -ofAdd_neg, ← ofAdd_add]; norm_num)
  have := h i.castSucc
  rw [e, map_one] at this
  fin_cases i <;> exact zero_ne_one (α := ZMod p) this
omit [Pf Q] in
include S in
theorem free_of_rank_three (hp : p ≠ 2) : FreeGroupTowers.Fr p Q 3 := by
  obtain ⟨a, fe⟩ := exists_free_proP_basis (p := p) (α := S.a) (β := S.b) (x := fun i => S.c i (ofAdd 1)) ⟨S.one, S.univ⟩ rfl rfl
  refine ⟨hp, fun N o _ => S.pro ⟨N, o⟩, by omega, fun i => ⟨a i, trivial⟩, fun G _ _ o v => ?_⟩
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := fe G o v
  refine ⟨t.comp (Subgroup.subtype _), ⟨t1.comp_continuous continuous_subtype_val, congrFun t2⟩, fun s ⟨s1, s2⟩ => ?_⟩
  rw [← t3 (s.comp ((MonoidHom.id Q).codRestrict ⊤ Subgroup.mem_top)) ⟨s1.comp_continuous (continuous_id.subtype_mk _), funext s2⟩]
  rfl
theorem exists_surfaceGroup_filling_last_cusp (φ : Q →ₜ* G) (s : Function.Surjective φ) (o : φ (S.c 3 (ofAdd 1)) = 1) (y : Fin 2 → G)
    (f : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ ξ : Fin 2 → P, ∃! t : G →* P, IsLocallyConstant t ∧ t ∘ y = ξ) :
    ∃ S₀ : CuspidalExtension.ProPSurfaceGroup p 0 3 G, (φ.toMonoidHom.ker : Set Q) = closure (Subgroup.normalClosure {S.c 3 (ofAdd 1)} : Set Q) ∧ ∀ i a, φ (S.c i.castSucc a) = S₀.c i a := by
  have A : ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ (t : Q →* D) (t' : G →* D), IsLocallyConstant t → IsLocallyConstant t' → t (S.c 3 (ofAdd 1)) = 1 →
      t' (φ (S.c 0 (ofAdd 1))) = t (S.c 0 (ofAdd 1)) → t' (φ (S.c 1 (ofAdd 1))) = t (S.c 1 (ofAdd 1)) → ∀ q, t' (φ q) = t q := fun D _ _ d t t' a b c e g => by
    have l : t' (φ (S.c 3 (ofAdd 1))) = t (S.c 3 (ofAdd 1)) := by rw [o, c, map_one]
    have m := (map_cusp_relation S (t'.comp φ.toMonoidHom)).trans (map_cusp_relation S t).symm
    change t' (φ _) * (t' (φ _) * (t' (φ _) * t' (φ _))) = _ at m
    rw [e, g, l, mul_right_inj, mul_right_inj, mul_left_inj] at m
    refine DFunLike.congr_fun ((S.univ D d 1 1 (fun i => t (S.c i (ofAdd 1))) (by simpa [CuspidalExtension.rel, List.ofFn_succ] using map_cusp_relation S t)).unique
      (y₁ := t'.comp φ.toMonoidHom) ⟨b.comp_continuous φ.continuous, nofun, nofun, fun i => ?_⟩ ⟨a, nofun, nofun, fun _ => rfl⟩)
    fin_cases i
    exacts [e, g, m, l]
  have A' : ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ (t t' : G →* D), IsLocallyConstant t → IsLocallyConstant t' →
      t' (φ (S.c 0 (ofAdd 1))) = t (φ (S.c 0 (ofAdd 1))) → t' (φ (S.c 1 (ofAdd 1))) = t (φ (S.c 1 (ofAdd 1))) → t' = t := fun D _ _ d t t' a b e g =>
    MonoidHom.ext (s.forall.2 (A D d (t.comp φ.toMonoidHom) t' (a.comp_continuous φ.continuous) b ((congrArg t o).trans t.map_one) e g))
  have B : ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ a b : D, ∃ t : G →* D, IsLocallyConstant t ∧ t (φ (S.c 0 (ofAdd 1))) = a ∧ t (φ (S.c 1 (ofAdd 1))) = b := fun D _ _ d a b => by
    choose T u _ using f D d
    obtain ⟨ξ, e⟩ := Finite.injective_iff_surjective.1 (show Function.Injective fun ξ => ![T ξ (φ (S.c 0 (ofAdd 1))), T ξ (φ (S.c 1 (ofAdd 1)))] from fun ξ η e => by
      rw [← (u ξ).2, A' D d _ _ (u η).1 (u ξ).1 (congrFun e 0) (congrFun e 1), (u η).2]) ![a, b]
    exact ⟨T ξ, (u ξ).1, congrFun e 0, congrFun e 1⟩
  have r : φ (S.c 0 (ofAdd 1)) * (φ (S.c 1 (ofAdd 1)) * φ (S.c 2 (ofAdd 1))) = 1 := by simpa [o] using map_cusp_relation S φ.toMonoidHom
  refine ⟨⟨1, 1, fun i => φ.comp (S.c i.castSucc), fun U => ?_, by simpa [CuspidalExtension.rel, List.ofFn_succ] using r, fun D _ _ d _ _ w e => ?_⟩,
    subset_antisymm (fun q a => by_contra fun b => ?_) (closure_minimal (Subgroup.normalClosure_le_normal (by simpa using o)) (isClosed_singleton.preimage φ.continuous)), fun _ _ => rfl⟩
  · rw [← U.toSubgroup.index_comap_of_surjective (f := φ.toMonoidHom) s]
    exact S.pro (U.comap _ φ.continuous)
  · obtain ⟨t, a, b, c⟩ := B D d (w 0) (w 1)
    refine ⟨t, ⟨a, nofun, nofun, fun i => ?_⟩, fun t' ⟨g, _, _, l⟩ => A' D d t t' a g ((l 0).trans b.symm) ((l 1).trans c.symm)⟩
    have m : w 0 * (w 1 * w 2) = 1 := by simpa [CuspidalExtension.rel, List.ofFn_succ] using e
    rw [← t.map_one, ← r, map_mul, map_mul, b, c, mul_right_inj, mul_right_inj] at m
    fin_cases i
    exacts [b, c, m.symm]
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q) (U := (q * ·) ⁻¹' (closure (Subgroup.normalClosure {S.c 3 (ofAdd 1)} : Set Q))ᶜ)
    (isClosed_closure.isOpen_compl.preimage (by fun_prop)) (by simpa using b)
  let V := Subgroup.normalClosure {S.c 3 (ofAdd 1)} ⊔ U.toSubgroup
  have v : IsOpen (V : Set Q) := Subgroup.isOpen_mono le_sup_right U.isOpen
  obtain ⟨e, w⟩ := S.pro ⟨V, v⟩
  have := V.quotient_finite_of_isOpen v
  have := QuotientGroup.discreteTopology v
  obtain ⟨t, c, d, g⟩ := B (Q ⧸ V) (.of_card w) (S.c 0 (ofAdd 1)) (S.c 1 (ofAdd 1))
  have := A _ (.of_card w) (QuotientGroup.mk' V) t ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) c
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left (Subgroup.subset_normalClosure rfl))) d g q
  rw [show φ q = 1 from a, map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
  obtain ⟨x, x1, z, z1, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 this
  exact u (U.inv_mem z1) (subset_closure (by simpa using x1))
end
end ProPGrothendieck.FourPuncturedLine.G
