import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.ChangeOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.Tripod.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CuspFromInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.BelyiPolynomial
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.LevelMaps.ThricePuncturedLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial AbsoluteGrothendieck
def trivialActionKeepsCoveringsCusps (n : ℕ) : Prop := ForAllCurvesOverTower n fun _ P K Ω _ _ _ L C => ∀ τ : Ω ≃+* Ω, (∀ x, IsAlgebraic K (τ x) ↔ IsAlgebraic K x) → ActsTriviallyOnProGroup P L C τ → ∀ x, (∀ s ∈ NuS L C P, s.1 x = x) →
  (∀ s ∈ ProPGrothendieck.Ge L, s x = x → s (τ x) = τ x) ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∈ C → (τ x ∈ V ↔ x ∈ V)
theorem trivialActionKeepsCoveringsCusps_of_covering {n : ℕ} (sm : TowerCoveringProperty n) : trivialActionKeepsCoveringsCusps n := by
  intro p _ P K Ω _ _ _ _ _ L _ C p2 pP g f d c na τ al sa x hx
  have fx : ∀ u w : ProPGrothendieck.Ge L, w * u⁻¹ ∈ NuS L C P → u.1 x = x → w.1 x = x := fun u w m e => by
    have : w.1 (u.1.symm x) = x := hx _ m
    rwa [u.1.symm_apply_eq.2 e.symm] at this
  refine ⟨fun s m e => ?_, fun V pl hC => ?_⟩
  · obtain ⟨v, w, a, -, b⟩ := sa ⟨s, m⟩
    exact (a x).2.trans (congrArg τ (fx _ w b e))
  obtain ⟨M, le, xM, fM, hM⟩ : ∃ M : IntermediateField K Ω, L ≤ M ∧ x ∈ M ∧ M.FG ∧ ∀ s : Ω ≃ₐ[L] Ω, s x = x → ∀ z ∈ M, s z = z :=
    ⟨L ⊔ K⟮x⟯, le_sup_left, (le_sup_right : K⟮x⟯ ≤ _) (mem_adjoin_simple_self K x), fg_sup f (fg_adjoin_of_finite (Set.finite_singleton x)), fun s e z m =>
      hs_fix s (S := {y | s y = y}) (fun _ => id) z ((sup_le (fun y q => subset_adjoin K _ (s.commutes ⟨y, q⟩)) (adjoin.mono K _ _ (Set.singleton_subset_iff.2 e)) : L ⊔ K⟮x⟯ ≤ adjoin K {y | s y = y}) m)⟩
  have := hs_alg le
  obtain ⟨fD, -, -, kl, -⟩ := kl_main p P K Ω L M le C _ f fM d c rfl
  refine (mem_iff_mem_of_stabilizer_le (p := p) fM (by rw [← d, hs_tr, hs_tr]) fD (sm p P K Ω L C p2 pP g f d c na M le _ fM le_rfl fD).1 pl (V' := V.comap (τ : Ω →+* Ω))
    ⟨fun e => pl.1 (eq_top_iff.2 fun y _ => τ.apply_symm_apply y ▸ (e.ge trivial : τ.symm y ∈ V.comap (τ : Ω →+* Ω))), fun y hy => pl.2 _ ((al y).2 hy)⟩ hC (fun u hu => ?_) xM).symm
  obtain ⟨v, w, a, -, b⟩ := sa ⟨hsU u.1 fun z m => u.1.commutes ⟨z, le m⟩, (hs_mem _).2 ((hs_mem _).1 u.2)⟩
  refine ⟨⟨hsU w.1 (hM _ (fx _ w b (u.1.commutes ⟨x, xM⟩))), (hs_mem _).2 ((hs_mem _).1 w.2)⟩, fun z => (hu (τ z)).trans (iff_of_eq (congrArg (· ∈ V) (a z).2)), ?_⟩
  exact (kl _ _ fun _ => rfl).2 pP (fun s m => hM _ (hx s m)) b
theorem hasInfiniteOuterImage_tripod {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {m : ℕ} (fg : TowerFiniteImageAutomorphism m) (be : ThreePointBranchedMap) (cf : trivialActionKeepsCoveringsCusps m) (p : ℕ) [Fact p.Prime] (p2 : p ≠ 2) (gs : IsGaloisTowerOverSubPadic p m K) {t : Ω} (n : Transcendental K t) (d : Algebra.trdeg K Ω = 1)
    (na : ∃ x y : ProPGrothendieck.Ge K⟮t⟯, x * y * x⁻¹ * y⁻¹ ∉ NuS K⟮t⟯ (tripodPlaces K t) {p}) (mi : MissesAlgebraicNumber K) : HasInfiniteOuterImage₂ Set.univ K⟮t⟯ (tripodPlaces K t) := by
  by_contra i
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  obtain ⟨d1, _⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K t) n
  have := isGalois_of_isAlgClosed_of_charZero K⟮t⟯
  have f : K⟮t⟯.FG := fg_adjoin_of_finite (by simp)
  obtain ⟨q, q0, q1⟩ := mi
  obtain ⟨a, a1, a2⟩ : ∃ a ∈ ((q.map (Int.castRingHom K)).map (algebraMap K Ω)).roots, a ∉ (algebraMap K Ω).range := by
    by_contra! o
    exact q1 (.of_splits_map _ (IsAlgClosed.splits _) o)
  have az : IsAlgebraic ℤ a := ⟨q, ne_zero_of_natDegree_gt q0, by
    have := (mem_roots'.1 a1).2
    rwa [IsRoot, eval_map_algebraMap, ← algebraMap_int_eq, aeval_map_algebraMap] at this⟩
  have ak : IsAlgebraic K a := az.extendScalars (algebraMap ℤ K).injective_int
  obtain ⟨s, hs⟩ : ∃ s : Ω ≃ₐ[K⟮t⟯] Ω, s a ≠ a := by
    by_contra! o
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K⟮t⟯) a).2 o
    obtain ⟨c, rfl⟩ := mem_bot.1 ((algebraicClosure_adjoin_transcendental_eq_bot n).le (mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 ak)))
    exact a2 ⟨c, rfl⟩
  obtain ⟨θ, h1, h2⟩ := fg p _ K Ω _ _ p2 (Set.mem_univ p) gs f d1 (finite_tripodPlaces n) na i (s.restrictScalars K) ⟨t, mem_adjoin_simple_self K t, n, s.commutes (AdjoinSimple.gen K t)⟩
    (fun x => ⟨fun m => s.injective (s.commutes ⟨_, m⟩) ▸ m, fun m => (s.commutes ⟨x, m⟩ : s x = x).symm ▸ m⟩) fun V => iff_of_eq (congrArg _ (comap_algEquiv_comap_algebraMap_eq _ V s).symm)
  obtain ⟨x, tx, hx⟩ := be K Ω t a n az
  have nx : Transcendental K x := fun o => n (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 o) tx))
  have fx := apply_eq_of_mem_unramifiedKernel_univ (L := K⟮t⟯) (C := tripodPlaces K t) (x := x) fun s ⟨V, v, c, e⟩ => (hx V v (valuation_mul_one_sub_eq_one_of_notMem_tripodPlaces n v c)).2.2.2 _ e
  have H : ∀ τ : Ω ≃ₐ[K] Ω, ActsTriviallyOnProGroup Set.univ K⟮t⟯ (tripodPlaces K t) τ.toRingEquiv → preservesFieldAndFourPlaces x (⟨a, mem_algebraicClosure_iff.2 ak⟩ : algebraicClosure K Ω) τ.toRingEquiv := fun τ h => by
    have c := cf p _ K Ω _ _ p2 (Set.mem_univ p) gs f d1 (finite_tripodPlaces n) na τ.toRingEquiv (fun x => isAlgebraic_algHom_iff τ.toAlgHom τ.injective) h
    refine ⟨fun c => ⟨⟨τ c, (map_mem_algebraicClosure_iff τ.toAlgHom).2 c.2⟩, rfl⟩, fun g u v => (c x fx).1 (.ofRingEquiv (f := g) fun y =>
      ringEquiv_fixes_adjoin_of_fixes_generators g {x} (fun c => u (algebraMap K _ c)) (by simpa using v) _ (adjoin_simple_le_iff.2 tx y.2)) ((mem_Ge_iff_fixes_algebraic ..).2 fun y m => u ⟨y, mem_algebraicClosure_iff.2 m⟩) v, fun V b => ?_⟩
    have k : ∀ w, (∀ s ∈ NuS K⟮t⟯ (tripodPlaces K t) Set.univ, s.1 w = w) → (V.valuation x = 1 → V.valuation (1 - x) = 1 → V.valuation (x - a) = 1 → w ∈ V) → τ w ∈ V → w ∈ V := fun w u v m => by
      by_contra o
      have pl : IsPlaceTrivialOnConstants K V := ⟨fun e => o (e.ge trivial), fun y m => b ⟨y, mem_algebraicClosure_iff.2 m⟩⟩
      exact o (((c w u).2 V pl (by_contra fun z => let ⟨a, b, c, _⟩ := hx V pl (valuation_mul_one_sub_eq_one_of_notMem_tripodPlaces n pl z); o (v a b c))).1 m)
    refine ⟨k x fx fun a _ _ => (mem_and_inv_mem_of_valuation_eq_one₂ a).1, fun c hc => k _ (fun s m => by rw [map_inv₀, map_sub, fx s m, (mem_Ge_iff_fixes_algebraic ..).1 s.2 (algebraMap _ Ω c) (mem_algebraicClosure_iff.1 c.2)]) fun u v w => (mem_and_inv_mem_of_valuation_eq_one₂ ?_).2⟩
    rcases hc with rfl | rfl | rfl
    exacts [by simpa using u, by rw [map_one, V.valuation.map_sub_swap, v], w]
  have := tripodFixed_key (by rw [← d, ← trdeg_add_eq K (algebraicClosure K Ω) (A := Ω), trdeg_eq_zero (R := K), zero_add]) nx.algebraicClosure (H (θ * s.restrictScalars K) h2) (H (θ * s.restrictScalars K).symm (sa_symm h2))
  exact hs ((h1 _ (ak.algHom (s.restrictScalars K).toAlgHom)).symm.trans this)
theorem towerInfiniteImageOfTripod_of_finiteImage (gtp : ProPGrothendieck.HyperbolicCurves.GT') (hsm : ∀ n, ProPGrothendieck.HyperbolicCurves.TowerCoveringProperty n) (n : ℕ) (ft : ProPGrothendieck.HyperbolicCurves.FT) (fg : ProPGrothendieck.HyperbolicCurves.TowerFiniteImageAutomorphism n) : ProPGrothendieck.HyperbolicCurves.TowerInfiniteImageOfTripod n := by
  intro p _ P K Ω _ _ _ _ _ L _ C p2 pP g f d c na h
  obtain ⟨k, _, _, _, sp⟩ := (gtp p n K K g).2.2
  have d' := (hs_tr L).symm.trans d
  obtain ⟨⟨t, tl⟩, ht⟩ := (trdeg_ne_zero_iff.1 (d.trans_ne one_ne_zero)).1
  replace ht : Transcendental K t := fun o => ht (isAlgebraic_iff.2 o)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d' _ (mem_adjoin_simple_self K t) ht).2
  rcases h with h | ⟨rfl, mi⟩
  · intro U
    obtain ⟨s, m, e⟩ := hasInfiniteOuterImage_of_tripod ft sp p2 (.inl rfl) f d c na tl ht (hasTripodInfiniteImage_transfer h (isThreePointSet_of_transcendental ht)) U
    refine ⟨s, m, fun t a => (e t a).imp fun u b => ⟨b.1, mt (fun o => Subgroup.map_mono ?_ o) b.2⟩⟩
    exact sInf_le_sInf fun W o => ⟨o.1, o.2.1, fun q i j => (o.2.2.1 q i j : q = p) ▸ pP, o.2.2.2⟩
  · have : CharZero k := (algebraMap k K).charZero
    have := Algebra.IsAlgebraic.trans k K (AlgebraicClosure K)
    exact hasInfiniteOuterImage_of_tripod ft sp p2 (.inr rfl) f d c na tl ht (hasInfiniteOuterImage_tripod fg by_holds (trivialActionKeepsCoveringsCusps_of_covering (hsm n)) p p2 g ht d' (exists_commutator_notMem_nuS_tripod p ht d' (emb p _ k sp).1) mi)
end ProPGrothendieck.HyperbolicCurves
