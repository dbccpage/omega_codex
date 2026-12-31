import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.BelyiMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.Tripod.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem or_lt {A B : Type} [Field A] [Field B] (f : A →+* B) (V : ValuationSubring B) (y : A) : (V.comap f).valuation y < 1 ↔ V.valuation (f y) < 1 := by
  simp [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
theorem or_eq {A B : Type} [Field A] [Field B] (f : A →+* B) (V : ValuationSubring B) (y : A) (h : V.valuation (f y) = 1) : (V.comap f).valuation y = 1 :=
  ((ValuationSubring.valuation_le_one_iff _ y).2 (HyperbolicCurves.mem_and_inv_mem_of_valuation_eq_one₂ h).1).eq_of_not_lt fun o => ((or_lt f V y).1 o).ne h
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem place_comap_algEquiv₂ {V : ValuationSubring Ω} (p : IsPlaceTrivialOnConstants k V) (θ : Ω ≃ₐ[k] Ω) : IsPlaceTrivialOnConstants k (V.comap (θ : Ω →+* Ω)) :=
  ⟨fun e => p.1 (top_unique fun x _ => by
    have : θ.symm x ∈ V.comap (θ : Ω →+* Ω) := e.ge trivial
    simpa using this), fun x a => p.2 _ (a.algHom θ.toAlgHom)⟩
variable [CharZero k] [IsAlgClosed Ω] (d : Algebra.trdeg k Ω = 1)
include d
theorem or_fin {E : IntermediateField k Ω} (f : E.FG) (x : E) : {W : ValuationSubring E | (∀ c, algebraMap k E c ∈ W) ∧ x ∉ W}.Finite := by
  by_cases n : IsAlgebraic k x
  · exact Set.finite_empty.subset fun W m => m.2 (mem_valuationSubring_of_isIntegral_base W m.1 n.isIntegral)
  replace n : Transcendental k x.1 := fun a => n (isAlgebraic_iff.2 a)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self k x.1) n).2
  refine (klF (adjoin_simple_le_iff.2 x.2) f (HyperbolicCurves.finite_tripodPlaces n)).subset fun W m => ⟨m.1, .inr (.inl ?_)⟩
  rw [inv_inv]
  exact m.2
variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
theorem or_by {u : Ω} (n : Transcendental k u) {S : Set Ω} (f : S.Finite) : ∃ ρ : Ω ≃ₐ[k] Ω, ∀ V, IsPlaceTrivialOnConstants k V → V.valuation u = 1 → V.valuation (1 - u) = 1 → ∀ z ∈ S,
    ρ z ∈ V ∧ ∀ s : Ω ≃ₐ[k] Ω, s u = u → (∀ y ∈ V, V.valuation (s y - y) < 1) → s (ρ z) = ρ z := by
  have g : (adjoin k (insert u S)).FG := fg_adjoin_of_finite (f.insert u)
  have m : ∀ z ∈ S, z ∈ adjoin k (insert u S) := fun z o => subset_adjoin k _ (.inr o)
  have a := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d (adjoin k (insert u S)) (subset_adjoin k _ (.inl rfl)) n
  generalize adjoin k (insert u S) = E at g m a
  have := f.to_subtype
  obtain ⟨w, ⟨t, b⟩, c⟩ := ProSigmaFreeGroups.by_main k Ω E (⋃ z : S, {W | (∀ c, algebraMap k E c ∈ W) ∧ ⟨z.1, m z z.2⟩ ∉ W})
    ⟨g, a.1, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, a.2, Set.finite_iUnion fun z => or_fin d g _⟩
  obtain ⟨ρ, e⟩ := HyperbolicCurves.exists_algEquiv_map_transcendental_eq d (t := w.1) (fun a => t (isAlgebraic_iff.2 a)) n
  refine ⟨ρ, fun V p v1 v2 z o => ?_⟩
  have q := place_comap_algEquiv₂ p ρ
  have w1 : (V.comap (ρ : Ω →+* Ω)).valuation w.1 = 1 := or_eq _ _ _ (by simpa [e] using v1)
  have w2 : (V.comap (ρ : Ω →+* Ω)).valuation (w.1 - 1) = 1 := or_eq _ _ _ (by rw [Valuation.map_sub_swap] at v2; simpa [e] using v2)
  refine ⟨by_contra fun h => (c _ q (Set.mem_iUnion.2 ⟨⟨z, o⟩, fun c => q.2 _ (isAlgebraic_algebraMap c), h⟩)).2 ⟨or_eq _ _ _ w1, or_eq _ _ _ w2⟩, fun s r i => ?_⟩
  have := b _ q w1 w2 ((ρ.trans s).trans ρ.symm) (by simp [e, r, AlgEquiv.symm_apply_eq]) (fun y h => (or_lt ..).2 (by simpa using i _ h)) z (m z o)
  simpa [AlgEquiv.symm_apply_eq] using this
end
theorem or_T (X : Bd) (z : X.Ω) : z ∈ X.T ↔ ∀ s ∈ klJ X.F X.C, s.1 z = z :=
  (mem_fixedField_iff _ _).trans ⟨fun h s m => h _ ⟨s, Subgroup.mem_sInf.2 fun _ u => (klI _ _).1 u.2.2.2 m, rfl⟩, fun h _ ⟨s, m, e⟩ => e ▸ HyperbolicCurves.apply_eq_of_mem_unramifiedKernel_univ h s m⟩
theorem or_holds : TowerImagesDirected := by
  intro X φ ψ y
  have : CharZero X.kb := charZero_of_injective_algebraMap (algebraMap X.L _).injective
  have : IsAlgClosed X.kb := (algebraicClosure.isAlgClosure X.L X.Ω).isAlgClosed
  have := X.alg
  have : Algebra.IsAlgebraic ℚ X.kb := .trans ℚ X.L _
  have al : ∀ x : X.Ω, IsAlgebraic X.kb x ↔ IsAlgebraic X.L x := fun x => ⟨(·.restrictScalars _), (·.tower_top _)⟩
  have pl : ∀ V : ValuationSubring X.Ω, IsPlaceTrivialOnConstants X.kb V ↔ IsPlaceTrivialOnConstants X.L V := fun V => and_congr_right' (forall_congr' fun x => imp_congr_left (al x))
  have d : Algebra.trdeg X.kb X.Ω = 1 := by rw [← X.one, klT, ← trdeg_add_eq X.L X.kb (A := X.Ω), trdeg_eq_zero (R := X.L), zero_add]
  obtain ⟨u, ⟨n, a, b⟩, -, -, b'⟩ := X.tri
  obtain ⟨B, g⟩ := X.fg
  choose c hc using fun W : ValuationSubring X.F => show ∃ c, c ∈ W → W = ⊤ from (em (W = ⊤)).elim (fun e => ⟨0, fun _ => e⟩) fun e =>
    (not_forall.1 fun o => e (top_unique fun x _ => o x)).imp fun _ o => (absurd · o)
  let R : Set X.Ω := B ∪ (fun W => (c W).1) '' X.C
  have f : R.Finite := B.finite_toSet.union (X.fin.image _)
  obtain ⟨ρ, h⟩ := or_by d (u := u) (fun o => n ((al u).1 o)) (((f.image φ).union (f.image ψ)).insert y)
  replace h : ∀ s : Ge X.F, ∀ V, IsPlaceTrivialOnConstants X.L V → V.comap (algebraMap X.F X.Ω) ∉ X.C → (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → ∀ z ∈ insert y (φ '' R ∪ ψ '' R), ρ z ∈ V ∧ s.1 (ρ z) = ρ z :=
    fun s V p o i z m => (h V ((pl V).2 p) (b V p o) (b' V p o) z m).imp_right fun e => e (.ofRingEquiv (f := s.1.toRingEquiv) fun x => (mem_Ge_iff_fixes_algebraic ..).1 s.2 _ (mem_algebraicClosure_iff.1 x.2))
      (a s (Subgroup.mem_sInf.2 fun _ u => u.2.2.2 V p o s i)) i
  have k : ∀ θ : X.A, θ '' R ⊆ φ '' R ∪ ψ '' R → ∀ z ∈ X.T, ρ (θ z) ∈ X.T := fun θ r z m => (or_T ..).2 fun s ⟨V, p, o, i⟩ => by
    have h := fun x e => h s V p o i _ (.inr (r ⟨x, e, rfl⟩))
    let τ := θ.trans ρ
    let σ : X.Ω ≃+* X.Ω := (τ.toRingEquiv.trans s.1.toRingEquiv).trans τ.toRingEquiv.symm
    have e : ∀ x, τ (σ x) = s.1 (τ x) := fun x => τ.apply_symm_apply _
    have j : ∀ x, IsAlgebraic X.L x → σ x = x := fun x l => τ.injective ((e x).trans ((mem_Ge_iff_fixes_algebraic ..).1 s.2 _ ((al _).1 (((al x).2 l).algHom τ.toAlgHom))))
    have q := (pl _).1 (place_comap_algEquiv₂ ((pl V).2 p) τ)
    have := (or_T ..).1 m ⟨.ofRingEquiv (f := σ) fun x => ringEquiv_fixes_adjoin_of_fixes_generators σ B (fun c => j _ (isAlgebraic_algebraMap c)) (fun x l => τ.injective ((e x).trans (h x (.inl l)).2)) _ (g.ge x.2), (mem_Ge_iff_fixes_algebraic ..).2 j⟩
      ⟨_, q, fun l => q.1 (top_unique fun x _ => mem_valuationSubring_of_isIntegral_base (K := X.F) (V.comap (τ : X.Ω →+* X.Ω)) (fun y => (hc ((V.comap (τ : X.Ω →+* X.Ω)).comap (algebraMap X.F X.Ω)) (h _ (.inr ⟨_, l, rfl⟩)).1).ge trivial) (Algebra.IsIntegral.isIntegral x)), fun x l => (or_lt ..).2 (by
        rw [map_sub]; exact (congrArg (fun a => V.valuation (a - τ x)) (e x)).trans_lt (i _ l))⟩
    exact (e z).symm.trans (congrArg τ this)
  exact ⟨ρ, (or_T ..).2 fun s ⟨V, p, o, i⟩ => (h s V p o i y (.inl rfl)).2, fun z m => ⟨k φ Set.subset_union_left z m, k ψ Set.subset_union_right z m⟩⟩
theorem or_of (_ : W0) : TowerImagesDirected := or_holds
end ProPGrothendieck.Birational₂
