import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main

noncomputable section
namespace ProPGrothendieck.ModelsAndCentres
open IntermediateField Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L M : IntermediateField K Ω}
theorem dn_fg (h : M ≤ L) (f : L.FG) (d : Algebra.trdeg K Ω = 1) [Algebra.IsAlgebraic M Ω] : M.FG := by
  obtain ⟨t, n⟩ := (trdeg_ne_zero_iff.1 (((hs_tr M).trans d).trans_ne one_ne_zero)).transcendental
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero d K⟮t.1⟯ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen K t.1, fun o => n (isAlgebraic_iff.2 (isAlgebraic_iff.1 o :))⟩⟩)
  have le : K⟮t.1⟯ ≤ M := adjoin_simple_le_iff.2 t.2
  obtain ⟨S, rfl⟩ := f
  have := finiteDimensional_adjoin (K := K⟮t.1⟯) (S := (S : Set Ω)) fun x _ => Algebra.IsIntegral.isIntegral x
  have l : extendScalars le ≤ adjoin K⟮t.1⟯ (S : Set Ω) := fun x m => (show adjoin K (S : Set Ω) ≤ (adjoin K⟮t.1⟯ (S : Set Ω)).restrictScalars K from adjoin_le_iff.2 (subset_adjoin K⟮t.1⟯ _)) (h m)
  have : FiniteDimensional K⟮t.1⟯ (extendScalars le) := Module.Finite.of_injective (inclusion l).toLinearMap (inclusion l).injective
  obtain ⟨T, e⟩ := intermediateField_fg_of_finiteDimensional (extendScalars le)
  replace e := congrArg (restrictScalars K) e
  rw [adjoin_adjoin_left, extendScalars_restrictScalars] at e
  exact e ▸ fg_adjoin_of_finite ((Set.finite_singleton _).union T.finite_toSet)
theorem dn_mod [Algebra.IsAlgebraic L Ω] (f : L.FG) {C : Set (ValuationSubring L)} (fc : C.Finite) : ∃ A : Finset Ω, L = adjoin K A ∧ ∀ P (V : ValuationSubring Ω), (∀ c, algebraMap K Ω c ∈ V) →
    (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → s ∈ (NuS L C P).map (Ge L).subtype := by
  classical
  obtain ⟨S, m⟩ := f
  choose c hc using fun W : ValuationSubring L => show ∃ c, c ∈ W → W = ⊤ from (em (W = ⊤)).elim (fun e => ⟨0, fun _ => e⟩) fun e =>
    (not_forall.1 fun o => e (top_unique fun x _ => o x)).imp fun _ o => (absurd · o)
  refine ⟨S ∪ fc.toFinset.image fun W => (c W).1, le_antisymm (m.ge.trans (adjoin.mono _ _ _ Finset.subset_union_left)) (adjoin_le_iff.2 fun x o => (Finset.mem_union.1 o).elim
    (fun o => m.le (subset_adjoin _ _ o)) fun o => let ⟨W, _, e⟩ := Finset.mem_image.1 o; e ▸ (c W).2), fun P V v1 v2 s i => ?_⟩
  have f : ∀ x ∈ V, (s x - x)⁻¹ ∈ V → s x = x := fun x w u => sub_eq_zero.1 ((V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 (i x w))).resolve_right (· u))
  have al : ∀ x, IsAlgebraic K x → x ∈ V := fun x w => mem_valuationSubring_of_isIntegral_base V v1 w.isIntegral
  by_cases w : V = ⊤
  · exact (show s = 1 from AlgEquiv.ext fun x => f x (w.ge trivial) (w.ge trivial)) ▸ one_mem _
  exact ⟨⟨s, fun x => f x (al _ x.2) (al _ ((IsAlgebraic.algHom (s.restrictScalars K).toAlgHom x.2).sub x.2).inv)⟩, Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ ⟨w, al⟩ (fun q => w
    (top_unique fun x _ => mem_valuationSubring_of_isIntegral_base (K := L) V (fun y => (hc (V.comap (algebraMap L Ω)) (v2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fc.mem_toFinset.2 q))))).ge
      (ValuationSubring.mem_top y)) (Algebra.IsIntegral.isIntegral x))) _ i, rfl⟩
variable [IsAlgClosed Ω]
theorem dn_bij (t : Algebra.trdeg K Ω = 1) (θ : Ω →ₐ[K] Ω) : Function.Bijective θ := by
  have : IsAlgClosed θ.fieldRange := .of_ringEquiv _ _ (AlgEquiv.ofInjectiveField θ).toRingEquiv
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero t θ.fieldRange (((AlgEquiv.ofInjectiveField θ).trdeg_eq.symm.trans t).trans_ne one_ne_zero)
  exact ⟨θ.injective, fun y => let ⟨z, o⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := θ.fieldRange) (K := Ω)).2 y; o ▸ z.2⟩
variable [CharZero K] [Algebra.IsAlgebraic L Ω]
theorem exists_fixedField_model (f : L.FG) (Γ : Subgroup (Ω ≃ₐ[K] Ω)) (a : ∀ s : Ω ≃ₐ[L] Ω, s.restrictScalars K ∈ Γ) (H : Subgroup Γ) [H.FiniteIndex] (b : ∀ g ∈ H, ∀ z ∈ L, g.1 z = z) :
    ∃ M ≤ L, Algebra.IsAlgebraic M Ω ∧ (∀ g ∈ Γ, ∀ z ∈ M, g z = z) ∧ ∀ s : Ω ≃ₐ[M] Ω, s.restrictScalars K ∈ Γ := by
  classical
  have := hs_gal L
  obtain ⟨M, m⟩ : ∃ M : IntermediateField K Ω, ∀ z, z ∈ M ↔ ∀ g ∈ Γ, g z = z := ⟨_, mem_fixedField_iff Γ⟩
  have le : L ≤ (algebraicClosure M Ω).restrictScalars K := fun x o => mem_algebraicClosure_iff.2 (by
    have := Subgroup.finiteIndex_of_le (show H ≤ MulAction.stabilizer Γ x from fun g u => b g u x o)
    have : Finite (MulAction.orbit Γ x) := .of_equiv _ (MulAction.orbitEquivQuotientStabilizer Γ x).symm
    have := Fintype.ofFinite (MulAction.orbit Γ x)
    obtain ⟨q, q1, -, q2⟩ := lifts_and_degree_eq_and_monic (f := algebraMap M Ω) ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, (m _).2 fun g u => by
      refine (coeff_map (g : Ω →+* Ω) n).symm.trans (congrArg (coeff · n) ?_)
      rw [Polynomial.map_prod]
      exact Fintype.prod_equiv (MulAction.toPerm (⟨g, u⟩ : Γ)) _ _ fun y => by simp⟩, rfl⟩) (monic_prod_X_sub_C (fun y : MulAction.orbit Γ x => y.1) Finset.univ)
    exact ⟨q, q2.ne_zero, by rw [← eval_map_algebraMap, q1, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨x, MulAction.mem_orbit_self x⟩) (by simp)⟩)
  have : Algebra.IsAlgebraic (algebraicClosure M Ω) Ω := (hs_alg le :)
  have := Algebra.IsAlgebraic.trans M (algebraicClosure M Ω) Ω
  have := hs_gal M
  obtain ⟨U, o, u⟩ := klO (L := M) f
  let G : Subgroup (Ω ≃ₐ[M] Ω) := Γ.comap (.mk' (·.restrictScalars K) fun _ _ => rfl)
  refine ⟨M, fun z w => let ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) z).2 fun s => (m z).1 w _ (a s); e ▸ y.2, ‹_›, fun g v z w => (m z).1 w g v, fun s =>
    rep_fix G (G.isClosed_of_isOpen (Subgroup.isOpen_mono (fun t v => a (hsU t (u t v))) o)) s fun x w => s.commutes ⟨x, (m x).2 fun g v =>
      w (.ofRingEquiv (f := g.toRingEquiv) fun z => (m _).1 z.2 g v) v⟩⟩
theorem eq_one_of_central_geometric {p : ℕ} [Fact p.Prime] {P C A} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : (Ω ≃ₐ[L] Ω) →* E} (H : hsD p P C A .refl j j) {u} (m : u ∈ Ge L)
    (c : ∀ s, j u * j s = j s * j u) : j u = 1 := by
  classical
  have := hs_gal L
  refine rep_fix j.ker (isClosed_singleton.preimage H.jc) u fun x o => ?_
  have le : L ≤ adjoin K ((insert x A : Finset Ω) : Set Ω) := H.hA.le.trans (adjoin.mono _ _ _ (Finset.subset_insert x A))
  have w : ∀ s : Ω ≃ₐ[L] Ω, s x = x → ∀ z ∈ adjoin K ((insert x A : Finset Ω) : Set Ω), s z = z := fun s e => hs_fix s fun z v => (Finset.mem_insert.1 v).elim (· ▸ e) fun v =>
    s.commutes ⟨z, H.hA.ge (subset_adjoin _ _ v)⟩
  have k := fun {t} => hs_ker kl_main H le ⟨_, rfl⟩ (fun s v => w s (o s v)) (u := t)
  obtain ⟨B, b, -, h⟩ := hs_lev (homConjectureSinglePrime_of_hypothesis hv_holds) kl_main H le ⟨_, rfl⟩ (fun s v => w s (o s v)) {x, u x}
  refine h (u.restrictScalars K) (.id K Ω) ⟨fun y => (hs_mem u).1 m y (mem_algebraicClosure_iff.1 y.2), fun s v => ⟨fun z q => u.symm_apply_eq.1 (w (u⁻¹ * s * u)
    (u.symm_apply_eq.2 (v _ (b (by simp)))) z q), fun t r e g => k ?_⟩⟩ ⟨fun _ => rfl, fun s v => ⟨w s (v _ (b (by simp))), fun t r e g => k ?_⟩⟩ x (subset_adjoin _ _ (Finset.mem_insert_self x A))
  · rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, ← e, ← mul_right_inj (j u), c s, ← map_mul, ← map_mul]
    exact congrArg j (AlgEquiv.ext g)
  · rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, ← e]
    exact congrArg j (AlgEquiv.ext g)
end ProPGrothendieck.ModelsAndCentres
