import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.InertiaAtPlace

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField Polynomial ProPGrothendieck.FinitelyGeneratedFields
section
variable {K0 K Ω : Type} [Field K0] [Field K] [Field Ω] [Algebra K0 Ω] [Algebra K Ω] {t : Ω}
theorem mem_subfield_of_mem_adjoin_simple (M : Subfield Ω) (a : ∀ c, algebraMap K0 Ω c ∈ M) (b : t ∈ M) : ∀ y ∈ K0⟮t⟯, y ∈ M := adjoin_simple_le_iff.2 (show t ∈ M.toIntermediateField a from b)
theorem exists_algEquiv_adjoin_of_fixes (A : Set Ω) (g : Ω ≃+* Ω) (a : ∀ c, g (algebraMap K Ω c) = algebraMap K Ω c) (b : ∀ x ∈ A, g x = x) : ∃ s : Ω ≃ₐ[adjoin K A] Ω, ∀ x, g x = s x :=
  ⟨.ofRingEquiv (f := g) fun x => (adjoin_le_iff.2 b : _ ≤ (RingHom.eqLocusField (g : Ω →+* Ω) (.id Ω)).toIntermediateField a) x.2, fun _ => rfl⟩
theorem exists_character_conj_invariant {B : Type} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [Algebra.IsAlgebraic K0 Ω] (ψ : (Ω ≃ₐ[K] Ω) →ₜ* B) (n : ℕ) (h : ∀ a, ∃ b, algebraMap K0 Ω b = algebraMap K Ω a) :
    ∃ ρ : (Ω ≃ₐ[K0] Ω) →ₜ* B, (∀ x : Ω ≃ₐ[K0] Ω, ∃ y : Ω ≃ₐ[K] Ω, ⇑y = x) ∧ (∀ (x : Ω ≃ₐ[K0] Ω) (y : Ω ≃ₐ[K] Ω), (∀ z, y z = x z) → ρ x = ψ y ^ n) ∧
      ∀ s : Ω ≃+* Ω, (∀ c, s (algebraMap K Ω c) = algebraMap K Ω c) → ∀ a b : Ω ≃ₐ[K0] Ω, (∀ z, b (s z) = s (a z)) → ρ b * 1 = 1 * ρ a := by
  refine ⟨⟨(ψ.toMonoidHom.comp (galoisHomOfBaseChange h)) ^ n, (ψ.continuous.comp (continuous_monoidHom_galois_of_eventually_fixes _ fun x => eventually_nhds_one_algEquiv_apply_eq x)).pow _⟩, fun x => ⟨galoisHomOfBaseChange h x, rfl⟩, fun x y e => by rw [show y = galoisHomOfBaseChange h x from AlgEquiv.ext e]; rfl, fun s o a b e => ?_⟩
  have := congrArg ψ (show galoisHomOfBaseChange h b * .ofRingEquiv o = .ofRingEquiv o * galoisHomOfBaseChange h a from AlgEquiv.ext e)
  rw [map_mul, map_mul, mul_comm, mul_right_inj] at this
  rw [mul_one, one_mul]
  exact congrArg (· ^ n) this
theorem inertia_character_pow_sub_one_eq_one {p : ℕ} [Fact p.Prime] [CharZero K] [CharZero Ω] [IsAlgClosure K Ω] (ψ : (Ω ≃ₐ[K] Ω) →ₜ* ℤ_[p]ˣ) (h2 : p ≠ 2) (n : Transcendental (algebraicClosure K0 Ω) t) [Algebra.IsAlgebraic K0⟮t⟯ Ω]
    (d : Algebra.trdeg (algebraicClosure K0 Ω) Ω = 1) (A : Finset Ω) (γ : Ω ≃ₐ[K0⟮t⟯] Ω) (w2 : ∀ m z, z ^ p ^ m = 1 → γ z = z ^ (1 + p))
    (g2 : ∀ s : Ω ≃+* Ω, (∀ c, s (algebraMap K0 Ω c) = algebraMap K0 Ω c) → (∀ x ∈ A, s x = x) → ∀ y, s (algebraMap K Ω y) = algebraMap K Ω y) (V : ValuationSubring Ω) (a : algebraicClosure K0 Ω)
    (v1 : ∀ c, algebraMap (algebraicClosure K0 Ω) Ω c ∈ V) (v2 : V.valuation (t - algebraMap _ Ω a) < 1) (s : Ω ≃ₐ[K] Ω) (v3 : In V s) : ψ s ^ (p - 1) = 1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let k := algebraicClosure K0 Ω
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K0
  obtain ⟨i, N, a1, a2, a3⟩ := exists_pow_fixing_finset_pow_rootsOfUnity γ {a.1} (by simpa using (Fact.out : p.Prime).pos) w2
  obtain ⟨δ, a4⟩ := FreeGroupTowers.exists_algEquiv_preserving_place V v1 d.le (fun e => n (by rw [sub_eq_zero.1 (e : t - algebraMap k Ω a = 0)]; exact isAlgebraic_algebraMap a)) v2 (γ ^ i).toRingEquiv.toRingHom
    (fun c => ⟨⟨(γ ^ i) c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom ((γ ^ i).restrictScalars K0).toAlgHom)⟩, rfl⟩)
    (congrArg _ ((map_sub _ _ _).trans (congrArg₂ _ ((γ ^ i).commutes (AdjoinSimple.gen _ _)) (a2 _ (Finset.mem_singleton_self _)))))
  let δ' : Ω ≃ₐ[K0⟮t⟯] Ω := galoisHomOfBaseChange (fun y => ⟨⟨y.1, mem_subfield_of_mem_adjoin_simple k⟮t - algebraMap k Ω a⟯.toSubfield (fun c => IntermediateField.algebraMap_mem _ (algebraMap K0 k c))
    (show t ∈ k⟮t - algebraMap k Ω a⟯ by simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k Ω a)) (IntermediateField.algebraMap_mem _ a)) y y.2⟩, rfl⟩) δ
  obtain ⟨j, M, b1, b2, b3⟩ := exists_pow_fixing_finset_pow_rootsOfUnity (p := p) (γ ^ i * δ') A a1 fun m z o =>
    (congrArg (γ ^ i) (δ.commutes (algebraMap k _ ⟨z, mem_algebraicClosure_iff.2 (isAlgebraic_of_pow_eq_one₃ (NeZero.ne _) o)⟩))).trans (a3 m z o)
  refine character_pow_sub_one_eq_one_on_tame_inertia ψ.toMonoidHom h2 ψ.continuous V (by simpa using FreeGroupTowers.valuation_algebraMap_const_eq_one V v1 (NeZero.ne (p : k))) s
    (.ofRingEquiv (f := ((γ ^ i * δ') ^ j).toRingEquiv) (g2 _ (fun x => ((γ ^ i * δ') ^ j).commutes (algebraMap K0 _ x)) b2)) v3 ?_ b1 b3
  show ∀ x, ((γ ^ i * δ') ^ j) x ∈ V ↔ x ∈ V
  clear b2 b3
  induction j with
  | zero => simp
  | succ j e => exact fun x => by rw [pow_succ, AlgEquiv.mul_apply, e]; exact a4 x
end
set_option maxHeartbeats 400000 in
theorem oneVariableCharacterStatement_of (rc : WeightedBaseCurveCase) : OneVariableCharacterStatement := by
  intro p _ K Ω _ _ _ _ _ _ ψ h2 hK T t ht hi hf g hg
  classical
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let ι := algebraMap K Ω
  let K0 := adjoin ℚ (algebraMap K Ω '' (T \ {t}))
  let k := algebraicClosure K0 Ω
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K0
  have hi' : AlgebraicIndependent ℚ (ι.toRatAlgHom ∘ ((↑) : T → K)) := hi.map' ι.injective
  have n0 : Transcendental K0 (ι t) := by
    have := transcendental_adjoin_iff.2 (hi'.transcendental_adjoin (s := {i | i.1 ≠ t}) (i := ⟨t, ht⟩) (by simp))
    rwa [show (ι.toRatAlgHom ∘ ((↑) : T → K)) '' {i : T | i.1 ≠ t} = algebraMap K Ω '' (T \ {t}) from Set.ext fun x => ⟨fun ⟨y, a, b⟩ => ⟨y, ⟨y.2, a⟩, b⟩, fun ⟨y, a, b⟩ => ⟨⟨y, a.1⟩, a.2, b⟩⟩] at this
  have n : Transcendental k (ι t) := n0.algebraicClosure
  obtain ⟨B, hB⟩ : (⊤ : IntermediateField (adjoin ℚ T) K).FG := fg_top_iff.2 inferInstance
  have g0 : ∀ M : Subfield Ω, (∀ x ∈ T \ {t}, ι x ∈ M) → ι t ∈ M → ∀ y ∈ adjoin ℚ T, ι y ∈ M := fun M a b =>
    adjoin_le_iff.2 (fun x o => if e : x = t then e ▸ b else a x ⟨o, e⟩ : T ⊆ (M.comap ι).toIntermediateField fun c => SubfieldClass.ratCast_mem _ c)
  let A := insert (ι t) (B.image ι)
  have tA : ι t ∈ A := Finset.mem_insert_self _ _
  have g1 : ∀ M : Subfield Ω, (∀ x ∈ T \ {t}, ι x ∈ M) → (∀ x ∈ A, x ∈ M) → ∀ y, ι y ∈ M := fun M a b y =>
    (adjoin_le_iff (T := (M.comap ι).toIntermediateField fun c : adjoin ℚ T => g0 M a (b _ tA) c c.2)).2 (fun x o => b _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ι o))) (hB.ge trivial)
  have g2 : ∀ s : Ω ≃+* Ω, (∀ x ∈ T \ {t}, s (ι x) = ι x) → (∀ x ∈ A, s x = x) → ∀ y, s (ι y) = ι y := fun s => g1 (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω))
  have m0 : ∀ x ∈ T \ {t}, ι x ∈ K0 := fun x o => subset_adjoin _ _ ⟨x, o, rfl⟩
  have mk : ∀ x ∈ T \ {t}, ι x ∈ k := fun x o => k.algebraMap_mem ⟨_, m0 x o⟩
  have : Algebra.IsAlgebraic (adjoin ℚ T) Ω := .trans _ K _
  have : Algebra.IsAlgebraic K0⟮ι t⟯ Ω := isAlgebraic_of_algebraMap_comp_eq (E := adjoin ℚ T) _ ((algebraMap _ Ω).codRestrict _ fun y =>
    g0 K0⟮ι t⟯.toSubfield (fun x o => K0⟮ι t⟯.algebraMap_mem ⟨_, m0 x o⟩) (mem_adjoin_simple_self _ _) y y.2) fun _ => rfl
  have : Algebra.IsAlgebraic k⟮ι t⟯ Ω := isAlgebraic_of_algebraMap_comp_eq (E := K0⟮ι t⟯) _ ((algebraMap _ Ω).codRestrict _ fun y =>
    mem_subfield_of_mem_adjoin_simple k⟮ι t⟯.toSubfield (fun c => k⟮ι t⟯.algebraMap_mem (algebraMap K0 k c)) (mem_adjoin_simple_self _ _) y y.2) fun _ => rfl
  have d : Algebra.trdeg k Ω = 1 := (hs_tr _).symm.trans (Cv_adjoin_of_transcendental _ n).2.1
  let F := adjoin k (A : Set Ω)
  have : Algebra.IsAlgebraic F Ω := hs_alg (adjoin_simple_le_iff.2 (subset_adjoin k _ tA))
  obtain ⟨ρ, r1, r2, r3⟩ := exists_character_conj_invariant (K0 := F) ψ (p - 1) fun y => ⟨⟨ι y, g1 F.toSubfield (fun x o => F.algebraMap_mem ⟨_, mk x o⟩) (fun x o => subset_adjoin k _ o) y⟩, rfl⟩
  have := padicInt_units_profinite (p := p)
  have := hs_gal F
  obtain ⟨U, u1, u2⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun x : ↥(T \ {t}) => (⟨ι x, mk x x.2⟩ : k))
    (AlgebraicIndependent.to_subtype_range (.of_comp (algebraMap k Ω).toRatAlgHom (hi'.comp (Set.inclusion Set.sdiff_subset) (Set.inclusion_injective _))))
  obtain ⟨w, w1, w2⟩ := exists_ringEquiv_fixing_pow_rootsOfUnity_one_add (p := p) (fun m => cyclotomic.irreducible_rat (pow_pos (Fact.out : p.Prime).pos _)) hi'.to_subtype_range
  have w3 : ∀ c : K0, w c = c := fun c => adjoin_le_iff.2 (by rintro _ ⟨x, o, rfl⟩; exact w1 _ ⟨⟨x, o.1⟩, rfl⟩ :
    _ ⊆ ((RingHom.eqLocusField (w : Ω →+* Ω) (.id Ω)).toIntermediateField (fun c : ℚ => SubfieldClass.ratCast_mem _ c) : Set Ω)) c.2
  let γ : Ω ≃ₐ[K0⟮ι t⟯] Ω := .ofRingEquiv (f := w) fun y => mem_subfield_of_mem_adjoin_simple (RingHom.eqLocusField (w : Ω →+* Ω) (.id Ω)) w3 (w1 _ ⟨⟨t, ht⟩, rfl⟩) y y.2
  obtain ⟨s, s1, s2, s3⟩ := rc k Ω _ F A ρ ((Cardinal.mk_set_le _).trans ((Algebra.IsAlgebraic.cardinalMk_le_max K Ω).trans (max_le hK Cardinal.aleph0_le_continuum))) rfl (fun m hm s h => by
    obtain ⟨V, a, v1, v2, v3⟩ := exists_place_inertia_of_point_inertia A tA n m hm s h
    obtain ⟨y, e⟩ := r1 s
    rw [r2 s y (congrFun e)]
    exact inertia_character_pow_sub_one_eq_one ψ h2 n d A γ w2 (fun s o => g2 s fun x b => o ⟨_, m0 x b⟩) V a v1 v2 y (e ▸ v3))
    p U A ((hs_tr F).trans d) u2 (Pp_of_compact_pow_sub_one _ (isCompact_range ρ.continuous) (by rintro _ ⟨x, rfl⟩; obtain ⟨y, e⟩ := r1 x; exact ⟨_, r2 x y (congrFun e)⟩))
  have e2 := isOfFinOrder_of_Bw_rank_one (s3 1 (r3 s (g2 s (fun x o => s2 _ (u1 ⟨⟨x, o⟩, rfl⟩)) s1)))
  have e3 : ∀ y ∈ A, g y = y := fun y o => by
    rcases Finset.mem_insert.1 o with o | o
    · rw [o]; exact g.commutes t
    obtain ⟨b, -, o⟩ := Finset.mem_image.1 o
    rw [← o]; exact g.commutes b
  obtain ⟨g', e5⟩ := exists_algEquiv_adjoin_of_fixes (K := k) A g.toRingEquiv (fun c => hg _ (mem_algebraicClosure_iff.1 c.2)) e3
  have := e2 (ρ g') ⟨g', rfl⟩
  rw [r2 g' g e5] at this
  exact this.of_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)
end ProPGrothendieck.IR.SingleIrreducibleLayer
