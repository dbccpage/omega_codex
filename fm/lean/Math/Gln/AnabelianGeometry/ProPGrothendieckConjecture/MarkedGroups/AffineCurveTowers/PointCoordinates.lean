import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.CountableFieldOfDefinition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.Involution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.InertiaAtGoodPlace

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A Polynomial ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts
open scoped Classical
section
variable {Ω R : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] (T : BranchedGaloisCover Ω R)
theorem dp_as {x y : fx Ω T.af ⊤} (tr : Transcendental Ω x) (tp : Ω⟮x, y⟯ = ⊤) (rk : Module.finrank Ω⟮x⟯ (fx Ω T.af ⊤) = 2) (sq : y ^ 2 ∈ Ω⟮x⟯) (P : Place Ω T.KK) {α β : Ω} (b0 : β ≠ 0)
    (a : P.1.valuation (x.1 - algebraMap Ω _ α) < 1) (b : P.1.valuation (y.1 - algebraMap Ω _ β) < 1) (σ : Ω ≃+* Ω) (θ : RingAut T.KK) (h : ∀ c, θ (algebraMap Ω _ c) = algebraMap Ω _ (σ c))
    (h1 : θ x = x) (h2 : σ α = α) (h3 : θ y = y ∧ σ β = β ∨ θ y = -y ∧ σ β = -β) :
    ∃ w, MovesPlaceAs T θ w P ∧ ∀ f r, P.1.valuation (f - algebraMap Ω _ r) < 1 → P.1.valuation (T.af w⁻¹ (θ f) - algebraMap Ω _ (σ r)) < 1 := by
  obtain ⟨-, o2, o3⟩ := ProfiniteSurfaceGroupLocal.place_orbits_holds Ω _ R T.KK T.af (fx Ω T.af ⊤).val T.lin (by
    intro z; simpa using (tower_mem_fixedField_top_iff T z).symm)
  let O := placeImage₃ σ.symm θ.symm (fun c => θ.symm_apply_eq.2 (by rw [h, σ.apply_symm_apply])) P
  have m : ∀ z, z ∈ P.1 ↔ θ z ∈ O.1 := fun z => by show _ ↔ θ.symm (θ z) ∈ P.1; rw [θ.symm_apply_apply]
  have a' := (CuspidalExtension.valuation_map_lt_one_iff₆ (θ : T.KK →+* T.KK) m _).2 a
  have b' := (CuspidalExtension.valuation_map_lt_one_iff₆ (θ : T.KK →+* T.KK) m _).2 b
  rw [map_sub, RingHom.coe_coe, h] at a' b'
  rw [h1, h2] at a'
  replace b' : O.1.valuation (y.1 - algebraMap Ω _ β) < 1 := by
    rcases h3 with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v] at b'
    · exact b'
    · rwa [map_neg, ← neg_sub', Valuation.map_neg] at b'
  have pl : ∀ O : Place Ω T.KK, IsPlaceTrivialOnConstants Ω (O.1.comap (algebraMap (fx Ω T.af ⊤) T.KK)) := fun O => place_of_ne_top_of_isAlgClosed (let ⟨V, e⟩ := o2 O; fun n => V.2.2 (e.symm.trans n)) O.2.1
  have lt : ∀ (O : Place Ω T.KK) (z : fx Ω T.af ⊤) c, O.1.valuation (z.1 - algebraMap Ω _ c) < 1 → (O.1.comap (algebraMap (fx Ω T.af ⊤) T.KK)).valuation (z - algebraMap Ω _ c) < 1 :=
    fun O z c => (CuspidalExtension.valuation_map_lt_one_iff₆ (algebraMap (fx Ω T.af ⊤) T.KK) (W := O.1) (fun _ => .rfl) (z - algebraMap Ω _ c)).1
  obtain ⟨f, hf⟩ := (o3 O P).1 (dp_pt tr tp rk sq (pl O) (pl P) b0 (lt O x α a') (lt P x α a) (lt O y β b') (lt P y β b))
  have s : MovesPlaceAs T θ f⁻¹ P := fun z => by rw [inv_inv, ← hf, m]
  refine ⟨f⁻¹, s, fun z r e => ?_⟩
  have := (CuspidalExtension.valuation_map_lt_one_iff₆ ((T.af f⁻¹⁻¹ * θ : RingAut T.KK) : T.KK →+* T.KK) (fun z => (s z).symm) _).2 e
  rwa [map_sub, RingHom.coe_coe, RingAut.mul_apply, RingAut.mul_apply, h, T.lin.1] at this
theorem dp_core {k : Type} [Field k] [IsAlgClosed k] [Algebra k Ω] [Algebra k T.KK] [IsScalarTower k Ω T.KK] {x y : fx Ω T.af ⊤} [Algebra.IsAlgebraic Ω⟮x.1⟯ T.KK]
    (tr : Transcendental Ω x) (tp : Ω⟮x, y⟯ = ⊤) (rk : Module.finrank Ω⟮x⟯ (fx Ω T.af ⊤) = 2) (sq : y ^ 2 ∈ Ω⟮x⟯) (y0 : y ≠ 0) {q : k[X]} (hq : y.1 ^ 2 = aeval x.1 q)
    {A : IntermediateField k T.KK} (hA : ∀ z, z ∈ A ↔ IsAlgebraic k⟮x.1⟯ z) (gen : adjoin Ω (A : Set T.KK) = ⊤) {V0 : ValuationSubring T.KK} (h0 : valuesOnSubfieldAreConstants k Ω A V0)
    {ι κ} (o : T.LiesOverWithActionFixing id ι κ ∅) (i1 : ι x = x) (i2 : ι y = -y) (u : R) (P : Place Ω T.KK) {α : Ω} (ta : Transcendental k α) (a : P.1.valuation (x.1 - algebraMap Ω _ α) < 1)
    (γ : RingAut Ω) (g1 : ∀ c, γ (algebraMap k Ω c) = algebraMap k Ω c) (g2 : γ α = α) (g3 : ∀ β, β ^ 2 = aeval α q → γ β = -β) {Q : RingAut Ω → Prop}
    (hs : ∀ φ : Ω ≃ₐ[k⟮α⟯] Ω, ∃ s : Ω ≃ₐ[k⟮α⟯] Ω, Q s.toRingEquiv ∧ ∀ z, IsAlgebraic k⟮α⟯ z → s z = φ z) :
    ∃ (s σ : RingAut Ω) (τ : _) (w v : R), Q s ∧ σ * s * γ = γ * s ∧ (∀ c, σ (algebraMap k Ω c) = algebraMap k Ω c) ∧ T.LiesOverWithActionFixing σ τ 1 {x.1, y.1} ∧ MovesPlaceAs T τ w P ∧ w⁻¹ * u * v = v * κ u ∧ ∀ V : ValuationSubring T.KK, valuesOnSubfieldAreConstants k Ω A V → ∀ z, τ z ∈ V ↔ z ∈ V := by
  have v := place_of_ne_top_of_isAlgClosed P.2.2 P.2.1
  obtain ⟨e, he⟩ := dp_ev hA v ta a
  have xA := dp_x hA
  have yA : y.1 ∈ A := (hA _).2 (.of_pow two_pos (hq ▸ isAlgebraic_algebraMap (⟨_, algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k x.1)⟩ : k⟮x.1⟯)))
  have ex : e ⟨x, xA⟩ = α := place_residue_unique v (he _) a
  have ey : γ (e ⟨y, yA⟩) = -e ⟨y, yA⟩ := g3 _ (by
    rw [← ex, aeval_algHom_apply, ← map_pow]
    exact congrArg e (Subtype.ext (hq.trans (aeval_algHom_apply A.val (⟨x, xA⟩ : A) q :))))
  have lf := dp_lift (k := k) (A := A) (Subtype.range_coe (s := (A : Set T.KK)) ▸ gen) h0
  have W := dp_as T tr tp rk sq P ((map_ne_zero e).2 fun n => y0 (Subtype.ext (congrArg Subtype.val n :))) a (he ⟨y, yA⟩)
  have fx' : ∀ d (z : fx Ω T.af ⊤), T.af d z = z := fun d z => (tower_mem_fixedField_top_iff T _).1 z.2 d
  have st := fun d => dp_st hA (T.af d) (T.lin.1 d) (fx' d x)
  obtain ⟨τ1, t1, t2, -⟩ := lf γ g1
  obtain ⟨v1, -, r1⟩ := W γ (ι * τ1) (fun c => (congrArg ι (t1 c)).trans (o.1 _)) ((congrArg ι (t2 ⟨_, xA⟩)).trans i1) g2 (.inr ⟨(congrArg ι (t2 ⟨_, yA⟩)).trans i2, ey⟩)
  replace r1 : ∀ f f' : A, T.af v1⁻¹ (ι f) = f' → e f' = γ (e f) := fun f f' h => place_residue_unique v (he f') (by
    have := r1 _ _ (he f)
    rwa [RingAut.mul_apply, show τ1 f = f from t2 f, h] at this)
  let ρ : A →+* A := ((T.af u : T.KK →+* T.KK).comp (algebraMap A T.KK)).codRestrict A fun z => (st u _).2 z.2
  obtain ⟨φ, hφ⟩ := dp_ext e.toRingHom (.ofBijective ρ ⟨ρ.injective, fun z => ⟨⟨(T.af u).symm z, (st u _).1 (by simp)⟩, Subtype.ext ((T.af u).apply_symm_apply _)⟩⟩)
  replace hφ : ∀ f f' : A, T.af u f = f' → e f' = φ (e f) := fun f f' h => (congrArg e (Subtype.ext h.symm)).trans (hφ f).symm
  obtain ⟨s, s1, s2⟩ := hs (.ofRingEquiv (f := φ) fun z => (adjoin_simple_le_iff (K := ((φ : Ω →+* Ω).eqLocusField (.id Ω)).toIntermediateField fun c => by
    simpa using (hφ (algebraMap k A c) (algebraMap k A c) (IsScalarTower.algebraMap_apply k Ω T.KK c ▸ T.lin.1 u _ : T.af u (algebraMap k T.KK c) = algebraMap k T.KK c)).symm)).2
      (ex ▸ (hφ _ _ (fx' u x)).symm) z.2)
  have r2 : ∀ f f' : A, T.af u f = f' → e f' = s (e f) := fun f f' h => (hφ f f' h).trans (s2 _ (ex ▸ (dp_tr e _ f).2 ((dp_tr A.val _ f).1 ((hA f).1 f.2)))).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : RingAut Ω, σ * s.toRingEquiv * γ = γ * s.toRingEquiv := ⟨γ * s.toRingEquiv * γ⁻¹ * s.toRingEquiv⁻¹, by group⟩
  have σ0 : ∀ z, σ (s (γ z)) = γ (s z) := RingEquiv.congr_fun hσ
  have σ1 : ∀ z ∈ k⟮α⟯, γ z = z → σ z = z := fun z m h => by simpa only [h, algEquiv_apply_eq_of_mem_adjoin s m] using σ0 z
  have σ2 := fun c => σ1 _ (IntermediateField.algebraMap_mem _ c) (g1 c)
  obtain ⟨τ, t1, t2, t3⟩ := lf σ σ2
  obtain ⟨w, w1, r3⟩ := W σ τ t1 (t2 ⟨_, xA⟩) (σ1 _ (mem_adjoin_simple_self k α) g2) (.inl ⟨t2 ⟨_, yA⟩, by
    simpa only [ey, map_neg, ← r2 ⟨y, yA⟩ ⟨y, yA⟩ (fx' u y), neg_inj] using σ0 (e ⟨y, yA⟩)⟩)
  replace r3 : ∀ f f' : A, T.af w⁻¹ f = f' → e f' = σ (e f) := fun f f' h => place_residue_unique v (he f') (by
    have := r3 _ _ (he f)
    rwa [show τ f = f from t2 f, h] at this)
  refine ⟨_, σ, τ, w, v1⁻¹, s1, hσ, σ2, ⟨t1, fun d => RingEquiv.congr_fun (dp_eq (f := τ * T.af d) (g := T.af d * τ) gen (fun c => ?_) fun z m => ?_), ?_⟩, w1, T.inj (mul_right_cancel (b := ι) (dp_eq gen (fun c => ?_) fun z m => ?_)), t3⟩
  · simp only [RingAut.mul_apply, T.lin.1, t1]
  · exact (t2 ⟨_, (st d z).2 m⟩).trans (congrArg (T.af d) (t2 ⟨z, m⟩).symm)
  · simpa using And.intro (t2 ⟨_, xA⟩) (t2 ⟨_, yA⟩)
  · simp only [RingAut.mul_apply, T.lin.1, o.1]
  · have si := dp_st hA ι o.1 i1
    have m1 := (st v1⁻¹ _).2 ((si z).2 m)
    have m2 := (st u _).2 m1
    have m3 := (st u _).2 m
    simp only [map_mul, RingAut.mul_apply, ← o.2.1]
    refine congrArg Subtype.val (e.toRingHom.injective (a₁ := ⟨_, (st w⁻¹ _).2 m2⟩) (a₂ := ⟨_, (st v1⁻¹ _).2 ((si _).2 m3)⟩) ?_)
    show e _ = e _
    rw [r3 ⟨_, m2⟩ ⟨_, (st w⁻¹ _).2 m2⟩ rfl, r2 ⟨_, m1⟩ ⟨_, m2⟩ rfl, r1 ⟨z, m⟩ ⟨_, m1⟩ rfl, r1 ⟨_, m3⟩ ⟨_, (st v1⁻¹ _).2 ((si _).2 m3)⟩ rfl, r2 ⟨z, m⟩ ⟨_, m3⟩ rfl, σ0]
end
end ProPGrothendieck.MarkedSurfaceGroups
