import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Submodule
theorem tt_span {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (T : V →+ V) (σ : K → K) (hT : ∀ k v, T (k • v) = σ k • T v)
    {S S' : Set V} (h : ∀ v ∈ S, T v ∈ S') {v : V} (hv : v ∈ span K S) : T v ∈ span K S' := by
  induction hv using span_induction with
  | mem x m => exact subset_span (h x m)
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => rw [hT]; exact smul_mem _ _ a
section
variable {O R K M : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [CommRing K]
def TTw (θ : O →* R) (a : R →+* K) (χ : O →* R) (m : O → R) (κ : M → O → O) (s : Module.End K (O → K)) : Prop :=
  (∀ b ∈ CocycleSpan θ a, (s b, b) ∈ ExtensionCocycleSpan θ a χ m ∧ ∀ u, s (b ∘ κ u) - s b ∘ κ u ∈ CoboundarySpan (χ * θ) a) ∧
  s (fun x => a (θ x) - 1) - (fun x => a (m x * θ x)) ∈ CoboundarySpan (χ * θ) a
def TTy (θ χ : O →* R) (m c b : O → R) : Prop := IsContinuousCocycle₃ θ b ∧ Continuous c ∧ ∀ x y, c (x * y) = c x + χ x * θ x * c y + m x * θ x * b y
def ttT (σ : K ≃+* K) (α : O ≃* O) : (O → K) ≃+ (O → K) where
  toFun z := σ ∘ z ∘ α
  invFun z := σ.symm ∘ z ∘ α.symm
  left_inv z := by funext x; simp
  right_inv z := by funext x; simp
  map_add' z w := by funext x; simp
omit [TopologicalSpace O] in
theorem equivTransport_smul (σ : K ≃+* K) (α : O ≃* O) (k : K) (z : O → K) : ttT σ α (k • z) = σ k • ttT σ α z := by
  funext x; simp [ttT]
theorem isContinuousCocycle_comp_comp {θ θ₂ : O →* R} {τ : R →+* R} {α : O →* O} (c1 : Continuous τ) (c2 : Continuous α) (e : ∀ x, θ₂ x = τ (θ (α x))) {z : O → R} (h : IsContinuousCocycle₃ θ z) :
    IsContinuousCocycle₃ θ₂ (τ ∘ z ∘ α) := ⟨c1.comp (h.1.comp c2), fun x y => by simp [h.2, e]⟩
variable {a : R →+* K} {τ : R ≃+* R} {σ : K ≃+* K} {α : O ≃* O} {θ θ₂ χ χ₂ : O →* R} {m m₂ : O → R}
theorem equivTransport_mem_cocycleSpan (c1 : Continuous τ) (c2 : Continuous α) (f : ∀ r, σ (a r) = a (τ r)) (e : ∀ x, θ₂ x = τ (θ (α x))) {z : O → K} (h : z ∈ CocycleSpan θ a) :
    ttT σ α z ∈ CocycleSpan θ₂ a := by
  refine tt_span (ttT σ α).toAddMonoidHom σ (equivTransport_smul σ α) ?_ h
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, isContinuousCocycle_comp_comp (τ := τ.toRingHom) (α := α.toMonoidHom) c1 c2 e hw, by funext x; simp [ttT, f]⟩
omit [TopologicalSpace O] [TopologicalSpace R] in
theorem equivTransport_mem_coboundarySpan (f : ∀ r, σ (a r) = a (τ r)) (e : ∀ x, θ₂ x = τ (θ (α x))) {z : O → K} (h : z ∈ CoboundarySpan θ a) : ttT σ α z ∈ CoboundarySpan θ₂ a := by
  refine tt_span (ttT σ α).toAddMonoidHom σ (equivTransport_smul σ α) ?_ h
  rintro _ rfl
  funext x; simp [ttT, f, e]
theorem equivTransport_mem_extensionCocycleSpan (c1 : Continuous τ) (c2 : Continuous α) (f : ∀ r, σ (a r) = a (τ r)) (e : ∀ x, θ₂ x = τ (θ (α x))) (e' : ∀ x, χ₂ x = τ (χ (α x)))
    (e'' : ∀ x, m₂ x = τ (m (α x))) {c b : O → K} (h : (c, b) ∈ ExtensionCocycleSpan θ a χ m) : (ttT σ α c, ttT σ α b) ∈ ExtensionCocycleSpan θ₂ a χ₂ m₂ := by
  refine tt_span ((ttT σ α).toAddMonoidHom.prodMap (ttT σ α).toAddMonoidHom) σ (fun k v => Prod.ext (equivTransport_smul σ α k _) (equivTransport_smul σ α k _)) ?_ h
  rintro _ ⟨c, b, hb, hc, h, rfl⟩
  exact ⟨τ ∘ c ∘ α, _, isContinuousCocycle_comp_comp (τ := τ.toRingHom) (α := α.toMonoidHom) c1 c2 e hb, c1.comp (hc.comp c2), fun x y => by simp [h, e, e', e''],
    Prod.ext (by funext x; simp [ttT, f]) (by funext x; simp [ttT, f])⟩
def transportEnd (σ : K ≃+* K) (α : O ≃* O) (s : Module.End K (O → K)) : Module.End K (O → K) where
  toFun z := ttT σ α (s ((ttT σ α).symm z))
  map_add' z w := by simp
  map_smul' k z := by
    rw [show (ttT σ α).symm (k • z) = σ.symm k • (ttT σ α).symm z from equivTransport_smul σ.symm α.symm k z, map_smul, equivTransport_smul]; simp
theorem tt_w {M' : Type} {κ : M → O → O} {κ' : M' → O → O} (c1 : Continuous τ) (c2 : Continuous α) (c3 : Continuous τ.symm) (c4 : Continuous α.symm)
    (f : ∀ r, σ (a r) = a (τ r)) (e : ∀ x, θ₂ x = τ (θ (α x))) (e' : ∀ x, χ₂ x = τ (χ (α x))) (e'' : ∀ x, m₂ x = τ (m (α x)))
    (k : ∀ u', ∃ u, ∀ x, α (κ' u' x) = κ u (α x)) {s : Module.End K (O → K)} (h : TTw θ a χ m κ s) : TTw θ₂ a χ₂ m₂ κ' (transportEnd σ α s) := by
  have e3 : ∀ x, (χ₂ * θ₂) x = τ ((χ * θ) (α x)) := fun x => by simp [e, e']
  refine ⟨fun b hb => ?_, ?_⟩
  · have hb' : (ttT σ α).symm b ∈ CocycleSpan θ a := equivTransport_mem_cocycleSpan (τ := τ.symm) (σ := σ.symm) (α := α.symm) c3 c4
      (fun r => by rw [σ.symm_apply_eq, f]; simp) (fun x => by simp [e]) hb
    refine ⟨by simpa [transportEnd] using equivTransport_mem_extensionCocycleSpan c1 c2 f e e' e'' (h.1 _ hb').1, fun u' => ?_⟩
    obtain ⟨u, hu⟩ := k u'
    have := equivTransport_mem_coboundarySpan f e3 ((h.1 _ hb').2 u)
    rw [map_sub] at this
    convert this using 2
    · change ttT σ α (s _) = _
      congr 2
      funext x
      have := hu (α.symm x)
      rw [α.apply_symm_apply] at this
      simp [ttT, ← this]
    · funext x; simp [ttT, transportEnd, hu]
  · have := equivTransport_mem_coboundarySpan f e3 h.2
    rw [map_sub] at this
    convert this using 2
    · change ttT σ α (s _) = _
      congr 2
      rw [AddEquiv.symm_apply_eq]
      funext x; simp [ttT, f, e]
    · funext x; simp [ttT, f, e, e'']
end
section
variable {O R K M : Type} [Group O] [TopologicalSpace O] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {θ χ : O →* R} {m m' : O → R} {κ : M → O → O}
omit [IsDomain R] in
theorem TTy_smul_add_smul {c b c' b' : O → R} (r r' : R) (h : TTy θ χ m c b) (h' : TTy θ χ m c' b') : TTy θ χ m (r • c + r' • c') (r • b + r' • b') :=
  ⟨⟨(h.1.1.const_smul r).add (h'.1.1.const_smul r'), fun x y => by simp [h.1.2, h'.1.2]; ring⟩, (h.2.1.const_smul r).add (h'.2.1.const_smul r'),
    fun x y => by simp [h.2.2, h'.2.2]; ring⟩
theorem tt_den {c b : O → K} (h : (c, b) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m) :
    ∃ f ≠ (0 : R), ∃ c' b', TTy θ χ m c' b' ∧ algebraMap R K f • c = algebraMap R K ∘ c' ∧ algebraMap R K f • b = algebraMap R K ∘ b' := by
  suffices ∀ w ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m, ∃ f ≠ (0 : R), ∃ c' b', TTy θ χ m c' b' ∧ algebraMap R K f • w.1 = algebraMap R K ∘ c' ∧
    algebraMap R K f • w.2 = algebraMap R K ∘ b' from this _ h
  intro w h
  induction h using span_induction with
  | mem x m => obtain ⟨c, b, h1, h2, h3, rfl⟩ := m; exact ⟨1, one_ne_zero, c, b, ⟨h1, h2, h3⟩, by simp, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, 0, ⟨⟨continuous_const, by simp⟩, continuous_const, by simp⟩, by funext; simp, by funext; simp⟩
  | add x y _ _ u v =>
    obtain ⟨f, n, c, b, h, e1, e2⟩ := u
    obtain ⟨f', n', c', b', h', e1', e2'⟩ := v
    refine ⟨f * f', mul_ne_zero n n', _, _, TTy_smul_add_smul f' f h h', funext fun z => ?_, funext fun z => ?_⟩
    · have := congrFun e1 z; have := congrFun e1' z; simp at *; grind
    · have := congrFun e2 z; have := congrFun e2' z; simp at *; grind
  | smul k x _ u =>
    obtain ⟨f, n, c, b, h, e1, e2⟩ := u
    obtain ⟨r, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    have t0 : algebraMap R K t ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht
    refine ⟨f * t, mul_ne_zero n (nonZeroDivisors.ne_zero ht), _, _, TTy_smul_add_smul r 0 h h, funext fun z => ?_, funext fun z => ?_⟩
    · have := congrFun e1 z; simp at this ⊢; rw [← this]; field_simp
    · have := congrFun e2 z; simp at this ⊢; rw [← this]; field_simp
omit [IsDomain R] [IsTopologicalRing R] in
theorem mem_Ys_of_TTy_of_smul_eq {c b : O → K} {f : R} (n : f ≠ 0) {c' b' : O → R} (h : TTy θ χ m c' b') (e : algebraMap R K f • c = algebraMap R K ∘ c')
    (e' : algebraMap R K f • b = algebraMap R K ∘ b') : (c, b) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m := by
  have t0 : algebraMap R K f ≠ 0 := by simpa using n
  refine (smul_mem_iff _ t0).1 (subset_span ⟨c', b', h.1, h.2.1, h.2.2, Prod.ext e e'⟩)
theorem tt_lin {c c' b : O → K} (r r' : R) (h : (c, b) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m) (h' : (c', b) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ m') :
    (algebraMap R K r • c + algebraMap R K r' • c', b) ∈ ExtensionCocycleSpan θ (algebraMap R K) χ (r • m + r' • m') := by
  obtain ⟨f, n, c1, b1, h, e1, e2⟩ := tt_den h
  obtain ⟨f', n', c1', b1', h', e1', e2'⟩ := tt_den h'
  have e : ∀ z, f' * b1 z = f * b1' z := fun z => IsFractionRing.injective R K (by
    have := congrFun e2 z; have := congrFun e2' z; simp at *; grind)
  refine mem_Ys_of_TTy_of_smul_eq (mul_ne_zero n n') (c' := (r * f') • c1 + (r' * f) • c1') (b' := f' • b1) ⟨by simpa using (TTy_smul_add_smul f' 0 h h).1,
    (h.2.1.const_smul _).add (h'.2.1.const_smul _), fun x y => ?_⟩ (funext fun z => ?_) (funext fun z => ?_)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.2.2, h'.2.2]
    linear_combination -r' * m' x * θ x * e y
  · have a1 := congrFun e1 z; have a2 := congrFun e1' z; simp [-algebraMap_smul] at a1 a2 ⊢; rw [← a1, ← a2]; ring
  · have := congrFun e2 z; simp at *; grind
theorem TTw_smul_add_smul {s s' : Module.End K (O → K)} (r r' : R) (h : TTw θ (algebraMap R K) χ m κ s) (h' : TTw θ (algebraMap R K) χ m' κ s') :
    TTw θ (algebraMap R K) χ (r • m + r' • m') κ (algebraMap R K r • s + algebraMap R K r' • s') := by
  refine ⟨fun b hb => ⟨tt_lin r r' (h.1 b hb).1 (h'.1 b hb).1, fun u => ?_⟩, ?_⟩
  · convert add_mem (smul_mem _ (algebraMap R K r) ((h.1 b hb).2 u)) (smul_mem _ (algebraMap R K r') ((h'.1 b hb).2 u)) using 1
    funext x; simp [-algebraMap_smul]; ring
  · convert add_mem (smul_mem _ (algebraMap R K r) h.2) (smul_mem _ (algebraMap R K r') h'.2) using 1
    funext x; simp [-algebraMap_smul]; ring
theorem sub_mem_Bs_of_TTw {s s' : Module.End K (O → K)} (n : HasNoEquivariantMap θ (algebraMap R K) (χ * θ) κ) (h : TTw θ (algebraMap R K) χ m κ s) (h' : TTw θ (algebraMap R K) χ m κ s')
    {b : O → K} (hb : b ∈ CocycleSpan θ (algebraMap R K)) : s b - s' b ∈ CoboundarySpan (χ * θ) (algebraMap R K) := by
  refine n (s - s') (fun b hb => ⟨?_, fun u => ?_⟩) (fun b hb => ?_) b hb
  · obtain ⟨f, n, c, b', h, e1, e2⟩ := tt_den (c := (s - s') b) (b := 0) (by simpa using sub_mem (h.1 b hb).1 (h'.1 b hb).1)
    have z : ∀ y, b' y = 0 := fun y => IsFractionRing.injective R K (by simpa using (congrFun e2 y).symm)
    have t0 : algebraMap R K f ≠ 0 := by simpa using n
    exact (smul_mem_iff _ t0).1 (subset_span ⟨c, ⟨h.2.1, fun x y => by simp [h.2.2, z]⟩, e1⟩)
  · convert sub_mem ((h.1 b hb).2 u) ((h'.1 b hb).2 u) using 1
    funext x; simp; ring
  · obtain ⟨k, rfl⟩ := mem_span_singleton.1 hb
    rw [map_smul]
    refine smul_mem _ _ ?_
    convert sub_mem h.2 h'.2 using 1
    funext x; simp
theorem exists_common_denominator_of_TTw {I : Type} [Fintype I] (z : I → O) (inj : ∀ b ∈ CocycleSpan θ (algebraMap R K), b ∘ z = 0 → b = 0) {s : Module.End K (O → K)} (h : TTw θ (algebraMap R K) χ m κ s) :
    ∃ f ≠ (0 : R), ∀ b, IsContinuousCocycle₃ θ b → ∀ x, algebraMap R K f * s (algebraMap R K ∘ b) x ∈ (algebraMap R K).range := by
  classical
  obtain ⟨r, hr⟩ := (LinearMap.funLeft K K z ∘ₗ (CocycleSpan θ (algebraMap R K)).subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun b e => Subtype.ext (inj b b.2 e))
  choose f n c b' _ e _ using fun i => tt_den (h.1 _ (r (Pi.single i 1)).2).1
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => n i, fun b hb x => ?_⟩
  have : algebraMap R K ∘ b = ∑ i, algebraMap R K (b (z i)) • (r (Pi.single i 1)).1 := by
    have := congrArg Subtype.val (LinearMap.congr_fun hr ⟨_, subset_span ⟨b, hb, rfl⟩⟩)
    rw [LinearMap.comp_apply, pi_eq_sum_univ' ((LinearMap.funLeft K K z ∘ₗ _) _), map_sum] at this
    simpa [-algebraMap_smul] using this.symm
  rw [this, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine ⟨(∏ k ∈ Finset.univ.erase i, f k) * b (z i) * c i x, ?_⟩
  have := congrFun (e i) x
  simp only [map_mul, map_smul, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
  rw [← this]; ring
end
theorem exists_generator_common_denominators {R K : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K] (S : Set K)
    (h : ∃ f ≠ (0 : R), ∀ w ∈ S, algebraMap R K f * w ∈ (algebraMap R K).range) :
    ∃ f ≠ (0 : R), (∀ w ∈ S, algebraMap R K f * w ∈ (algebraMap R K).range) ∧ ∀ g, (∀ w ∈ S, algebraMap R K g * w ∈ (algebraMap R K).range) → f ∣ g := by
  obtain ⟨f, ⟨n, hf⟩, mn⟩ := (wellFounded_dvdNotUnit (α := R)).has_min {f | f ≠ 0 ∧ ∀ w ∈ S, algebraMap R K f * w ∈ (algebraMap R K).range} h
  refine ⟨f, n, hf, fun g hg => ?_⟩
  obtain ⟨f', g', d, cp, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors f n g
  have d0 : d ≠ 0 := left_ne_zero_of_mul n
  have f0 : f' ≠ 0 := right_ne_zero_of_mul n
  refine mul_dvd_mul_left d (IsUnit.dvd (by_contra fun u => mn d ⟨d0, fun w m => ?_⟩ ⟨d0, f', u, rfl⟩))
  obtain ⟨x, hx⟩ := hf w m
  obtain ⟨y, hy⟩ := hg w m
  have : g' * x = f' * y := IsFractionRing.injective R K (by simp only [map_mul] at *; rw [hx, hy]; ring)
  obtain ⟨t, rfl⟩ := cp.dvd_of_dvd_mul_left ⟨y, this⟩
  refine ⟨t, mul_left_cancel₀ (a := algebraMap R K f') (by simpa using f0) ?_⟩
  simp only [map_mul] at hx; rw [hx]; ring
end ProPGrothendieck.MarkedExtensions₂.B
