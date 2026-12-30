import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.SubquotientMaps

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule
variable {O R K M : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [Field K]
section
variable (θ θ' : O →* R) (a : R →+* K)
def coboundaryWedge (g h : O) : (O → K) →ₗ[K] K := ⟨⟨fun c => c g * (a (θ h) - 1) - c h * (a (θ g) - 1), fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩
def isIntegralCocycleMap (s : End K (O → K)) : Prop := ∀ z, IsContinuousCocycle₃ θ z → ∀ g h, coboundaryWedge θ' a g h (s (a ∘ z)) ∈ a.range
def isCharacterSymmetry (γ : R →+* R) (Γ : K →+* K) (k : O →* O) : Prop := Continuous γ ∧ Continuous k ∧ (∀ r, Γ (a r) = a (γ r)) ∧ ∀ x, γ (θ (k x)) = θ x
def n3p (κ : M → O → O) (u : M) : End K (O → K) := LinearMap.funLeft K K (κ u)
variable {θ θ' a} {γ γ' : R →+* R} {Γ Γ' : K →+* K} {k k' : O →* O}
omit [TopologicalSpace O] [TopologicalSpace R] in
theorem coboundaryWedge_eq_zero_of_mem {c : O → K} (m : c ∈ CoboundarySpan θ a) (g h : O) : coboundaryWedge θ a g h c = 0 := by
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 m
  simp [coboundaryWedge, mul_comm]
omit [TopologicalSpace O] [TopologicalSpace R] in
theorem mem_of_coboundaryWedge_eq_zero {c : O → K} {h : O} (n : a (θ h) ≠ 1) (m : ∀ g, coboundaryWedge θ a g h c = 0) : c ∈ CoboundarySpan θ a :=
  mem_span_singleton.2 ⟨c h / (a (θ h) - 1), funext fun g => by
    have := sub_ne_zero.2 n
    have e : c g * _ - c h * _ = 0 := m g
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination -e⟩
theorem isContinuousCocycle_comp_of_isCharacterSymmetry (d : isCharacterSymmetry θ a γ Γ k) {z : O → R} (h : IsContinuousCocycle₃ θ z) : IsContinuousCocycle₃ θ (γ ∘ z ∘ k) ∧ Γ ∘ (a ∘ z) ∘ k = a ∘ γ ∘ z ∘ k :=
  ⟨⟨d.1.comp (h.1.comp d.2.1), fun x y => by simp [h.2, d.2.2.2]⟩, funext fun _ => d.2.2.1 _⟩
omit [Group O] [TopologicalSpace O] in
theorem comp_mem_span_of_comp_mem (k : O → O) {S : Set (O → K)} (h : ∀ c ∈ S, Γ ∘ c ∘ k ∈ S) : ∀ c ∈ span K S, Γ ∘ c ∘ k ∈ span K S := fun _ m =>
  span_induction (p := fun c _ => Γ ∘ c ∘ k ∈ span K S) (fun c m => subset_span (h c m)) (by convert (span K S).zero_mem; funext; simp)
    (fun _ _ _ _ x y => by convert add_mem x y; funext; simp) (fun c _ _ x => by convert smul_mem _ (Γ c) x; funext; simp) m
theorem comp_mem_cocycleSpan_of_isCharacterSymmetry (d : isCharacterSymmetry θ a γ Γ k) : ∀ c ∈ CocycleSpan θ a, Γ ∘ c ∘ k ∈ CocycleSpan θ a := comp_mem_span_of_comp_mem k (by rintro _ ⟨z, h, rfl⟩; exact ⟨_, isContinuousCocycle_comp_of_isCharacterSymmetry d h⟩)
theorem comp_mem_coboundarySpan_of_isCharacterSymmetry (d : isCharacterSymmetry θ a γ Γ k) : ∀ c ∈ CoboundarySpan θ a, Γ ∘ c ∘ k ∈ CoboundarySpan θ a := comp_mem_span_of_comp_mem k (by rintro _ rfl; funext x; simp [d.2.2.1, d.2.2.2])
theorem exists_conjugate_isIntegralCocycleMap {κ : M → O → O} {s : End K (O → K)} (d : isCharacterSymmetry θ' a γ Γ k) (d' : isCharacterSymmetry θ a γ' Γ' k') (i : ∀ t, Γ (Γ' t) = t) (j : ∀ u, ∃ v, κ u ∘ k' = k' ∘ κ v ∧ κ v ∘ k = k ∘ κ u)
    (e : isEquivariantSubquotientMap (n3p κ) (CocycleSpan θ a) (CoboundarySpan θ a) (CocycleSpan θ' a) (CoboundarySpan θ' a) s) (f : isIntegralCocycleMap θ θ' a s) :
    ∃ t, isEquivariantSubquotientMap (n3p κ) (CocycleSpan θ a) (CoboundarySpan θ a) (CocycleSpan θ' a) (CoboundarySpan θ' a) t ∧ isIntegralCocycleMap θ θ' a t ∧ ∀ c, t c = Γ ∘ s (Γ' ∘ c ∘ k') ∘ k := by
  refine ⟨⟨⟨fun c => Γ ∘ s (Γ' ∘ c ∘ k') ∘ k, fun x y => ?_⟩, fun t x => ?_⟩, ⟨fun b m => ⟨comp_mem_cocycleSpan_of_isCharacterSymmetry d _ (e.1 _ (comp_mem_cocycleSpan_of_isCharacterSymmetry d' _ m)).1, fun u => ?_⟩,
    fun b m => comp_mem_coboundarySpan_of_isCharacterSymmetry d _ (e.2 _ (comp_mem_coboundarySpan_of_isCharacterSymmetry d' _ m))⟩, fun z h g l => ?_, fun _ => rfl⟩
  · rw [show Γ' ∘ (x + y) ∘ k' = Γ' ∘ x ∘ k' + Γ' ∘ y ∘ k' by funext; simp, map_add]; funext; simp
  · dsimp only
    rw [show Γ' ∘ (t • x) ∘ k' = Γ' t • Γ' ∘ x ∘ k' by funext; simp, map_smul]; funext; simp [i]
  · obtain ⟨v, p, q⟩ := j u
    convert comp_mem_coboundarySpan_of_isCharacterSymmetry d _ ((e.1 _ (comp_mem_cocycleSpan_of_isCharacterSymmetry d' _ m)).2 v) using 1
    funext x
    show Γ (s (Γ' ∘ b ∘ κ u ∘ k') (k x)) - Γ (s _ ((k ∘ κ u) x)) = Γ (s (Γ' ∘ b ∘ k' ∘ κ v) (k x) - s _ ((κ v ∘ k) x))
    rw [p, q, map_sub]
  · obtain ⟨r, q⟩ := f _ (isContinuousCocycle_comp_of_isCharacterSymmetry d' h).1 (k g) (k l)
    refine ⟨γ r, ?_⟩
    rw [← d.2.2.1, q, ← (isContinuousCocycle_comp_of_isCharacterSymmetry d' h).2]
    simp [coboundaryWedge, d.2.2.1, d.2.2.2]
theorem actionSpansSubquotientEnd_cocycleSpan [IsTopologicalRing R] {κ : M → O →* O} (c : Continuous θ) (h : ∀ u, Continuous (κ u) ∧ ∀ x, θ (κ u x) = θ x) (s : SpansCohomologyEndomorphisms θ a fun u => κ u) :
    actionSpansSubquotientEnd (n3p fun u => κ u) (CocycleSpan θ a) (CoboundarySpan θ a) := by
  have d : ∀ u, isCharacterSymmetry θ a (.id _) (.id _) (κ u) := fun u => ⟨continuous_id, (h u).1, fun _ => rfl, (h u).2⟩
  refine ⟨span_mono (by rintro _ rfl; exact ⟨fun x => θ x - 1, ⟨by fun_prop, fun x y => by simp; ring⟩, by funext; simp⟩), fun u => ⟨comp_mem_cocycleSpan_of_isCharacterSymmetry (d u), comp_mem_coboundarySpan_of_isCharacterSymmetry (d u)⟩, fun f x y => ?_⟩
  obtain ⟨c, h⟩ := s f x y
  refine ⟨c.sum fun u t => t • n3p _ u, sum_mem fun u _ => smul_mem _ _ (subset_span ⟨u, rfl⟩), fun z m => ?_⟩
  convert h z m
  simp only [Finsupp.sum, LinearMap.sum_apply]; rfl
end
variable {g : ℕ} (z : Fin g ⊕ Fin g → O) {θ θ' : O →* R} [IsDomain R] [Algebra R K] [IsFractionRing R K]
variable (θ) in
def cocyclesDeterminedByValues : Prop := (∀ v, mu (θ ∘ z - 1) v = 0 ↔ ∃ c, IsContinuousCocycle₃ θ c ∧ c ∘ z = v) ∧ ∃ J : O → _ → R, ∀ c, IsContinuousCocycle₃ θ c → ∀ x, c x = ∑ i, J x i * c (z i)
variable {z}
theorem exists_integral_cocycle_with_values (v : cocyclesDeterminedByValues z θ) : ∃ ι : (_ → K) →ₗ[K] O → K, (∀ c ∈ CocycleSpan θ (algebraMap R K), ι (c ∘ z) = c ∧ mu (algebraMap R K ∘ (θ ∘ z - 1)) (c ∘ z) = 0) ∧
    (∀ w, mu (algebraMap R K ∘ (θ ∘ z - 1)) w = 0 → ∃ c ∈ CocycleSpan θ (algebraMap R K), c ∘ z = w) ∧ ∀ w x, (∀ i, w i ∈ (algebraMap R K).range) → ι w x ∈ (algebraMap R K).range := by
  obtain ⟨v, J, hJ⟩ := v
  refine ⟨Matrix.mulVecLin (Matrix.of fun x i => algebraMap R K (J x i)), fun c m => ?_, fun w m => ?_, fun w x h => show ∑ i, algebraMap R K (J x i) * w i ∈ _ from sum_mem fun i _ => mul_mem (RingHom.mem_range_self _ _) (h i)⟩
  · induction m using span_induction with
    | mem _ m =>
      obtain ⟨c, m, rfl⟩ := m
      exact ⟨funext fun x => by simp [hJ c m x, Matrix.mulVec, dotProduct], (mu_comp_ringHom _ _ (c ∘ z)).trans (by rw [(v _).2 ⟨c, m, rfl⟩, map_zero])⟩
    | zero => exact ⟨map_zero _, by simp [mu]⟩
    | add x y _ _ a b => exact ⟨(map_add _ (x ∘ z) (y ∘ z)).trans (by rw [a.1, b.1]), by
        have := congrArg₂ (· + ·) a.2 b.2
        simp only [mu, ← Finset.sum_add_distrib, add_zero] at this ⊢
        exact (Finset.sum_congr rfl fun _ _ => by simp; ring).trans this⟩
    | smul t x _ a => exact ⟨(map_smul _ t (x ∘ z)).trans (by rw [a.1]), by
        have := congrArg (t * ·) a.2
        simp only [mu, Finset.mul_sum, mul_zero] at this ⊢
        exact (Finset.sum_congr rfl fun _ _ => by simp; ring).trans this⟩
  · obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) w
    choose y h using h
    have n := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) D.2
    obtain ⟨c, q, rfl⟩ := (v y).1 (IsFractionRing.injective R K (by
      have := congrArg (algebraMap R K D * ·) m
      simp only [map_zero, mu, Finset.mul_sum, mul_zero, map_sum] at this ⊢
      exact (Finset.sum_congr rfl fun _ _ => by simp [h, Algebra.smul_def]; ring).trans this))
    exact ⟨_, smul_mem _ (algebraMap R K D)⁻¹ (subset_span ⟨c, q, rfl⟩), funext fun i => by
      have : algebraMap R K (c (z i)) = _ := h i
      simp [this, Algebra.smul_def, n]⟩
variable [UniqueFactorizationMonoid R] {ρ : M → End K (O → K)}
theorem exists_generator_isIntegralCocycleMap (a : R →+* K) (ha : a = algebraMap R K) (S : actionSpansSubquotientEnd ρ (CocycleSpan θ a) (CoboundarySpan θ a)) (S' : actionSpansSubquotientEnd ρ (CocycleSpan θ' a) (CoboundarySpan θ' a)) (v : cocyclesDeterminedByValues z θ) (v' : cocyclesDeterminedByValues z θ') (n' : ∃ x, θ' x ≠ 1)
    (h : ∃ s, isEquivariantSubquotientMap ρ (CocycleSpan θ a) (CoboundarySpan θ a) (CocycleSpan θ' a) (CoboundarySpan θ' a) s ∧ ∃ b ∈ CocycleSpan θ a, s b ∉ CoboundarySpan θ' a) : ∃ s, isEquivariantSubquotientMap ρ (CocycleSpan θ a) (CoboundarySpan θ a) (CocycleSpan θ' a) (CoboundarySpan θ' a) s ∧ (∃ b ∈ CocycleSpan θ a, s b ∉ CoboundarySpan θ' a) ∧
      isIntegralCocycleMap θ θ' a s ∧ ∀ t, isEquivariantSubquotientMap ρ (CocycleSpan θ a) (CoboundarySpan θ a) (CocycleSpan θ' a) (CoboundarySpan θ' a) t → isIntegralCocycleMap θ θ' a t → ∃ c, ∀ b ∈ CocycleSpan θ a, t b - a c • s b ∈ CoboundarySpan θ' a := by
  subst ha
  obtain ⟨s, e, n⟩ := h
  obtain ⟨ι, i, -⟩ := exists_integral_cocycle_with_values (K := K) v
  obtain ⟨ι', i', -, j⟩ := exists_integral_cocycle_with_values (K := K) v'
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) fun l : _ × _ => s (ι (Pi.single l.1 1)) (z l.2)
  have nD := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) D.2
  have ia := IsFractionRing.injective R K
  have nz : ∀ c : K, c ≠ 0 → ∃ b ∈ CocycleSpan θ (algebraMap R K), (c • s) b ∉ CoboundarySpan θ' (algebraMap R K) := fun c m => n.imp fun b q => ⟨q.1, fun k => q.2 ((smul_mem_iff _ m).1 k)⟩
  have e1 := isEquivariantSubquotientMap_smul e (algebraMap R K D)
  have f : isIntegralCocycleMap θ θ' (algebraMap R K) (algebraMap R K D • s) := fun y m => by
    have m : algebraMap R K ∘ y ∈ CocycleSpan θ (algebraMap R K) := subset_span ⟨y, m, rfl⟩
    have : ∀ x, (algebraMap R K D • s) (algebraMap R K ∘ y) x ∈ (algebraMap R K).range := fun x => by
      rw [← (i' _ (e1.1 _ m).1).1]
      refine j _ _ fun l => ?_
      rw [← (i _ m).1, pi_eq_sum_univ' ((algebraMap R K ∘ y) ∘ z)]
      simp only [map_sum, map_smul, Function.comp_apply, Finset.sum_apply]
      exact sum_mem fun k _ => mul_mem ⟨_, rfl⟩ (by have := h (k, l); rwa [Algebra.smul_def] at this)
    exact fun _ _ => sub_mem (mul_mem (this _) (sub_mem ⟨_, rfl⟩ (one_mem _))) (mul_mem (this _) (sub_mem ⟨_, rfl⟩ (one_mem _)))
  obtain ⟨G, nG, dG, hG⟩ := exists_common_divisor_mul_mem_range_algebraMap (K := K) {r | ∃ y g h, IsContinuousCocycle₃ θ y ∧ algebraMap R K r = coboundaryWedge θ' (algebraMap R K) g h ((algebraMap R K D • s) (algebraMap R K ∘ y))} (by
    by_contra! q
    obtain ⟨b, m, n⟩ := nz _ nD
    obtain ⟨x, n'⟩ := n'
    refine n ((span_le (p := comap (algebraMap R K D • s) (CoboundarySpan θ' (algebraMap R K)))).2 ?_ m)
    rintro _ ⟨y, m, rfl⟩
    refine mem_of_coboundaryWedge_eq_zero (h := x) (fun k => n' (ia (by rw [k, map_one]))) fun g => ?_
    obtain ⟨r, k⟩ := f y m g x
    rw [← k, q r ⟨y, g, x, m, k⟩, map_zero])
  have nG : algebraMap R K G ≠ 0 := by simpa using nG
  refine ⟨_, isEquivariantSubquotientMap_smul e1 (algebraMap R K G)⁻¹, by rw [smul_smul]; exact nz _ (mul_ne_zero (inv_ne_zero nG) nD), fun y m g x => ?_, fun t et ft => ?_⟩
  · obtain ⟨r, k⟩ := f y m g x
    obtain ⟨r, rfl⟩ := dG r ⟨y, g, x, m, k⟩
    exact ⟨r, by rw [LinearMap.smul_apply, map_smul, ← k]; simp [nG]⟩
  · obtain ⟨c, k⟩ := exists_sub_smul_mem_of_isEquivariantSubquotientMap S S' e1 (nz _ nD) et
    obtain ⟨r, q⟩ := hG c (by
      rintro r ⟨y, g, x, m, q⟩
      have := coboundaryWedge_eq_zero_of_mem (k _ (subset_span ⟨y, m, rfl⟩)) g x
      rw [map_sub, map_smul, sub_eq_zero] at this
      rw [q, ← smul_eq_mul, ← this]; exact ft y m g x)
    exact ⟨r, fun b m => by rw [q, LinearMap.smul_apply, smul_smul, mul_inv_cancel_right₀ nG]; exact k b m⟩
end ProPGrothendieck.MarkedExtensions₂.B
