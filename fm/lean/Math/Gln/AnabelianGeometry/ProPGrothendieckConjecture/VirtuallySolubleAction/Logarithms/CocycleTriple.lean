import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LogarithmAction

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Filter Topology ProPGrothendieck.IR
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
theorem normalizing_triple_on_polynomial_functions (hl : LogarithmsOnPolynomialFunctions) : ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ (e f : MulAut Q →₀ ℂ_[p]) K (le : K ≤ G) (S : Finset (Q → ℂ_[p])), (∀ k ∈ e.support ∪ f.support, k ∈ G) → (∃ G' ≤ G, G'.relIndex G ≠ 0 ∧ G' ≤ Subgroup.normalizer (K : Set _)) → S3 K e f →
    (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ (W : Submodule ℂ_[p] (Q → ℂ_[p])) (r : G →* End ℂ_[p] W) (ρ : K →* End ℂ_[p] W) (E F : End ℂ_[p] W), (∀ φ ∈ S, φ ∈ W) ∧ FiniteDimensional ℂ_[p] W ∧ (∀ φ ∈ W, IsPolynomialAlongLayer φ) ∧ ρ = r.comp (Subgroup.inclusion le) ∧
      (∀ k φ, (r k φ).1 = φ.1 ∘ ⇑k.1⁻¹) ∧ (∀ φ, (E φ).1 = lw e φ.1 ∧ (F φ).1 = lw f φ.1) ∧ (∀ D : Submodule ℂ_[p] (End ℂ_[p] W), (∀ k, ∃ m : ℕ, m ≠ 0 ∧ ∀ n : ℕ, r ((k ^ m) ^ n) ∈ D) → E ∈ D ∧ F ∈ D) ∧
      (∀ k, E * ρ k - ρ k * E ∈ groupSpanSubalgebra ℂ_[p] ρ ∧ F * ρ k - ρ k * F ∈ groupSpanSubalgebra ℂ_[p] ρ) ∧
      (E * F - F * E) * E - E * (E * F - F * E) - 2 • E ∈ groupSpanSubalgebra ℂ_[p] ρ ∧ (E * F - F * E) * F - F * (E * F - F * E) + 2 • F ∈ groupSpanSubalgebra ℂ_[p] ρ := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 e f K le S hs ⟨G', _, ri, nm⟩ s3 pq
  obtain ⟨W, ρ, L, w1, w2, w3, w4, -⟩ := hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 S pq
  generalize κ.range = G at *
  let r : G →* End ℂ_[p] W := ⟨⟨fun k => ρ k⁻¹, LinearMap.ext fun φ => Subtype.ext (by rw [inv_one, (w4 _ _).1]; rfl)⟩, fun k l => LinearMap.ext fun φ => Subtype.ext (by
    change (ρ (k * l)⁻¹ φ).1 = (ρ k⁻¹ (ρ l⁻¹ φ)).1
    rw [mul_inv_rev, (w4 _ _).1, (w4 _ _).1, (w4 _ _).1]; rfl)⟩
  have an := iiL_of_tendsto_pointwise r (fun k => L k⁻¹) fun k φ => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun y => by
    rw [(w4 _ _).2.1]
    refine ((w4 k⁻¹ φ).2.2 y).congr fun n => ?_
    change _ = _ * ((ρ _ φ).1 y - _)
    rw [(w4 _ _).1, ← inv_pow k]; rfl)
  have rt : ∀ (D : Submodule ℂ_[p] (End ℂ_[p] W)) (k : G) (m : ℕ), m ≠ 0 → L (k⁻¹ ^ m)⁻¹ ∈ D → L k ∈ D := fun D k m n o => by
    have := (an k⁻¹).1 m
    simp only [inv_inv] at this
    rwa [this, D.smul_mem_iff (Nat.cast_ne_zero.2 n)] at o
  have lw' : ∀ θ : MulAut Q →₀ ℂ_[p], (∀ k ∈ θ.support, k ∈ G) → ∃ T : End ℂ_[p] W, (∀ φ, (T φ).1 = lw θ φ.1) ∧ ∀ D : Submodule ℂ_[p] (End ℂ_[p] W), (∀ k : G, k.1 ∈ θ.support → L k ∈ D) → T ∈ D := fun θ s =>
    ⟨∑ k ∈ θ.support.attach, θ k • L ⟨k, s k k.2⟩, fun φ => by
      rw [lw, Finsupp.sum, ← Finset.sum_attach θ.support]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, fun k => (w4 k φ).2.1], fun D o => D.sum_mem fun k _ => D.smul_mem _ (o _ k.2)⟩
  obtain ⟨E, e1, e2⟩ := lw' e fun k m => hs k (Finset.mem_union_left _ m)
  obtain ⟨F, f1, f2⟩ := lw' f fun k m => hs k (Finset.mem_union_right _ m)
  let v := finBasis ℂ_[p] W
  obtain ⟨α, β, s1, s3⟩ := s3 (Finset.univ.image fun i => (v i).1) fun φ m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact w3 _ (v i).2
  replace s3 := fun i => s3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨A, a1, a2⟩ := lw' α fun k m => le (s1 k (Finset.mem_union_left _ m))
  obtain ⟨B, b1, b2⟩ := lw' β fun k m => le (s1 k (Finset.mem_union_right _ m))
  let r₀ := r.comp (Subgroup.inclusion le)
  have lk : ∀ k : G, k.1 ∈ K → L k ∈ (groupSpanSubalgebra ℂ_[p] r₀).toSubmodule := fun k m => rt _ k 1 one_ne_zero (((an _).2 _).1 fun n => apply_mem_groupSpanSubalgebra _ r₀ ⟨_, pow_mem (pow_mem (inv_mem m) 1) n⟩)
  have nk : ∀ (k : K) (j : G), L j ∈ (groupSpanSubalgebra ℂ_[p] r₀).toSubmodule.comap (LinearMap.mulRight _ (r₀ k) - LinearMap.mulLeft _ (r₀ k)) := fun k j => by
    obtain ⟨m, m0, -, o, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ri j⁻¹.2
    refine rt _ j m m0.ne' (((an (j⁻¹ ^ m)).2 (groupSpanSubalgebra ℂ_[p] r₀).toSubmodule).2 (r₀ k) fun n => ?_)
    exact Set.mem_of_eq_of_mem ((map_mul r _ _).trans (congrArg (· * _) (map_mul r _ _))).symm (apply_mem_groupSpanSubalgebra _ r₀ ⟨_, (Subgroup.mem_normalizer_iff.1 (nm (pow_mem o n)) _).1 k.2⟩)
  have h1 : ∀ φ, ((E * F - F * E) φ).1 = br (lw e) (lw f) φ.1 := fun φ => by rw [br, ← f1, ← e1, ← e1, ← f1]; rfl
  refine ⟨W, r, r₀, E, F, w1, w2, w3, rfl, fun k φ => (w4 _ _).1, fun φ => ⟨e1 φ, f1 φ⟩, fun D o => ?_, fun k => ⟨e2 _ fun j _ => nk k j, f2 _ fun j _ => nk k j⟩,
    Set.mem_of_eq_of_mem (v.ext fun i => Subtype.ext ?_) (a2 _ fun k m => lk k (s1 k (Finset.mem_union_left _ m))), Set.mem_of_eq_of_mem (v.ext fun i => Subtype.ext ?_) (b2 _ fun k m => lk k (s1 k (Finset.mem_union_right _ m)))⟩
  · have : ∀ k, L k ∈ D := fun k => (o k⁻¹).elim fun m q => rt D k m q.1 (((an _).2 _).1 q.2)
    exact ⟨e2 D fun k _ => this k, f2 D fun k _ => this k⟩
  · have := (s3 i).1
    rw [br, ← e1, ← h1, ← h1, ← e1, ← a1] at this
    exact sub_eq_of_eq_add' this
  · have := (s3 i).2
    rw [br, ← f1, ← h1, ← h1, ← f1, ← b1] at this
    exact (add_comm _ _).trans (eq_neg_add_iff_add_eq.1 this)
theorem normalizingTriple_of_relations_mem_groupSpan {C K B B' : Type} [Field C] [Group K] [Ring B] [Algebra C B] [Ring B'] [Algebra C B'] {ρ : K →* B} {P : Subalgebra C (B × B')} (fn : ∀ x, (0, x) ∈ P → x = 0) {ρ' : K →* B'} (h : ∀ k, (ρ k, ρ' k) ∈ P)
    {E F E' F'} (n : ∀ c ∈ commutator K, IsNilpotent (ρ' c - 1)) (a : ∀ k, E * ρ k - ρ k * E ∈ groupSpanSubalgebra C ρ ∧ F * ρ k - ρ k * F ∈ groupSpanSubalgebra C ρ) (b : (E * F - F * E) * E - E * (E * F - F * E) - 2 • E ∈ groupSpanSubalgebra C ρ)
    (c : (E * F - F * E) * F - F * (E * F - F * E) + 2 • F ∈ groupSpanSubalgebra C ρ) (e : (E, E') ∈ P) (f : (F, F') ∈ P) : isNormalizingTriple C ρ' E' F' :=
  have g := sub_mem (mul_mem e f) (mul_mem f e)
  ⟨n, fun k => ⟨mem_groupSpanSubalgebra_of_pair_mem fn h (a k).1 (sub_mem (mul_mem e (h k)) (mul_mem (h k) e)), mem_groupSpanSubalgebra_of_pair_mem fn h (a k).2 (sub_mem (mul_mem f (h k)) (mul_mem (h k) f))⟩,
    mem_groupSpanSubalgebra_of_pair_mem fn h b (sub_mem (sub_mem (mul_mem g e) (mul_mem e g)) (nsmul_mem e 2)), mem_groupSpanSubalgebra_of_pair_mem fn h c (add_mem (sub_mem (mul_mem g f) (mul_mem f g)) (nsmul_mem f 2))⟩
theorem normalizing_triple_on_cocycles (hl : LogarithmsOnPolynomialFunctions) : ForAllGroupRingPairs fun p _ _ _ _ _ G e f U => ∀ K ≤ G, ∀ ζ ∈ FiniteOrderCharacters₂ p U, (∃ G' ≤ G, G'.relIndex G ≠ 0 ∧ G' ≤ Subgroup.normalizer (K : Set _)) → S3 K e f → PreservesCharacter K ζ → IsUnipotentOnCocycles ⁅K, K⁆ ζ → FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ζ) →
    ∃ (ρ : K →* End ℂ_[p] (ContinuousTwistedCocycles ζ)) (E F : End ℂ_[p] (ContinuousTwistedCocycles ζ)), isNormalizingTriple ℂ_[p] ρ E F ∧ (∀ k c, zeroExtensionFromSubgroup (ρ k c).1 = zeroExtensionFromSubgroup c.1 ∘ ⇑k.1⁻¹) ∧ ∀ c, zeroExtensionFromSubgroup (E c).1 = lw e (zeroExtensionFromSubgroup c.1) ∧ zeroExtensionFromSubgroup (F c).1 = lw f (zeroExtensionFromSubgroup c.1) := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 e f U hs op K le ζ ch nm s3 kp un fd
  obtain ⟨N, nl, cr⟩ : ∃ N ≤ ζ.ker.map U.subtype, IsOpenCharacteristicSubgroup N := PowerSeriesLayers.CharacteristicOpenLayers.exists_characteristicOpen_le (Y := { Q := Q, g := g, a := a, b := b, odd := h1, pro := TowerLevels₃.exists_index_eq_pow_of_proP h2, sf := h3 }) (U := ζ.ker.map U.subtype) (op.isOpenMap_subtype_val _ (IsLocallyConstant.isOpen_fiber ch 1))
  have ct : ∀ k ∈ κ.range, Continuous k := by
    rintro _ ⟨k, rfl⟩
    exact (h7 k).1
  let v := finBasis ℂ_[p] (ContinuousTwistedCocycles ζ)
  obtain ⟨W, r, ρ, E, F, w1, w2, -, rfl, w3, w4, w5, w6, w7, w8⟩ := normalizing_triple_on_polynomial_functions hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 e f K le (Finset.univ.image fun i => zeroExtensionFromSubgroup (v i).1) hs nm s3 fun φ m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact Pq_zeroExtension_cocycle cr nl op _
  generalize κ.range = G at *
  let x : ContinuousTwistedCocycles ζ →ₗ[ℂ_[p]] Q → ℂ_[p] := Function.ExtendByZero.linearMap ℂ_[p] (↑) ∘ₗ (ContinuousTwistedCocycles ζ).subtype
  obtain ⟨ι, hι⟩ : ∃ ι : ContinuousTwistedCocycles ζ →ₗ[ℂ_[p]] W, ∀ c, (ι c).1 = zeroExtensionFromSubgroup c.1 := ⟨x.codRestrict W fun c => (Submodule.span_le (p := W.comap x)).2 (Set.range_subset_iff.2 fun i => w1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (v.mem_span c), fun _ => rfl⟩
  have i : Function.Injective ι := fun c d o => Subtype.ext (funext fun y => by rw [← zeroExtensionFromSubgroup_coe c.1, ← hι, o, hι, zeroExtensionFromSubgroup_coe])
  have fn := eq_zero_of_zero_mem_intertwinedPairsInto i
  have dk : ∀ k : G, k.1 ∈ iiK ζ → ∃ y, (r k, y) ∈ intertwinedPairsInto ι := fun k m => exists_pair_mem_intertwined_of_preserves_range i fun c => (exists_cocycle_zeroExtension_comp (inv_mem m) (ct _ k⁻¹.2) c).imp fun d o => Subtype.ext (by rw [w3, hι, hι, o])
  obtain ⟨⟨⟨E₀, E'⟩, e', e0⟩, ⟨F₀, F'⟩, f', f0⟩ := w5 ((intertwinedPairsInto ι).toSubmodule.map (LinearMap.fst _ _ _)) fun k => (exists_pow_mem_characterStabilizer (g := k.1) cr nl fun n => ct _ (pow_mem k.2 n)).imp fun m o =>
    ⟨o.1, fun n => (dk ((k ^ m) ^ n) (pow_mem o.2 n)).elim fun y q => ⟨_, q, rfl⟩⟩
  obtain rfl : E₀ = E := e0
  obtain rfl : F₀ = F := f0
  obtain ⟨ρ, h⟩ := exists_monoidHom_pair_mem (ρ := r.comp (Subgroup.inclusion le)) fn fun k => dk _ (le_characterStabilizer_of_Kp kp k.2)
  have tr : ∀ {T T'}, (T, T') ∈ intertwinedPairsInto ι → ∀ c, zeroExtensionFromSubgroup (T' c).1 = (T (ι c)).1 := fun o c => (hι _).symm.trans (congrArg Subtype.val (o c)).symm
  have rk : ∀ k c, zeroExtensionFromSubgroup (ρ k c).1 = zeroExtensionFromSubgroup c.1 ∘ ⇑k.1⁻¹ := fun k c => (tr (h k) c).trans ((w3 _ _).trans (by rw [hι]; rfl))
  refine ⟨ρ, E', F', normalizingTriple_of_relations_mem_groupSpan fn h (fun k m => End.isNilpotent_iff_of_finite.2 fun c => ?_) w6 w7 w8 e' f', rk, fun c => ⟨by rw [tr e', (w4 _).1, hι], by rw [tr f', (w4 _).2, hι]⟩⟩
  have u := apply_mem_of_mem_characterStabilizer (le_characterStabilizer_of_Kp kp (inv_mem k.2))
  obtain ⟨n, o⟩ := un k.1⁻¹ (inv_mem (K.map_subtype_commutator.le ⟨k, m, rfl⟩)) (fun y => ⟨_, u y⟩) (fun _ => rfl) c c.2
  refine ⟨n, Subtype.ext (.trans ?_ o)⟩
  rw [End.pow_apply]
  refine Function.Semiconj.iterate_right (f := Subtype.val) (fun d => funext fun y => ?_) n c
  change (ρ k d).1 y - d.1 y = d.1 ⟨_, u y⟩ - d.1 y
  rw [← zeroExtensionFromSubgroup_coe (ρ k d).1, rk, ← zeroExtensionFromSubgroup_coe d.1 ⟨_, u y⟩]; rfl
theorem indexIsInteger_of_nodalCurveReduction (hl : LogarithmsOnPolynomialFunctions) (s2 : S2) : IndexIsInteger := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 e f U hs op K le B ζ ch x nm s3 _ ku _ _ _
  by_cases fd : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ζ)
  · obtain ⟨ρ, E, F, o, -, h⟩ := normalizing_triple_on_cocycles hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 e f U hs op K le ζ ch nm s3 (ku ζ ch fun _ _ => rfl).1 (ku ζ ch fun _ _ => rfl).2 fd
    have k : ∀ c y, ((E * F - F * E) c).1 y = br (lw e) (lw f) (zeroExtensionFromSubgroup c.1) y.1 := fun c y => by
      rw [br, ← (h c).1, ← (h c).2, ← (h _).1, ← (h _).2, Pi.sub_apply, zeroExtensionFromSubgroup_coe, zeroExtensionFromSubgroup_coe]; rfl
    refine (trace_sq_int_of_isNormalizingTriple s2 o).imp fun a q => .trans (congrArg (fun A => LinearMap.trace _ _ (A ^ 2)) (LinearMap.ext fun c => Subtype.ext (funext fun y => ?_))) q
    exact (Classical.epsilon_spec (p := fun A : End ℂ_[p] (ContinuousTwistedCocycles ζ) => ∀ c y, (A c).1 y = br (lw e) (lw f) (zeroExtensionFromSubgroup c.1) y.1) ⟨_, k⟩ c y).trans (k c y).symm
  · exact ⟨0, by rw [ix, LinearMap.trace, dif_neg fun ⟨s, ⟨v⟩⟩ => fd (.of_basis v)]; simp⟩
end ProPGrothendieck.VirtuallySolubleAction
