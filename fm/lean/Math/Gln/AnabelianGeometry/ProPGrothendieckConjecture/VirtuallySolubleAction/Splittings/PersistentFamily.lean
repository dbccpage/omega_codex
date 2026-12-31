import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.ImagesSpannedBySections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {V U : Type} [Group V] [TopologicalSpace V] [Group U] [TopologicalSpace U] {ψ : Pt p V} {M : Fa p V} {N : Set (V → V)} {W : Submodule ℂ_[p] (V → ℂ_[p])}
theorem coboundaries_le_cocycles_point (c : Continuous ψ) : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := (span_singleton_le_iff_mem _ _).2 (character_sub_one_mem_Zc c)
theorem saturation_le_cocycles_of_continuous (c : Continuous ψ) : sat M ψ ≤ ContinuousTwistedCocycles ψ := sup_le (coboundaries_le_cocycles_point c) (span_le.2 (by rintro _ ⟨s, -, b, -, rfl⟩; exact b ψ c))
theorem comp_mem_cocycles_comp {k : U →* V} (c : Continuous k) {d} (m : d ∈ ContinuousTwistedCocycles ψ) : d ∘ k ∈ ContinuousTwistedCocycles (ψ.comp k) := mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp c, fun u v => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2]⟩
theorem coboundaries_le_pq_of_le_cocycles (c : Continuous ψ) (w : W ≤ ContinuousTwistedCocycles (invCharacter ψ)) : TwistedCoboundaries ψ ≤ pq ψ W := (span_singleton_le_iff_mem _ _).2 ((mem_pq_iff_of_mul_eq_one (DFunLike.congr_fun (invCharacter_mul_self ψ))).2
  ⟨character_sub_one_mem_Zc c, fun v m => ⟨v * ψ, (mem_continuousTwistedCocycles_iff₂.1 (w m)).1.mul c, fun x y => by simp only [Pi.mul_apply, (mem_continuousTwistedCocycles_iff₂.1 (w m)).2, map_mul]; ring⟩⟩)
theorem stable_subspace_inf {X Y} (a : IsStableCocycleSubmodule N ψ X) (b : IsStableCocycleSubmodule N ψ Y) : IsStableCocycleSubmodule N ψ (X ⊓ Y) := ⟨le_inf a.1 b.1, inf_le_of_left_le a.2.1, fun k m c o => ⟨a.2.2 k m c o.1, b.2.2 k m c o.2⟩⟩
variable [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V)
include f
theorem st_pq_of_st_invCharacter (h : isPointPreservingMonoid p N) (su : ∀ k ∈ N, Function.Surjective k) (c : Continuous ψ) (s : IsStableCocycleSubmodule N (invCharacter ψ) W) : IsStableCocycleSubmodule N ψ (pq ψ W) := by
  obtain ⟨-, -, -, n, x, -, -, -, d⟩ := f
  have := i1_fd x d (invCharacter ψ)
  have e := DFunLike.congr_fun (invCharacter_mul_self ψ)
  refine ⟨coboundaries_le_pq_of_le_cocycles c s.2.1, fun _ m => ((mem_pq_iff_of_mul_eq_one e).1 m).1, fun k m a o => (mem_pq_iff_of_mul_eq_one e).2 ⟨(stable_coboundaries_and_cocycles h c).2.2.2 k m a ((mem_pq_iff_of_mul_eq_one e).1 o).1, fun v w => ?_⟩⟩
  obtain ⟨v', w', rfl⟩ := exists_comp_eq_of_surjective s m (su k m) v w
  obtain ⟨b, b1, b2⟩ := ((mem_pq_iff_of_mul_eq_one e).1 o).2 v' w'
  obtain ⟨σ, rfl, s1, s2⟩ := h.2.2 k m
  exact ⟨b ∘ σ, b1.comp s1, fun x y => by simp only [Function.comp, map_mul, b2, s2 ψ c, s2 _ (continuous_invCharacter c)]⟩
variable [CompactSpace U] {j : U → V} (c : Continuous j) (ω : Pt p V → Pt p U) (e : ∀ Ψ y, ω Ψ y = Ψ (j y))
include c e
theorem comp_mem_bf {φ} (m : φ ∈ BoundedCharacterFunctions p U) : φ ∘ ω ∈ BoundedCharacterFunctions p V := (boundedRingNoetherianFactorial_holds p V f).2.2.2.2.2 U j ω 1 (.const 1) c (fun _ _ => (e _ _).trans (mul_one _).symm) φ m
theorem th_pullback_of_surjective₂ (su : ∀ ψ : Pt p U, Continuous ψ → ∃ Ψ : Pt p V, Continuous Ψ ∧ ω Ψ = ψ) {R : Pt p U → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ => R (ω Ψ) := by
  obtain ⟨φ, m, ⟨ψ, -, a, n⟩, k⟩ := h
  obtain ⟨Ψ, b, rfl⟩ := su ψ a
  exact ⟨_, comp_mem_bf f c ω e m, ⟨Ψ, trivial, b, n⟩, fun Ψ _ b => k _ trivial ((b.comp c).congr fun y => (e Ψ y).symm)⟩
end
theorem splittingLinear_a2 {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {U₀ U : Subgroup Q} (h : A2 (p := p) (U := U) G U₀ ContinuousTwistedCocycles) (M : Fa p U) : A2 G U₀ (sat M) :=
  ev_mono₃ h fun _ t => holdsOffThinSubset_mono t fun _ _ c o S' S l => o S' S (l.trans (saturation_le_cocycles_of_continuous c))
theorem holdsOffThinSet_saturation_inf_sup_annihilator : ForAllGroupsAndSublayers fun p _ Q _ _ _ G _ U => HasFreeFiniteRankHomology p U ∧ HasFreeFiniteRankHomology p (U × U) ∧ (∀ O (h : O ≤ U), IsOpen (O : Set Q) → HoldsOffThinSet fun ψ : Pt p U => ψ.comp (Subgroup.inclusion h) ≠ 1) ∧ (∀ ψ : Pt p U, Continuous ψ → ψ ≠ 1 → sat ContinuousTwistedCocycles ψ = ContinuousTwistedCocycles ψ) ∧
    (HoldsForDeepGroups p G U fun N => isPointPreservingMonoid p N ∧ (∀ k ∈ N, Function.Surjective k) ∧ ∃ K ≤ HomologyTrivialStabilizer p G U, N = rs K U) ∧ (∀ M : Fa p U, (∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ) → (HoldsForDeepGroups p G U fun N => ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ)) → IsRationalStableFamily G (sat M)) ∧
    ∀ M M' : Fa p U, IsRationalStableFamily G M → IsRationalStableFamily G M' → HoldsOffThinSet fun ψ => sat (M ⊓ M') ψ = M ψ ⊓ M' ψ ∧ sat (M ⊔ M') ψ = M ψ ⊔ M' ψ ∧ ∀ χ, χ * ψ = 1 → pp M ψ = pq ψ (M χ) := by
  intro p hp Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 E _ _ _ _ κ cκ sm U₀ cj cr U le o
  obtain ⟨f1, f2, -⟩ := kf_holds p Q g a b G h1 h2 h3 h4 h5 U U o o
  obtain ⟨h, x, θ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  have := (boundedRingNoetherianFactorial_holds p U f1).2.1.1
  have ks := fun M => saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G h1 h2 h3 h4 h5 U (uc p U) M o fun _ _ => rfl
  have gd : HoldsForDeepGroups p κ.range U fun N => isPointPreservingMonoid p N ∧ (∀ k ∈ N, Function.Surjective k) ∧ ∃ K ≤ HomologyTrivialStabilizer p κ.range U, N = rs K U := by
    obtain ⟨O, l, c⟩ := exists_cr_le_of_sf h2 h3 o
    refine ⟨O, 0, c, fun O' l' d _ c' => ?_⟩
    obtain ⟨k1, -, k2⟩ := (deepGroupProperties_holds p Q g a b G h1 h2 h3 h4 h5 E κ cκ sm U₀ cj cr U le o).2 O' (l'.trans l) c'
    obtain ⟨r, e, hr⟩ := k2 _ ((dr_le_self d).trans k1)
    refine ⟨?_, ?_, _, (dr_le_self d).trans k1, rfl⟩ <;> rw [e]
    · exact ⟨⟨1, by simp⟩, by rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩; exact ⟨k * k', by simp⟩, by rintro _ ⟨k, rfl⟩; exact ⟨(r k).toMonoidHom, rfl, (hr k).1, (hr k).2.2⟩⟩
    · rintro _ ⟨k, rfl⟩; exact (r k).surjective
  refine ⟨f1, f2, fun O l oO => ?_, fun ψ c n => ?_, gd, fun M b s => ⟨(ks M b).1, ev_mono₃ (ev_and₂ gd s) fun N k => stable_sat_of_holdsOffThinSet k.1.1 (Th_of_forall_continuous k.2)⟩,
    fun M M' r r' => ((ks M fun ψ _ => r.1 ▸ le_sup_left).2.2.2 M' r.1 r'.1).2.1⟩
  · let i : Fin h ⊕ Fin h := .inl ⟨0, by have := u.2.1.1; omega⟩
    obtain ⟨n, n0, -, m, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (relIndex_ne_zero_of_isOpen₃ (U := U) oO) (x i).2
    obtain ⟨ev, c, e, -⟩ := exists_continuous_eval_hasSum (p := p) (fun _ : Fin h ⊕ Fin h => (p : ℂ_[p])) fun _ => by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
    refine ⟨(fun ψ => ψ (x i ^ n)) - fun ψ => ψ 1, sub_mem (character_apply_mem_boundedFunctions _) (character_apply_mem_boundedFunctions _), ⟨ev.toMonoidHom.comp θ, trivial, c.comp u.2.2.1, ?_⟩, fun ψ _ _ k q => k (sub_eq_zero.2 ((DFunLike.congr_fun q ⟨_, m⟩).trans (map_one ψ).symm))⟩
    have : (1 + p) ^ n ≠ 1 := (one_lt_pow₀ (by have := hp.1.pos; omega) n0.ne').ne'
    simp only [Pi.sub_apply, map_pow, map_one, sub_ne_zero, MonoidHom.comp_apply, u.2.2.2]
    rw [show ev.toMonoidHom (1 + MvPowerSeries.X i) = 1 + p by simp [e]]
    exact_mod_cast this
  · rw [sat_eq_vs_sc (fun _ => coboundaries_le_cocycles_point) ⟨ψ, c⟩, le_antisymm sc_le_zs fun s m => mem_sc_iff.2 ⟨m, Th_of_forall_continuous fun ψ _ c => mem_zs_uc_iff.1 m ⟨ψ, c⟩⟩]
    exact (((sectionsFoxVectorsFibres_holds p Q g a b G h1 h2 h3 h4 h5 U h x θ U u f1 (uc p U) ⟨id, 1, continuous_id, .const 1, fun _ _ => (mul_one _).symm⟩).2.2 ⟨ψ, c⟩ ψ rfl).2.1 n).1.symm
theorem exists_persistent_sat_cocycles : ForAllGroupsAndCharacteristicLayers fun p _ _ _ _ _ G U₀ => ∃ m, IsPersistentOfRank G U₀ (fun U => (sat ContinuousTwistedCocycles : Fa p U)) m := by
  intro p hp Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 E _ _ _ _ κ cκ sm U₀ cj cr
  have K := holdsOffThinSet_saturation_inf_sup_annihilator p Q g a b G h1 h2 h3 h4 h5 E κ cκ sm U₀ cj cr
  refine ⟨2 * (g - 1) * U₀.index, ⟨fun U le o k ⟨_, ⟨q, _, rfl⟩, e⟩ ψ c => ?_, fun U le o => ⟨?_, fun O h => ?_⟩⟩, fun U le o => ?_⟩ <;> obtain ⟨f1, -, ne, sz, gd, ra, -⟩ := K U le o
  · have := f1.1
    have it : ∀ n : ℕ, ∀ y ∈ U, q ^ n * y * (q ^ n)⁻¹ ∈ U := fun n y m => by
      induction n with
      | zero => simpa using m
      | succ n i => convert (k ⟨_, i⟩).2 using 1; rw [e, MulAut.conj_apply]; group
    obtain ⟨n, n0, -, m, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (relIndex_ne_zero_of_isOpen₃ (U := ⊤) o) (Subgroup.mem_top q)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0.ne'
    let k' : U →* U := ((MulAut.conj q⁻¹).toMonoidHom.comp U.subtype).codRestrict U fun y => by
      convert it n _ (mul_mem (mul_mem (inv_mem m) y.2) m) using 1
      change q⁻¹ * y * q⁻¹⁻¹ = _; group
    have c1 : Continuous k := continuous_induced_rng.2 (Continuous.congr (f := fun y : U => q * y * q⁻¹) (by fun_prop) fun y => (e y).symm)
    have c2 : Continuous k' := (show Continuous fun y : U => q⁻¹ * y * q⁻¹⁻¹ by fun_prop).subtype_mk _
    have i1 : ∀ χ : Pt p U, (χ.comp k').comp k = χ := fun χ => MonoidHom.ext fun y => congrArg χ (Subtype.ext (show q⁻¹ * k y * q⁻¹⁻¹ = y by rw [e, MulAut.conj_apply]; group))
    have i2 : (ψ.comp k).comp k' = ψ := MonoidHom.ext fun y => congrArg ψ (Subtype.ext ((e _).trans (show q * (q⁻¹ * y * q⁻¹⁻¹) * q⁻¹ = y by group)))
    suffices sat ContinuousTwistedCocycles ψ ≤ comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k) (sat ContinuousTwistedCocycles (ψ.comp k)) from fun d m => this m
    refine sup_le (span_le.2 (by rintro _ rfl; exact mem_sup_left (subset_span rfl))) (span_le.2 ?_)
    rintro _ ⟨s, s1, s2, -, rfl⟩
    have z : ∀ χ : Pt p U, Continuous χ → s (χ.comp k') ∘ k ∈ ContinuousTwistedCocycles χ := fun χ d => by have := comp_mem_cocycles_comp c1 (s2 (χ.comp k') (d.comp c2)); rwa [i1] at this
    exact mem_sup_right (subset_span ⟨fun χ => s (χ.comp k') ∘ k, fun y => comp_mem_bf f1 c2 (·.comp k') (fun _ _ => rfl) (s1 (k y)), z, Th_of_forall_continuous z, by simp only [i2]; rfl⟩)
  · exact ra _ (fun _ => coboundaries_le_cocycles_point) (ev_mono₃ gd fun N k ψ c => (stable_coboundaries_and_cocycles k.1 c).2)
  · have ci : Continuous (Subgroup.inclusion h.2.1) := continuous_subtype_val.subtype_mk _
    refine holdsOffThinSubset_mono (ne O h.2.1 h.1) fun ψ _ c n => iSup₂_le fun ζ z => map_le_iff_le_comap.2 fun d m => ?_
    have cζ : Continuous ζ := continuous_of_continuousAt_one ζ ((continuousAt_const (y := 1)).congr (Filter.mem_of_superset ((h.1.preimage continuous_subtype_val).mem_nhds O.one_mem) fun y m => show 1 = ζ y from (DFunLike.congr_fun z ⟨y.1, m⟩).symm))
    have := comp_mem_cocycles_comp ci (saturation_le_cocycles_of_continuous (ψ := ψ * ζ) (c.mul cζ) m)
    rw [MonoidHom.mul_comp, z, mul_one, ← (K O (h.2.1.trans le) h.1).2.2.2.1 _ (c.comp ci) n] at this
    exact this
  · obtain ⟨h, x, θ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
    have := (boundedRingNoetherianFactorial_holds p U f1).2.1.1
    refine holdsOffThinSubset_mono (Th_and_of_isDomain (th_ne u.2.1) (th_rk h1 h2 h3 u)) fun ψ _ c k => ?_
    beta_reduce
    rw [sz ψ c k.1, k.2, mul_assoc _ U₀.index, mul_comm U₀.index, Subgroup.relIndex_mul_index le]
end ProPGrothendieck.VirtuallySolubleAction
