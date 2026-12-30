import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Specialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
section
variable {U O V : Type} [Group U] [TopologicalSpace U] [Group O] [TopologicalSpace O] [Group V] [TopologicalSpace V]
omit [TopologicalSpace O] in
theorem p2_rk (j : O →* U) (ab : commutator U ≤ j.range) [j.range.FiniteIndex] (ω : Pt p U) (n : ω.comp j ≠ 1) (W : Fa p U) (r : ℕ)
    (h : ∀ ζ : Pt p U, ζ.comp j = 1 → TwistedCoboundaries (ω * ζ) ≤ W (ω * ζ) ∧ W (ω * ζ) ≤ ContinuousTwistedCocycles (ω * ζ) ∧ finrank ℂ_[p] (W (ω * ζ)) = r + 1) :
    finrank ℂ_[p] ↥(TwistedCoboundaries (ω.comp j) ⊔ ⨆ ζ : Pt p U, ⨆ _ : ζ.comp j = 1, (W (ω * ζ)).map (LinearMap.funLeft _ _ j)) = r * j.range.index + 1 := by
  have nm : j.range.Normal := Subgroup.Normal.of_commutator_le _ ab
  let _ : CommGroup (U ⧸ j.range) := {(inferInstance : Group _) with mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 ab).1.1}
  have : NeZero ((Monoid.exponent (U ⧸ j.range) : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let Z := {ζ : Pt p U // ζ.comp j = 1}
  have z (ζ : Z) y : ζ.1 (j y) = 1 := DFunLike.congr_fun ζ.2 y
  have cd : Nat.card Z = j.range.index := by
    refine .trans (Nat.card_congr (Equiv.ofBijective (fun φ : U ⧸ j.range →* ℂ_[p] => (⟨φ.comp (QuotientGroup.mk' _), MonoidHom.ext fun y => ?_⟩ : Z)) ⟨fun a b e => QuotientGroup.monoidHom_ext _ (congrArg Subtype.val e),
      fun ζ => ⟨QuotientGroup.lift _ ζ.1 (by rintro _ ⟨y, rfl⟩; exact z ζ y), rfl⟩⟩).symm) ((Nat.card_congr MonoidHom.toHomUnitsMulEquiv.toEquiv).trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _))
    exact (congrArg φ ((QuotientGroup.eq_one_iff _).2 ⟨y, rfl⟩)).trans φ.map_one
  have : Finite Z := Nat.finite_of_card_ne_zero (cd ▸ Subgroup.FiniteIndex.index_ne_zero)
  have := Fintype.ofFinite Z
  have (ζ : Z) : FiniteDimensional ℂ_[p] (W (ω * ζ.1)) := .of_finrank_eq_succ (h _ ζ.2).2.2
  obtain ⟨y₀, n0⟩ := DFunLike.ne_iff.1 n
  replace n0 : ω (j y₀) - 1 ≠ 0 := sub_ne_zero.2 n0
  let Φ : (∀ ζ : Z, W (ω * ζ.1)) →ₗ[ℂ_[p]] O → ℂ_[p] := ∑ ζ, (LinearMap.funLeft _ _ j ∘ₗ (W _).subtype) ∘ₗ LinearMap.proj ζ
  have Φa c y : Φ c y = ∑ ζ, (c ζ).1 (j y) := by simp [Φ, LinearMap.funLeft_apply]
  let D : (Z → ℂ_[p]) →ₗ[ℂ_[p]] ∀ ζ : Z, W (ω * ζ.1) := LinearMap.pi fun ζ => LinearMap.toSpanSingleton _ _ ⟨_, (h _ ζ.2).1 (subset_span rfl)⟩ ∘ₗ LinearMap.proj ζ
  have Da t ζ q : (D t ζ).1 q = t ζ * (ω q * ζ.1 q - 1) := rfl
  have ΦD t : Φ (D t) = (∑ ζ, t ζ) • fun y => ω.comp j y - 1 := funext fun y => by simp [Φa, Da, z, Finset.sum_mul]
  have bl : TwistedCoboundaries (ω.comp j) ≤ LinearMap.range Φ := (span_singleton_le_iff_mem _ _).2 ⟨D (Pi.single ⟨1, rfl⟩ 1), by simp [ΦD]⟩
  have e1 : (TwistedCoboundaries (ω.comp j) ⊔ ⨆ ζ : Pt p U, ⨆ _ : ζ.comp j = 1, (W (ω * ζ)).map (LinearMap.funLeft _ _ j)) = LinearMap.range Φ := by
    refine le_antisymm (sup_le bl (iSup₂_le fun ζ o => ?_)) (le_sup_of_le_right ?_)
    · rintro _ ⟨c, m, rfl⟩
      exact ⟨Pi.single ⟨ζ, o⟩ ⟨c, m⟩, funext fun y => (Φa _ y).trans ((Finset.sum_eq_single ⟨ζ, o⟩ (fun _ _ e => by simp [e]) (by simp)).trans (by simp [LinearMap.funLeft_apply]))⟩
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.sum_apply]
      exact sum_mem fun ζ _ => mem_iSup_of_mem ζ.1 (mem_iSup_of_mem ζ.2 ⟨_, (c ζ).2, rfl⟩)
  have e2 : LinearMap.ker ((TwistedCoboundaries (ω.comp j)).mkQ ∘ₗ Φ) = LinearMap.range D := by
    refine le_antisymm (fun c m => ?_) (by rintro _ ⟨t, rfl⟩; exact (Quotient.mk_eq_zero _).2 (ΦD t ▸ smul_mem _ _ (subset_span rfl)))
    obtain ⟨t, e⟩ := mem_span_singleton.1 ((Quotient.mk_eq_zero _).1 m)
    have cj (ζ : Z) q y : (c ζ).1 (q * j y * q⁻¹) = ω q * ζ.1 q * (c ζ).1 (j y) - (ω (j y) - 1) * (c ζ).1 q := by simpa [z] using twisted_cocycle_conj (mem_Zc_iff_continuous_cocycle.1 ((h _ ζ.2).2.1 (c ζ).2)).2 q (j y)
    have w q y : ω (q * y * q⁻¹) = ω y := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
    have k q y : ω q * ∑ ζ, ζ.1 q * (c ζ).1 (j y) = (ω (j y) - 1) * (t + ∑ ζ, (c ζ).1 q) := by
      obtain ⟨u, o⟩ := nm.conj_mem _ ⟨y, rfl⟩ q
      have := (congrFun e u).trans (Φa c u)
      simp only [Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply, o, w, cj] at this
      simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
      linear_combination -this
    refine ⟨fun ζ => (c ζ).1 (j y₀) / (ω (j y₀) - 1), funext fun ζ => Subtype.ext (funext fun q => ?_)⟩
    obtain ⟨u, o⟩ := nm.conj_mem _ ⟨y₀, rfl⟩ q
    have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom U ℂ_[p]).comp (Subtype.val : Z → _) Subtype.val_injective) (fun ζ => (c ζ).1 (j u) - (c ζ).1 (j y₀)) (funext fun s =>
      mul_left_cancel₀ ((Group.isUnit s).map ω).ne_zero (by
        have := k s u
        rw [o, w, ← o, ← k s y₀] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, mul_comm (_ - _), mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, mul_zero]
        exact sub_eq_zero.2 this)) ζ
    rw [o, cj] at this
    rw [Da, div_mul_eq_mul_div, div_eq_iff n0]
    linear_combination this
  have a1 := finrank_range_add_finrank_ker_eq ((TwistedCoboundaries (ω.comp j)).mkQ ∘ₗ Φ)
  have a2 := finrank_map_add_finrank_inf_ker₂ (LinearMap.range Φ) (TwistedCoboundaries (ω.comp j)).mkQ
  rw [e2, LinearMap.finrank_range_of_inj (f := D) fun s t e => funext fun ζ => mul_right_cancel₀ n0 (by simpa only [Da, z, mul_one] using congrArg (fun c => (c ζ).1 (j y₀)) e), LinearMap.range_comp,
    finrank_fintype_fun_eq_card, finrank_pi_fintype, Finset.sum_congr rfl fun (ζ : Z) _ => (h _ ζ.2).2.2, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, cd, smul_eq_mul] at a1
  rw [ker_mkQ, inf_eq_right.2 bl, show finrank ℂ_[p] (TwistedCoboundaries (ω.comp j)) = 1 from finrank_span_singleton fun e => n0 (congrFun e y₀)] at a2
  rw [e1]
  linarith
def p2B (ω : Pt p V → Pt p U) : Prop := (∀ Ψ : Pt p V, Continuous Ψ → Continuous (ω Ψ)) ∧ ∀ φ ∈ BoundedCharacterFunctions p U, φ ∘ ω ∈ BoundedCharacterFunctions p V
theorem p2_b [IsTopologicalGroup V] [CompactSpace U] (v : HasFreeFiniteRankHomology p V) (j : U → V) {ω : Pt p V → Pt p U} {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p U) (c : Continuous j) (e : ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y) : p2B ω :=
  ⟨fun Ψ d => ((d.comp c).mul (IsLocallyConstant.continuous z)).congr fun y => (e Ψ y).symm, (boundedRingNoetherianFactorial_holds p V v).2.2.2.2.2 U j ω ζ z c e⟩
theorem holdsOffThinSubset_pullback {ω : Pt p V → Pt p U} (b : p2B ω) {S : Set (Pt p V)} {R} (h : HoldsOffThinSet R) (s : ∀ θ : Pt p U, Continuous θ → ∃ Ψ ∈ S, Continuous Ψ ∧ ω Ψ = θ) : HoldsOffThinSubset S fun Ψ => R (ω Ψ) := by
  obtain ⟨φ, m, ⟨θ, -, c, n⟩, k⟩ := h
  obtain ⟨Ψ, a, d, rfl⟩ := s θ c
  exact ⟨_, b.2 φ m, ⟨Ψ, a, d, n⟩, fun Φ _ c o => k _ trivial (b.1 Φ c) o⟩
theorem isBoundedStableFamily_pullback_of_sat_eq {ω : Pt p V → Pt p U} (b : p2B ω) {M : Fa p U} {N} (e : sat M = M) (s : ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ)) : IsBoundedStableFamily N ω fun Ψ => M (ω Ψ) := by
  refine ⟨(· ∘ ω) '' {s | (∀ y, (s · y) ∈ BoundedCharacterFunctions p U) ∧ (∀ χ : Pt p U, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ) ∧ HoldsOffThinSet fun χ => s χ ∈ M χ}, by rintro _ ⟨t, a, rfl⟩ y; exact b.2 _ (a.1 y), fun Ψ c => ⟨?_, s _ (b.1 Ψ c)⟩⟩
  rw [Set.image_image]
  refine (congrFun e _).symm.trans ?_
  unfold sat
  congr 2
  exact Set.ext fun _ => ⟨fun ⟨t, a, b, c, d⟩ => ⟨t, ⟨a, b, c⟩, d.symm⟩, fun ⟨t, a, d⟩ => ⟨t, a.1, a.2.1, a.2.2, d.symm⟩⟩
theorem holdsOffThinSubset_divisor_or_contains_image [IsTopologicalGroup V] [IsDomain (Br p U)] (v : HasFreeFiniteRankHomology p V) {π : Pt p U → Pt p V} (b : p2B π) {R} (h : HoldsOffThinSet R) : HoldsOffThinSet fun χ => ∀ S, IsPrimeDivisorOfDisc S → π χ ∈ S → HoldsOffThinSubset S R ∨ ∀ θ : Pt p U, Continuous θ → π θ ∈ S := by
  obtain ⟨-, ⟨_, _⟩, gp, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p V v
  obtain ⟨a, a0, h⟩ := Th_iff_exists_ne_zero_function.1 h
  obtain ⟨F, f1, f2⟩ := UniqueFactorizationMonoid.exists_prime_factors a a0
  refine holdsOffThinSubset_mono (holdsOffThinSet_forall_finite F.finite_toSet (R := fun q χ => ∀ c, vl ⟨π χ, c⟩ q = 0 → ∀ (θ : Pt p U) c, Continuous θ → vl ⟨π θ, c⟩ q = 0) fun q _ => ?_) fun χ _ c k S s m => ?_
  · by_cases o : ∀ (θ : Pt p U) c, Continuous θ → vl ⟨π θ, c⟩ q = 0
    · exact Th_of_forall_continuous fun _ _ _ _ => o
    push Not at o
    obtain ⟨θ, c, d, n⟩ := o
    obtain ⟨φ, m, e⟩ := exists_boundedFunction_eq_value q
    exact ⟨_, b.2 φ m, ⟨θ, trivial, d, (e ⟨_, c⟩).trans_ne n⟩, fun χ _ _ n c o => absurd ((e ⟨_, c⟩).trans o) n⟩
  obtain ⟨f, q, rfl⟩ := (pd S).1 s
  obtain ⟨⟨_, c'⟩, m, rfl⟩ := m
  by_cases d : f ∣ a
  · obtain ⟨g, g1, g2⟩ := q.exists_mem_multiset_dvd (d.trans f2.symm.dvd)
    exact .inr fun θ t => ⟨⟨_, b.1 θ t⟩, Ideal.mem_of_dvd (RingHom.ker (vl _)) (q.associated_of_dvd (f1 g g1) g2).symm.dvd (k g g1 c' (Ideal.mem_of_dvd (RingHom.ker (vl _)) g2 m) θ _ t), rfl⟩
  obtain ⟨Ψ, e⟩ := gp _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
  exact .inl (Ti_iff_exists_nonvanishing_function.2 ⟨a, ⟨Ψ, ⟨Ψ, e.ge (Ideal.mem_span_singleton_self f), rfl⟩, fun o => d (Ideal.mem_span_singleton.1 (e.le o))⟩, fun Φ _ => h Φ⟩)
end
section
variable (p) {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q))
def holdsForDeepDerived (R : Subgroup (MulAut Q) → Prop) : Prop := ∃ O d, IsOpenCharacteristicSubgroup O ∧ ∀ O' ≤ O, ∀ d' ≥ d, IsOpenCharacteristicSubgroup O' → R (dr (HomologyTrivialStabilizer p G O') d')
variable {p G} {R R' : Subgroup (MulAut Q) → Prop}
theorem p2_and (h : holdsForDeepDerived p G R) (h' : holdsForDeepDerived p G R') : holdsForDeepDerived p G fun N => R N ∧ R' N :=
  let ⟨O, d, a, b⟩ := h
  let ⟨O', d', a', b'⟩ := h'
  ⟨O ⊓ O', max d d', cr_inf₂ a a', fun W l e m c => ⟨b W (l.trans inf_le_left) e (le_of_max_le_left m) c, b' W (l.trans inf_le_right) e (le_of_max_le_right m) c⟩⟩
theorem p2_e {U : Subgroup Q} {R} (h : HoldsForDeepGroups p G U R) : holdsForDeepDerived p G fun K => R (rs K U) ∧ R (rs ⁅K, K⁆ U) := h.imp fun _ a => a.imp fun _ b => ⟨b.1, fun W l e m c => ⟨b.2 W l e m c, dr_succ (K := HomologyTrivialStabilizer p G W) e ▸ b.2 W l _ (Nat.le_succ_of_le m) c⟩⟩
theorem p2_v {U : Subgroup Q} {R'} (h : holdsForDeepDerived p G R) (k : ∀ K, R K → R' (rs ⁅K, K⁆ U)) : HoldsForDeepGroups p G U R' := let ⟨O, d, a, b⟩ := h
  ⟨O, d + 1, a, fun W l e m c => by obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt m; exact dr_succ (K := HomologyTrivialStabilizer p G W) _ ▸ k _ (b W l _ (Nat.le_add_right ..) c)⟩
theorem p2_tt [IsTopologicalGroup Q] {O U U₀ : Subgroup Q} (o : IsOpen (U : Set Q)) (h : O ≤ U) (l : U ≤ U₀) {C : Fa p O} (t : HoldsForSimpleQuotients G U₀ C) : HoldsForSimpleQuotients G U C := ev_mono₃ t fun N a => holdsOffThinSubset_mono a fun ψ _ _ b S c => by
  obtain ⟨f, g, f1, g1, k⟩ := b S c
  obtain ⟨f', f2, f3⟩ := exists_extension_of_additive_on_open o (fun y : U => f y) (f1.1.comp continuous_subtype_val) fun s t => f1.2.2 _ (l s.2) _ (l t.2)
  obtain ⟨g', g2, g3⟩ := exists_extension_of_additive_on_open o (fun y : U => g y) (g1.1.comp continuous_subtype_val) fun s t => g1.2.2 _ (l s.2) _ (l t.2)
  refine ⟨f', g', f2, g2, fun u v w => k u v ?_⟩
  convert w using 1
  exact funext fun y => congrArg₂ (u * · + v * ·) (f3 ⟨y, h y.2⟩).symm (g3 ⟨y, h y.2⟩).symm
variable {O U : Subgroup Q} (N : Set (O → O)) (h : O ≤ U) (A : Fa p U) (C' C D : Fa p O) (Ψ : Pt p (U × O))
abbrev pullbackSplitting : Prop := HasInvariantPrimitives N ((Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h)) (Ψ.comp (.inr _ _)) ((A (Ψ.comp (.inl _ _))).map (LinearMap.funLeft _ _ (Subgroup.inclusion h))) (C' (Ψ.comp (.inr _ _))) (C (Ψ.comp (.inr _ _)))
  (D ((Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h) * Ψ.comp (.inr _ _)))
abbrev pullbackSplittingUnique : Prop := HasUniqueSplitting N ((Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h)) (Ψ.comp (.inr _ _)) ((A (Ψ.comp (.inl _ _))).map (LinearMap.funLeft _ _ (Subgroup.inclusion h))) (C' (Ψ.comp (.inr _ _))) (C (Ψ.comp (.inr _ _)))
  (D ((Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h) * Ψ.comp (.inr _ _)))
theorem p2_ci : Continuous (Subgroup.inclusion h) := continuous_subtype_val.subtype_mk _
theorem p2_st {L} (l : L ≤ HomologyTrivialStabilizer p G U) {ω : Pt p U} {A} (s : IsStableCocycleSubmodule (rs L U) ω A) : IsStableCocycleSubmodule (rs L O) (ω.comp (Subgroup.inclusion h)) (A.map (LinearMap.funLeft _ _ (Subgroup.inclusion h))) := by
  refine ⟨(span_singleton_le_iff_mem _ _).2 ⟨_, s.1 (subset_span rfl), rfl⟩, ?_, ?_⟩
  · rintro _ ⟨c, m, rfl⟩
    exact mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 (s.2.1 m)).1.comp (p2_ci h), fun u v => (mem_Zc_iff_continuous_cocycle.1 (s.2.1 m)).2 (Subgroup.inclusion h u) (Subgroup.inclusion h v)⟩
  rintro k ⟨k₀, m, e⟩ _ ⟨c, n, rfl⟩
  exact ⟨_, s.2.2 (fun y => ⟨k₀ y, ((mem_nn_iff.1 (l m)).2.1 y).2 y.2⟩) ⟨k₀, m, fun _ => rfl⟩ c n, funext fun y => congrArg c (Subtype.ext (e y).symm)⟩
end
theorem p2_main (bf : BoundedFunctionRingProperties) (yk : YK') (pe : RisingFamiliesPersist) (ru : RU') : P2 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op M m pm
  have kf := kf_holds p Q g a b G₀ h1 h2 h3 h4 h5
  have uv := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5
  have ks := saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G₀ h1 h2 h3 h4 h5
  have ke := deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace yk := yk p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace ru := ru p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace pe := ((pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 M).2 m pm).2 U le
  generalize κ.range = G at *
  have dm {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (v : HasFreeFiniteRankHomology p V) : IsDomain (Br p V) := (boundedRingNoetherianFactorial_holds p V v).2.1.fst
  have gp {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (v : HasFreeFiniteRankHomology p V) : (∀ R : Pt p V → Prop, HoldsOffThinSet R → HoldsAtGeneralFiniteOrderPoints R) ∧ ∀ S : Set (Pt p V), IsPrimeDivisorOfDisc S ∨ S = Set.univ → ∃ Ψ, IsGenericPointOf S Ψ := by
    obtain ⟨_, _, f3, n, x, χ, f4, f5, f6⟩ := v
    obtain ⟨-, b1, b2, b3, -⟩ := bf p V _ x χ f3 f4 f5 f6
    exact ⟨b1, fun S s => s.elim (b3 S) (· ▸ b2)⟩
  have fi {O W : Subgroup Q} (h : O ≤ W) (o : IsOpen (O : Set Q)) (o' : IsOpen (W : Set Q)) : IsOpen ((Subgroup.inclusion h).range : Set W) ∧ (Subgroup.inclusion h).range.FiniteIndex := by
    have := (kf W W o' o').1.1
    have k : IsOpen ((Subgroup.inclusion h).range : Set W) := Subgroup.inclusion_range h ▸ o.preimage continuous_subtype_val
    exact ⟨k, @Subgroup.finiteIndex_of_finite_quotient _ _ _ (Subgroup.quotient_finite_of_isOpen _ k)⟩
  have ne {O W : Subgroup Q} (h : O ≤ W) (o : IsOpen (O : Set Q)) (o' : IsOpen (W : Set Q)) : HoldsOffThinSet fun θ : Pt p W => θ.comp (Subgroup.inclusion h) ≠ 1 := by
    obtain ⟨k, x, χ, u⟩ := uv W o'
    have p1 := (Fact.out : p.Prime).one_lt
    obtain ⟨e, d, he, -⟩ := exists_continuous_eval_hasSum (p := p) (I := Fin k ⊕ Fin k) (fun _ => p) fun _ => MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast p1))
    obtain ⟨n, n0, -, y, q⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (fi h o o').2.index_ne_zero (x (.inl ⟨0, by have := u.2.1.1; omega⟩))
    refine ⟨_, sub_mem (character_apply_mem_boundedFunctions (Subgroup.inclusion h y)) (character_apply_mem_boundedFunctions 1), ⟨e.toMonoidHom.comp χ, trivial, d.comp u.2.2.1, sub_ne_zero.2 ?_⟩, fun θ _ _ n o => n (sub_eq_zero.2 ((DFunLike.congr_fun o y).trans θ.map_one.symm))⟩
    simp only [q, map_pow, map_one]
    change e (χ _) ^ n ≠ 1
    rw [u.2.2.2, map_add, map_one, he]
    exact_mod_cast (one_lt_pow₀ (by omega) n0.ne').ne'
  have kE {W} (l : W ≤ U₀) (o : IsOpen (W : Set Q)) : holdsForDeepDerived p G (· ≤ HomologyTrivialStabilizer p G W) := let ⟨N, l', c⟩ := exists_characteristic_le_of_isProPSurfaceGroup h2 h3 W o; ⟨N, 0, c, fun W' k e _ c' => (dr_le_self e).trans ((ke W l o).2 W' (k.trans l') c').1⟩
  have t0 {W} (l : W ≤ U₀) (o : IsOpen (W : Set Q)) : HoldsOffThinSet fun ω => ω ≠ 1 ∧ finrank ℂ_[p] (M W ω) = m * W.relIndex U₀ + 1 := have := dm (kf W W o o).1; Th_and_of_isDomain (ne le_rfl o o) (pm.2 W l o)
  obtain ⟨φ, φ1, φ2, φ3⟩ := t0 le op
  obtain ⟨S, s1, s2⟩ := (gp (kf U U op op).1).1 (φ · ≠ 0) ⟨φ, φ1, φ2, fun _ _ _ => id⟩
  refine ⟨S, s1, fun ψ₀ z z1 z2 O h C' C D o1 r1 r2 r3 lc t1 t2 sg => ?_⟩
  have n₀ := s2 ψ₀ z z1 z2
  have c₀ := IsLocallyConstant.continuous z
  obtain ⟨oO, hU, ab⟩ := id h
  have lO := hU.trans le
  have vO := (kf O O oO oO).1
  have := vO.1
  have := dm vO
  have rk {C : Fa p O} (r : IsRationalStableFamily G C) : ∃ n, HoldsOffThinSet fun ψ => finrank ℂ_[p] (C ψ) = n := by
    obtain ⟨W, -, -, -, -, f⟩ := (ks O (uc p O) C oO (fun _ _ => rfl) fun _ _ => r.1 ▸ le_sup_left).2.1
    exact ⟨_, r.1 ▸ (f _ fun _ => .rfl).1⟩
  obtain ⟨n₁, k₁⟩ := rk r1
  obtain ⟨n₂, k₂⟩ := rk r2
  obtain ⟨n₃, k₃⟩ := rk r3
  obtain ⟨T, hT, eT⟩ : ∃ T, HoldsOffThinSet T ∧ ∀ θ, T θ → θ ≠ 1 ∧ finrank ℂ_[p] (C' θ) = n₁ ∧ finrank ℂ_[p] (C θ) = n₂ ∧ finrank ℂ_[p] (D θ) = n₃ := ⟨_, Th_and_of_isDomain (ne le_rfl oO oO) (Th_and_of_isDomain k₁ (Th_and_of_isDomain k₂ k₃)), fun _ => id⟩
  have rU := (pm.1.2 U le op).1
  have rO := (pm.1.2 O lO oO).1
  refine p2_v (p2_and (p2_and (kE le op) (kE lO oO)) (p2_and (p2_and (p2_e rU.2) (p2_e rO.2)) (p2_and (p2_and (p2_e r1.2) (p2_and (p2_e r2.2) (p2_e r3.2)))
    (p2_and (p2_e sg) (p2_e (ru U le op O hU oO C' C D r1 r2 r3 lc (p2_tt op hU le t1) (p2_tt op hU le t2))))))) fun K ⟨⟨kU, kO⟩, ⟨sU, sO⟩, ⟨⟨a1, _⟩, ⟨a2, _⟩, a3, _⟩, ⟨_, sg⟩, _, ru⟩ => ?_
  have o₁ {V : Type} [Group V] [TopologicalSpace V] : (1 : Pt p V) ∈ FiniteOrderCharacters₂ p V := IsLocallyConstant.const 1
  have cc {W : Subgroup Q} {ω : Pt p W} {θ : Pt p O} (c : Continuous ω) (d : Continuous θ) : Continuous (ω.coprod θ) := (c.comp continuous_fst).mul (d.comp continuous_snd)
  have b1 {W : Subgroup Q} (o : IsOpen (W : Set Q)) {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p W) : p2B fun Ψ : Pt p (W × O) => Ψ.comp (.inl _ _) * ζ := have := (kf W W o o).1.1; p2_b (kf W O o oO).2.1 (·, 1) z (.prodMk_left 1) fun _ _ => rfl
  have b0 {W : Subgroup Q} (o : IsOpen (W : Set Q)) : p2B fun Ψ : Pt p (W × O) => Ψ.comp (.inl _ _) := by simpa only [mul_one] using b1 o o₁
  have b2 {W : Subgroup Q} (o : IsOpen (W : Set Q)) : p2B fun Ψ : Pt p (W × O) => Ψ.comp (.inr _ _) := p2_b (kf W O o oO).2.1 (1, ·) o₁ (.prodMk_right 1) fun _ _ => (mul_one _).symm
  have b3 {W : Subgroup Q} (o : IsOpen (W : Set Q)) (h : O ≤ W) : p2B fun Ψ : Pt p (W × O) => (Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h) * Ψ.comp (.inr _ _) :=
    p2_b (kf W O o oO).2.1 (fun y => (Subgroup.inclusion h y, y)) o₁ ((p2_ci h).prodMk continuous_id) fun Ψ y => (Ψ.map_mul _ _).symm.trans (by simp)
  have gF {W : Subgroup Q} (o : IsOpen (W : Set Q)) (h : O ≤ W) {S : Set (Pt p (W × O))} {ω : Pt p W} (c : Continuous ω) (e : ω.comp (Subgroup.inclusion h) = 1) (f : ∀ θ : Pt p O, Continuous θ → ω.coprod θ ∈ S) :
      HoldsOffThinSubset S (fun Ψ => T (Ψ.comp (.inr _ _))) ∧ HoldsOffThinSubset S fun Ψ => T ((Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h) * Ψ.comp (.inr _ _)) :=
    ⟨holdsOffThinSubset_pullback (b2 o) hT fun θ d => ⟨_, f θ d, cc c d, ω.coprod_comp_inr θ⟩, holdsOffThinSubset_pullback (b3 o h) hT fun θ d => ⟨_, f θ d, cc c d, by rw [ω.coprod_comp_inr, ω.coprod_comp_inl, e, one_mul]⟩⟩
  have g1 {W : Subgroup Q} (o : IsOpen (W : Set Q)) {R} (t : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ : Pt p (W × O) => R (Ψ.comp (.inl _ _)) := holdsOffThinSubset_pullback (b0 o) t fun θ d => ⟨_, trivial, cc d continuous_const, θ.coprod_comp_inl 1⟩
  have key {W : Subgroup Q} (l : W ≤ U₀) (o : IsOpen (W : Set Q)) (h : O ≤ W) (k : K ≤ HomologyTrivialStabilizer p G W) (s : ∀ ψ : Pt p W, Continuous ψ → IsStableCocycleSubmodule (rs K W) ψ (M W ψ)) : (HoldsOffThinSet (pullbackSplitting (rs ⁅K, K⁆ O) h (M W) C' C D) ∨ HoldsOffThinSet fun Ψ => ¬ pullbackSplitting (rs ⁅K, K⁆ O) h (M W) C' C D Ψ) ∧
      ∀ Ψ : Pt p (W × O), Continuous Ψ → (Ψ.comp (.inl _ _) ≠ 1 ∧ finrank ℂ_[p] (M W (Ψ.comp (.inl _ _))) = m * W.relIndex U₀ + 1) → T (Ψ.comp (.inr _ _)) → T ((Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h) * Ψ.comp (.inr _ _)) →
        (pullbackSplittingUnique (rs ⁅K, K⁆ O) h (M W) C' C D Ψ → ∀ S, Ψ ∈ S → HoldsOffThinSubset S (pullbackSplittingUnique (rs ⁅K, K⁆ O) h (M W) C' C D)) ∧ (HoldsOffThinSet (pullbackSplitting (rs ⁅K, K⁆ O) h (M W) C' C D) → (∀ S, IsPrimeDivisorOfDisc S → Ψ ∈ S → HoldsOffThinSubset S (pullbackSplittingUnique (rs ⁅K, K⁆ O) h (M W) C' C D)) → pullbackSplitting (rs ⁅K, K⁆ O) h (M W) C' C D Ψ) := by
    have := dm (kf W O o oO).2.1
    have gf := gF o h (S := Set.univ) (ω := 1) continuous_const rfl fun _ _ => trivial
    have y := yk O lO oO W W O h le_rfl le_rfl K (·.comp (.inl _ _)) (fun Ψ => (Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h)) (·.comp (.inr _ _)) (fun Ψ => M W (Ψ.comp (.inl _ _))) _ (fun Ψ => C' (Ψ.comp (.inr _ _))) (fun Ψ => C (Ψ.comp (.inr _ _)))
      (fun Ψ => D ((Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h) * Ψ.comp (.inr _ _))) ![m * W.relIndex U₀ + 1, n₁, n₂, n₃] _ _ _ (le_inf kO k) (fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, .rfl, .rfl, .rfl⟩)
      (isBoundedStableFamily_pullback_of_sat_eq (b0 o) (pm.1.2 W l o).1.1 s) (isBoundedStableFamily_pullback_of_sat_eq (b2 o) r1.1 a1) (isBoundedStableFamily_pullback_of_sat_eq (b2 o) r2.1 a2) (isBoundedStableFamily_pullback_of_sat_eq (b3 o h) r3.1 a3) (fun _ => lc _) (holdsOffThinSubset_mono (Th_and_of_isDomain (g1 o (t0 l o)) (Th_and_of_isDomain gf.1 gf.2)) fun Ψ _ _ ⟨u, v, w⟩ =>
        ⟨u.1, (eT _ v).1, (eT _ w).1, u.2, fun i => by fin_cases i; exacts [(eT _ v).2.1, (eT _ v).2.2.1, (eT _ w).2.2.2]⟩)
    refine ⟨y.1, fun Ψ c u v w => (y.2 Ψ c ⟨u.1, (eT _ v).1, (eT _ w).1, u.2, fun i => by fin_cases i; exacts [(eT _ v).2.1, (eT _ v).2.2.1, (eT _ w).2.2.2]⟩).imp_left fun q t S m => ?_⟩
    obtain ⟨φ, f1, f2, f3⟩ := q t
    exact ⟨φ, f1, ⟨Ψ, m, c, f2⟩, fun Φ _ => f3 Φ⟩
  have kK : ⁅K, K⁆ ≤ HomologyTrivialStabilizer p G U := (Subgroup.commutator_le.2 fun a m b n => mul_mem (mul_mem (mul_mem m n) (inv_mem m)) (inv_mem n)).trans kU
  obtain ⟨y1, y2⟩ := key le op hU kU sU.1
  have e₀ {θ : Pt p O} : ((ψ₀.coprod θ).comp (.inl _ _)).comp (Subgroup.inclusion hU) = 1 := by rwa [ψ₀.coprod_comp_inl]
  have uS S (s : IsPrimeDivisorOfDisc S ∨ S = Set.univ) (f : ∀ θ : Pt p O, Continuous θ → ψ₀.coprod θ ∈ S) : HoldsOffThinSubset S (pullbackSplittingUnique (rs ⁅K, K⁆ O) hU (M U) C' C D) := by
    obtain ⟨Ψ, q⟩ := (gp (kf U O op oO).2.1).2 S s
    have gf := gF op hU c₀ o1 f
    have c := (b0 op).1 Ψ q.2.1
    exact (y2 Ψ q.2.1 (φ3 _ trivial c (q.2.2 (fun Ψ => φ (Ψ.comp (.inl _ _)) ≠ 0) ⟨_, (b0 op).2 φ φ1, ⟨_, f 1 continuous_const, cc c₀ continuous_const, (congrArg φ (ψ₀.coprod_comp_inl 1)).trans_ne n₀⟩, fun _ _ _ => id⟩))
      (q.2.2 _ gf.1) (q.2.2 _ gf.2)).1 (ru S Ψ s q ⟨ψ₀, e₀, f⟩ _ (p2_st hU kK (sU.2 _ c))) S q.1
  have ts : HoldsOffThinSet (pullbackSplitting (rs ⁅K, K⁆ O) hU (M U) C' C D) := y1.resolve_right fun t => by
    obtain ⟨Ψ, q⟩ := (gp (kf U O op oO).2.1).2 _ (.inr rfl)
    refine q.2.2 _ t ?_
    have gf := gF op hU (S := Set.univ) c₀ o1 fun _ _ => trivial
    have c := (b0 op).1 Ψ q.2.1
    have c' : Continuous ((Ψ.comp (.inl _ _)).comp (Subgroup.inclusion hU)) := c.comp (p2_ci hU)
    have e := q.2.2 _ (g1 op (pe O h).2)
    have n := q.2.2 _ (g1 op (ne hU oO op))
    have u := ru _ Ψ (.inr rfl) q ⟨ψ₀, e₀, fun _ _ => trivial⟩ _ (sO.2 _ c')
    have := (fi hU oO op).2
    have r := p2_rk (Subgroup.inclusion hU) (by
      rw [Subgroup.inclusion_range, commutator_def]
      exact Subgroup.commutator_le.2 fun a _ b _ => ab (Subgroup.commutator_mem_commutator a.2 b.2)) (Ψ.comp (.inl _ _)) n (M U) (m * U.relIndex U₀) fun ζ o => by
        have z : ζ ∈ FiniteOrderCharacters₂ p U := mem_finiteOrderCharacters_of_isOpen_le_ker (fi hU oO op).1 (by rintro _ ⟨y, rfl⟩; exact DFunLike.congr_fun o y)
        have s := sU.1 _ ((b1 op z).1 Ψ q.2.1)
        exact ⟨s.1, s.2.1, q.2.2 _ (holdsOffThinSubset_pullback (b1 op z) (pm.2 U le op) fun θ d => ⟨_, trivial, cc (ω := θ * invCharacter ζ) (θ := 1) (d.mul (continuous_invCharacter (IsLocallyConstant.continuous z))) continuous_const, by
          rw [MonoidHom.coprod_comp_inl, mul_assoc, invCharacter_mul_self, mul_one]⟩)⟩
    rw [Subgroup.inclusion_range, mul_assoc, mul_comm (U.relIndex U₀), ← Subgroup.relIndex, Subgroup.relIndex_mul_relIndex _ _ _ hU le] at r
    obtain ⟨Φ, i1, i2, d⟩ : ∃ Φ : Pt p (O × O), Φ.comp (.inl _ _) = (Ψ.comp (.inl _ _)).comp (Subgroup.inclusion hU) ∧ Φ.comp (.inr _ _) = Ψ.comp (.inr _ _) ∧ Continuous Φ :=
      ⟨_, MonoidHom.coprod_comp_inl _ _, MonoidHom.coprod_comp_inr _ _, cc c' ((b2 op).1 Ψ q.2.1)⟩
    have y := (key lO oO le_rfl kO sO.1).2 Φ d
    dsimp only [pullbackSplitting, pullbackSplittingUnique] at y
    rw [i1, i2] at y
    simp only [ show ∀ A : Submodule ℂ_[p] (O → ℂ_[p]), A.map (LinearMap.funLeft _ _ (Subgroup.inclusion le_rfl)) = A from map_id] at y
    replace y := y ⟨n, e ▸ r⟩ (q.2.2 _ gf.1) (q.2.2 _ gf.2)
    obtain ⟨F, f⟩ := y.2 (holdsOffThinSubset_mono sg fun Φ _ _ k => (congrArg (HasInvariantPrimitives _ _ _ · _ _ _) (map_id _)).mpr (k _ _ rfl rfl)) fun S _ => y.1 u S
    exact ⟨F, fun v m => f v (e ▸ mem_sup_right (mem_iSup_of_mem 1 (mem_iSup_of_mem rfl (by rwa [mul_one]))))⟩
  have := (kf U O op oO).1.1
  refine holdsOffThinSubset_mono (Th_and_of_isDomain hT (holdsOffThinSubset_divisor_or_contains_image (kf U O op oO).2.1 (π := ψ₀.coprod) (p2_b (ζ := ψ₀.comp (.fst _ _)) vO Prod.snd (IsLocallyConstant.comp_continuous (g := ψ₀) z continuous_fst) continuous_snd fun _ _ => mul_comm _ _) (uS _ (.inr rfl) fun _ _ => trivial)))
    fun χ _ c ⟨t, k⟩ => ?_
  have := (y2 _ (cc c₀ c) (by rw [ψ₀.coprod_comp_inl]; exact φ3 _ trivial c₀ n₀) (by rwa [ψ₀.coprod_comp_inr]) (by rwa [e₀, one_mul, ψ₀.coprod_comp_inr])).2 ts fun S s m => (k S s m).elim id (uS S (.inl s))
  rwa [pullbackSplitting, e₀, one_mul, ψ₀.coprod_comp_inr, ψ₀.coprod_comp_inl] at this
theorem p2_of (bf : BoundedFunctionRingProperties) (_ : SpansStabiliseUniformly) (_ : CommonConstituentsAreRare) (yk : YK') (pe : RisingFamiliesPersist) (ru : RU') : P2 := p2_main bf yk pe ru
end ProPGrothendieck.VirtuallySolubleAction
