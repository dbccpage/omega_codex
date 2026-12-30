import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.InclusionAtPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Specialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule TensorProduct Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem r2_of_isOpen_le {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U₀ O : Subgroup Q} (le : O ≤ U₀) (o : IsOpen (O : Set Q)) {N} {ψ : Pt p O} {S' S} (r : R2' U₀ N ψ S' S) : R2' O N ψ S' S := by
  have k : ∀ l : Q → ℂ_[p], SurfaceGroupOuterActions.C.IsZeroExtendedHom U₀ l → SurfaceGroupOuterActions.C.IsZeroExtendedHom O (Set.indicator O l) := fun l a => ⟨IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen o, o⟩ a.1, fun y n => Set.indicator_of_notMem n _, fun y m z n => by
    rw [Set.indicator_of_mem (mul_mem m n), Set.indicator_of_mem m, Set.indicator_of_mem n, a.2.2 y (le m) z (le n)]⟩
  obtain ⟨l, m, a, b, c⟩ := r
  refine ⟨_, _, k l a, k m b, fun s t d => c s t ?_⟩
  convert d using 1
  exact funext fun y => by simp
set_option maxHeartbeats 300000 in
theorem yi_of_ru (ru : RU') : StableFamilyInclusion := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ sf cj hG E _ _ _ _ κ cκ sm U₀ c1 cr U le op I I' rI rI' tt sg
  have uv := universalStatement_holds p Q g a b G₀ p2 hQ sf cj hG
  obtain ⟨h, x, χ, u⟩ := uv U op
  obtain ⟨fU, fV, -⟩ := kf_holds p Q g a b G₀ p2 hQ sf cj hG U U op op
  obtain ⟨nV, ⟨dV, uV⟩, gV, -, pV, bV⟩ := boundedRingNoetherianFactorial_holds p _ fV
  obtain ⟨-, ⟨dU, -⟩, gU, -, -, bU⟩ := boundedRingNoetherianFactorial_holds p _ fU
  have := fU.1
  have o1 : ∀ {W : Type} [Group W] [TopologicalSpace W], (1 : Pt p W) ∈ FiniteOrderCharacters₂ p W := IsLocallyConstant.const 1
  have ks := fun M => saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G₀ p2 hQ sf cj hG U (uc p U) M op fun _ _ => rfl
  have eZ : HoldsForDeepGroups p κ.range U fun N => ∀ Φ : ContinuousCharacterPoint p U, IsStableCocycleSubmodule N Φ.1 (ContinuousTwistedCocycles Φ.1) ∧ IsStableCocycleSubmodule N Φ.1 (TwistedCoboundaries Φ.1) := by
    obtain ⟨_, _, _, u'⟩ := uv ⊤ isOpen_univ
    obtain ⟨O, lo, co⟩ := exists_le_cr_of_ub (ub_of_uv hQ u') op
    refine ⟨O, 0, co, fun O' l d _ c Φ => ?_⟩
    obtain ⟨k1, -, k2⟩ := (deepGroupProperties_holds p Q g a b G₀ p2 hQ sf cj hG E κ cκ sm U₀ c1 cr U le op).2 O' (l.trans lo) c
    obtain ⟨r, e, k⟩ := k2 _ ((dr_le_self d).trans k1)
    rw [e]
    refine ⟨⟨coboundaries_le_cocycles_val Φ, le_rfl, ?_⟩, le_rfl, coboundaries_le_cocycles_val Φ, ?_⟩ <;> rintro _ ⟨t, rfl⟩ c m
    · exact mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp (k t).1, fun y z => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2, (k t).2.2 _ Φ.2]⟩
    obtain ⟨s, rfl⟩ := mem_span_singleton.1 m
    exact Set.mem_of_eq_of_mem (funext fun y => by simp [(k t).2.2 _ Φ.2]) m
  have kB := ks (fun ψ => TwistedCoboundaries ψ) fun _ _ => le_rfl
  have tB := kB.2.2.1 ⊥ bot_le fun Ψ => by simp
  have eU := ru p Q g a b G₀ p2 hQ sf cj hG E κ cκ sm U₀ c1 cr U le op U le_rfl op (sat fun ψ => TwistedCoboundaries ψ) I I' ⟨kB.1, ev_mono₃ eZ fun N z ψ c => ⟨le_sup_left, sup_le (coboundaries_le_cocycles_val ⟨ψ, c⟩) (span_le.2 (by
      rintro _ ⟨s, -, s2, -, rfl⟩; exact s2 ψ c)), fun k n _ m => (sup_le (fun d o => mem_sup_left ((z ⟨ψ, c⟩).2.2.2 k n d o)) (span_le.2 (by
      rintro _ ⟨s, s1, s2, s3, rfl⟩
      exact mem_sup_right (subset_span ⟨fun χ => s χ ∘ k, fun y => s1 (k y), fun χ o => (z ⟨χ, o⟩).1.2.2 k n _ (s2 χ o), holdsOffThinSubset_mono s3 fun χ _ o => (z ⟨χ, o⟩).2.2.2 k n _, rfl⟩))) :
        sat (fun ψ => TwistedCoboundaries ψ) ψ ≤ comap (LinearMap.funLeft _ _ k) (sat (fun ψ => TwistedCoboundaries ψ) ψ)) m⟩⟩ rI rI'
    (fun ψ => (sup_le_sup_left (span_mono (by
      rintro _ ⟨s, s1, s2, s3, s4⟩; exact ⟨s, s1, s2, holdsOffThinSubset_mono s3 fun χ _ _ o => (congrFun rI.1 χ).le (mem_sup_left o), s4⟩)) _ : sat (fun ψ => TwistedCoboundaries ψ) ψ ≤ sat I ψ).trans (congrFun rI.1 ψ).le)
    (ev_mono₃ eZ fun N _ => holdsOffThinSubset_mono tB fun ψ _ _ e S' c => absurd (e.le.trans c.1.1) c.2.2.1.not_ge) (ev_mono₃ tt fun N t => holdsOffThinSubset_mono t fun ψ _ _ e S' c => r2_of_isOpen_le le op (e S' c))
  obtain ⟨O, d, co, H⟩ := ev_and₂ (ev_and₂ (ev_and₂ eZ eU) (ev_and₂ rI.2 rI'.2)) sg
  obtain ⟨⟨⟨z, uq⟩, s1, s2⟩, sq⟩ := H O le_rfl d le_rfl co
  obtain ⟨Ψ₀, i₀⟩ := gV ⊥ Ideal.isPrime_bot
  obtain ⟨χ₀, j₀⟩ := gU ⊥ Ideal.isPrime_bot
  rw [← RingHom.injective_iff_ker_eq_bot] at i₀ j₀
  let ω : ∀ j : U →* U × U, Continuous j → ContinuousCharacterPoint p (U × U) → ContinuousCharacterPoint p U := fun j c Ψ => ⟨Ψ.1.comp j, Ψ.2.comp c⟩
  have ee : ∀ j c Ψ, (ω j c Ψ).1 = (vl Ψ).toMonoidHom.comp ((uc p (U × U)).comp j) := fun j c Ψ => MonoidHom.ext fun _ => rfl
  have fm : ∀ j : U →* U × U, Continuous j → ∃ (j' : U → U × U) (ζ : Pt p U), Continuous j' ∧ ζ ∈ FiniteOrderCharacters₂ p U ∧ ∀ Ψ y, vl Ψ ((uc p (U × U)).comp j y) = Ψ.1 (j' y) * ζ y := fun j c => ⟨j, 1, c, o1, fun _ _ => (mul_one _).symm⟩
  have F : ∀ j c, isCharacterFamily vl x (ω j c) ((uc p (U × U)).comp j) := fun j c => ⟨fun _ _ => rfl, fun f => (exists_boundedFunction_eq_value f).elim fun φ o => ⟨bq (bV U j (·.comp j) 1 o1 c (fun _ _ => (mul_one _).symm) φ o.1), fun Ψ => o.2 (ω j c Ψ)⟩,
    fun w => ((sectionsFoxVectorsFibres_holds p Q g a b G₀ p2 hQ sf cj hG U h x χ _ u fV _ (fm j c)).1 w).trans (exists_congr fun s => and_congr_left' ⟨fun m Ψ => by rw [ee j c]; exact vl_comp_mem_cocycles Ψ m, fun m => subset_span fun Ψ => by rw [← ee j c]; exact m Ψ⟩), fun Φ => cocycle_eq_zero_of_comp_eq_zero (ub_of_uv hQ u)⟩
  have cl : Continuous (MonoidHom.inl U U) := .prodMk_left 1
  have cr' : Continuous (MonoidHom.inr U U) := .prodMk_right 1
  have cd : Continuous ((MonoidHom.id U).prod (MonoidHom.id U)) := continuous_id.prodMk continuous_id
  have m : ∀ Ψ, (ω _ cl Ψ).1 * (ω _ cr' Ψ).1 = (ω _ cd Ψ).1 := fun Ψ => MonoidHom.ext fun y => (Ψ.1.map_mul _ _).symm.trans (congrArg Ψ.1 (Prod.ext (mul_one y) (one_mul y)))
  obtain ⟨κ', k1, k2⟩ := primitivesFromValuesAndPairing_holds p Q g a b G₀ p2 hQ sf cj hG U h x χ _ u fV _ _ (fm _ cl) (fm _ cr')
  let P : ContinuousCharacterPoint p U → ContinuousCharacterPoint p (U × U) := fun θ => ⟨(1 : Pt p U).coprod θ.1, continuous_const.mul (θ.2.comp continuous_snd)⟩
  have p2' : ω _ cr' (P χ₀) = χ₀ := Subtype.ext (MonoidHom.ext fun y => one_mul _)
  refine ((ks I fun ψ c => (s1 ψ c).1).2.2.2 I' rI.1 rI'.1).1 _ (Gp_univ_iff_value_injective.2 j₀) ?_
  have sq' := (Gp_univ_iff_value_injective.2 i₀).2.2 _ sq (ω _ cl Ψ₀).1 (ω _ cr' Ψ₀).1 rfl rfl
  rw [m] at sq'
  rw [← p2']
  refine le_at_point_of_generic (Ψ₀ := Ψ₀) (P := P χ₀) u.2.1.1 (F _ cl) (F _ cr') (F _ cd) i₀ m
    (fun Φ => ((sectionsFoxVectorsFibres_holds p Q g a b G₀ p2 hQ sf cj hG U h x χ _ u fU (uc p U) ⟨id, 1, continuous_id, o1, fun _ _ => (mul_one _).symm⟩).2.2 Φ Φ.1 (MonoidHom.ext fun _ => rfl)).2.2)
    (characterFamilyRegularity_of boundedRingNoetherianFactorial_holds p Q g a b G₀ p2 hQ sf cj hG U h x χ _ u fV _ _ (MonoidHom.fst U U) 1 o1 cl continuous_fst (fun _ => rfl) fun _ _ => (mul_one _).symm)
    (fun y => ?_) (fun s t c o1 o2 o3 => ?_) rI.1 rI'.1 (fun Φ => ⟨(z Φ).1, (z Φ).2, s1 _ Φ.2, s2 _ Φ.2⟩) sq'
    (MonoidHom.ext fun y => (one_mul _).trans χ₀.1.map_one) (Subtype.ext (MonoidHom.ext fun y => rfl)) (by rw [p2']; exact j₀) fun f pf o => ?_
  · obtain ⟨α, β, k⟩ := k1 y
    refine ⟨α, fun Ψ c n => ?_, fun s t c o1 o2 o3 => ⟨∑ i, ∑ j, β i j * s (x i) * t (x j), ?_⟩⟩
    · simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, dotProduct, Function.comp_apply] using k Ψ (ω _ cl Ψ).1 (ω _ cr' Ψ).1 0 0 c (ee _ cl _) (ee _ cr' _) (zero_mem _) (zero_mem _) (pr_zero_iff_mem_cocycles.2 (by rw [m]; exact n))
    simpa only [map_sum, map_mul, dotProduct, Function.comp_apply] using k Ψ₀ _ _ _ _ c (ee _ cl _) (ee _ cr' _) (o1 Ψ₀) (o2 Ψ₀) o3
  · refine ⟨∑ i, ∑ j, κ' i j * s (x i) * t (x j), ?_⟩
    rw [← m]
    simpa only [map_sum, map_mul, Function.comp_apply] using ((k2 Ψ₀ _ _ (ee _ cl _) (ee _ cr' _)).1 _ (o1 Ψ₀) _ (o2 Ψ₀) _).1 ⟨c, o3, rfl⟩
  obtain ⟨Ψ, e⟩ := gV _ ((Ideal.span_singleton_prime pf.ne_zero).2 pf)
  replace e : ∀ r, vl Ψ r = 0 ↔ f ∣ r := fun r => (SetLike.ext_iff.1 e r).trans Ideal.mem_span_singleton
  refine ⟨Ψ, e, fun i A sA => ?_⟩
  have := uq _ Ψ.1 (.inl ((pV _).2 ⟨f, pf, rfl⟩)) ⟨⟨Ψ, (e f).2 dvd_rfl, rfl⟩, Ψ.2, fun T t => by
    obtain ⟨r, ⟨Ψ', ⟨_, y, w⟩, n⟩, k⟩ := Ti_iff_exists_nonvanishing_function.1 t
    obtain rfl := Subtype.ext w
    refine k Ψ ⟨Ψ, (e f).2 dvd_rfl, rfl⟩ fun v => n ?_
    obtain ⟨c, rfl⟩ := (e r).1 v
    rw [map_mul, y, zero_mul]⟩ ⟨1, MonoidHom.ext fun y => one_mul _, fun θ c => ⟨P ⟨θ, c⟩, by
      obtain ⟨φ, v, w⟩ := exists_boundedFunction_eq_value f
      have := (map_eq_zero_iff _ j₀).1 (show vl χ₀ (bq (bU (U × U) Prod.snd ((1 : Pt p U).coprod ·) 1 o1 continuous_snd (fun _ _ => mul_comm _ _) φ v)) = 0 from (w (P χ₀)).trans o)
      exact (w _).symm.trans ((congrArg (vl ⟨θ, c⟩) this).trans (map_zero _)), rfl⟩⟩ A sA
  rw [← m, ← (Gp_univ_iff_value_injective.2 i).2.2 _ tB]
  exact this
theorem stable_family_inclusion_of_lemmas (_bf : BoundedFunctionRingProperties) (_un : SpansStabiliseUniformly) (_ul : CommonConstituentsAreRare) (_yk : YK') (_pe : RisingFamiliesPersist) (ru : RU') : StableFamilyInclusion := yi_of_ru ru
end ProPGrothendieck.VirtuallySolubleAction
