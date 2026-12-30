import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Steps.Product

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Filter
open Finset (range)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {U O I : Type} [Group U] [Group O] [TopologicalSpace U] [TopologicalSpace O] {j : O →* U} {t : I → Pt p U → Pt p U → End ℂ_[p] (O → ℂ_[p])}
theorem step_stable_family_on_torsion_characters {E J H : Type} {q : ℕ} (q0 : q ≠ 0) (e : E → Pt p U) (ι : E → I) (he : ∀ x, e x ∈ FiniteOrderCharacters₂ p U ∧ e x ^ q = 1) (c : J → ℕ → E) (k : J → ℕ) (hp : ∀ l, (∏ i ∈ range (k l), e (c l i)).comp j = 1)
    (g : H → E) (hg : ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ q = 1 → ζ ∈ Submonoid.closure (Set.range fun i => e (g i))) (χ : Pt p U) (L : Pt p O → Submodule ℂ_[p] (O → ℂ_[p]))
    (h : ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ q = 1 → ∀ π, π = χ * ζ → (∀ w : J → _, (w = fun l => stepOperatorProduct t (fun i => e (c l i)) (fun i => ι (c l i)) π (k l)) → (∀ l, ∀ x ∈ ContinuousTwistedCocycles (π.comp j), w l x ∈ ContinuousTwistedCocycles (π.comp j)) → (∀ l, ∀ x ∈ TwistedCoboundaries (π.comp j), w l x ∈ TwistedCoboundaries (π.comp j)) →
      isIrreducibleBetween (TwistedCoboundaries (π.comp j)) (ContinuousTwistedCocycles (π.comp j)) w) ∧ (∀ x, isCocyclePreservingStep j t (e x) π ∧ ∀ y ∈ L (π.comp j), t (ι x) (e x) π y ∈ L ((e x * π).comp j)) ∧ (∀ i, ∃ y ∈ ContinuousTwistedCocycles (π.comp j), t (ι (g i)) (e (g i)) π y ∉ TwistedCoboundaries ((e (g i) * π).comp j)) ∧
      TwistedCoboundaries (π.comp j) ≤ L (π.comp j) ∧ L (π.comp j) ≤ ContinuousTwistedCocycles (π.comp j)) :
    (∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ q = 1 → L ((χ * ζ).comp j) = TwistedCoboundaries ((χ * ζ).comp j)) ∨ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ q = 1 → L ((χ * ζ).comp j) = ContinuousTwistedCocycles ((χ * ζ).comp j) := by
  let F : Submonoid (Pt p U) := ⟨⟨{ζ | ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ q = 1}, fun a b => ⟨IsLocallyConstant.mul a.1 b.1, by rw [mul_pow, a.2, b.2, mul_one]⟩⟩, .const 1, one_pow q⟩
  replace h := fun ζ (m : ζ ∈ F) => h ζ m.1 m.2
  have st : ∀ M : Pt p O → Submodule ℂ_[p] (O → ℂ_[p]), (∀ x, ∀ ζ ∈ F, ∀ y ∈ M ((χ * ζ).comp j), t (ι x) (e x) (χ * ζ) y ∈ M ((e x * (χ * ζ)).comp j)) → ∀ ζ ∈ F, ∀ l, ∀ y ∈ M ((χ * ζ).comp j),
      stepOperatorProduct t (fun i => e (c l i)) (fun i => ι (c l i)) (χ * ζ) (k l) y ∈ M ((χ * ζ).comp j) := fun M s ζ m l => by
    have := stepOperatorProduct_apply_mem j t M (D := fun i => e (c l i)) (ι := fun i => ι (c l i)) (χ := χ * ζ) (m := k l) fun i _ => by
      rw [mul_left_comm _ χ]; exact s _ _ (mul_mem (prod_mem fun r _ => he _) m)
    rwa [mul_comp_eq_of_comp_eq_one (hp l)] at this
  have d : ∀ ζ ∈ F, L ((χ * ζ).comp j) = TwistedCoboundaries ((χ * ζ).comp j) ∨ L ((χ * ζ).comp j) = ContinuousTwistedCocycles ((χ * ζ).comp j) := fun ζ m => (h ζ m _ rfl).1 _ rfl (st ContinuousTwistedCocycles (fun x η n => (((h η n _ rfl).2.1 x).1.2 _).1) ζ m)
    (st TwistedCoboundaries (fun x η n => (((h η n _ rfl).2.1 x).1.2 _).2) ζ m) _ (h ζ m _ rfl).2.2.2.1 (h ζ m _ rfl).2.2.2.2 (st L (fun x η n => ((h η n _ rfl).2.1 x).2) ζ m)
  refine or_iff_not_imp_left.2 fun n ζ a b => ?_
  push Not at n
  obtain ⟨η, u, v, n⟩ := n
  have m : ζ * η ^ (q - 1) ∈ F := mul_mem ⟨a, b⟩ (pow_mem (show η ∈ F from ⟨u, v⟩) _)
  have : ∀ θ ∈ Submonoid.closure (Set.range fun i => e (g i)), θ * η ∈ F ∧ L ((χ * (θ * η)).comp j) = ContinuousTwistedCocycles ((χ * (θ * η)).comp j) := fun θ o => by
    induction o using Submonoid.closure_induction_left with
    | one => rw [one_mul]; exact ⟨⟨u, v⟩, (d η ⟨u, v⟩).resolve_left n⟩
    | mul_left _ r θ _ i =>
      obtain ⟨r, rfl⟩ := r
      rw [mul_assoc]
      have f : e (g r) * (θ * η) ∈ F := mul_mem (he _) i.1
      obtain ⟨y, y1, y2⟩ := (h _ i.1 _ rfl).2.2.1 r
      refine ⟨f, (d _ f).resolve_left fun o => y2 ?_⟩
      rw [mul_left_comm] at o
      exact o.le (((h _ i.1 _ rfl).2.1 _).2 y (i.2.ge y1))
  have := (this _ (hg _ m.1 m.2)).2
  rwa [mul_assoc, pow_sub_one_mul q0, v, mul_one] at this
variable [IsTopologicalGroup U] (bf : BoundedFunctionRingProperties) (fv : HasFreeFiniteRankHomology p U)
include bf fv
theorem exists_directions_generating_torsion_characters {S : Type} [Fintype S] {D : S → Pt p (S → U) → Pt p U} (d0 : ∀ s : S, ∃ s', s ≠ s') (d1 : ∀ s, isAffineDiscMap (D s) ∧ ∀ s', s ≠ s' → ∀ a b : Pt p U, Continuous a → Continuous b → ∃ Ψ : Pt p (S → U), Continuous Ψ ∧ D s Ψ = a ∧ D s' Ψ = b)
    {h : ℕ} (gt : ∀ R : Pt p (Fin h → U) → Prop, HoldsAtGeneralFiniteOrderPoints R → ∀ᶠ n in atTop, ∃ Ψ ∈ FiniteOrderCharacters₂ p _, R Ψ ∧ Ψ ^ p ^ n = 1 ∧ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → ζ ∈ Submonoid.closure (Set.range fun i => Ψ.comp (MonoidHom.mulSingle (fun _ => U) i)))
    {P : Pt p U → Prop} {P' : Pt p U → Pt p U → Prop} {R : Pt p (S → U) → Pt p U → Prop} (a : HoldsOffThinSet P) (b : holdsOffThinPairs P') (c : holdsOffThinPairs R) : ∃ n ≠ 0, ∃ (Ψ : _) (e : S ⊕ Fin h → Pt p U), (∀ s, e (.inl s) = D s Ψ) ∧ HoldsOffThinSet (R Ψ) ∧
      (∀ x, (e x ∈ FiniteOrderCharacters₂ p U ∧ e x ^ p ^ n = 1) ∧ P (e x) ∧ ∀ y, x ≠ y → P' (e x) (e y)) ∧ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → ζ ∈ Submonoid.closure (Set.range fun i => e (.inr i)) := by
  have := fv.1
  have f1 := (hasFreeFiniteRankHomology_prod_and_pi fv fv).2 S
  have f2 := (hasFreeFiniteRankHomology_prod_and_pi fv fv).2 (Fin h)
  have := isDomain_boundedFunctionRing fv
  have := isDomain_boundedFunctionRing f1
  have := isDomain_boundedFunctionRing f2
  have b' := holdsOffThinPairs_change_of_coordinates fv (α := fun _ v => v) (β := fun u _ => u) isAffineDiscMap_comp_inr isAffineDiscMap_comp_inl (fun a b c d => ⟨b, a, d, c, rfl, rfl⟩) b
  have t1 := condition_of_holdsOffThinSet f1 bf (Th_and_of_isDomain (holdsOffThinSet_fibres_of_holdsOffThinPairs bf f1 fv c) (holdsOffThinSet_forall_finite Set.finite_univ fun s _ => Th_and_of_isDomain (holdsOffThinSet_comp_of_surjective₂ f1 (d1 s).1 (fun ψ c => (d0 s).elim fun s' n => ((d1 s).2 s' n ψ ψ c c).imp fun _ o => ⟨o.1, o.2.1⟩)
    (Th_and_of_isDomain a (Th_and_of_isDomain (holdsOffThinSet_fibres_of_holdsOffThinPairs bf fv fv b) (holdsOffThinSet_fibres_of_holdsOffThinPairs bf fv fv b')))) (holdsOffThinSet_forall_finite (Set.toFinite {s' | s ≠ s'}) fun s' n => holdsOffThinSet_of_holdsOffThinPairs f1 (d1 s).1 (d1 s').1 ((d1 s).2 s' n) b)))
  obtain ⟨Ψ, x, ⟨u, v⟩, -⟩ := exists_finiteOrderCharacter_and₂ t1 t1
  have y := fun s => (d1 s).1.ch x
  obtain ⟨n, ⟨Φ, z, r, o, g⟩, n1, n2⟩ := ((gt _ (condition_of_holdsOffThinSet f2 bf (holdsOffThinSet_forall_finite Set.finite_univ fun i _ => Th_and_of_isDomain (holdsOffThinSet_comp_mulSingle fv i (Th_and_of_isDomain a (holdsOffThinSet_forall_finite Set.finite_univ fun s _ => Th_and_of_isDomain ((v s trivial).1.2.1 (y s)) ((v s trivial).1.2.2 (y s)))))
    (holdsOffThinSet_forall_finite (Set.toFinite {i' | i ≠ i'}) fun i' n => holdsOffThinSet_comp_mulSingle_pair fv n b)))).and ((eventually_all.2 fun s => eventually_pow_prime_pow_eq_one fv (y s)).and (eventually_ne_atTop 0))).exists
  refine ⟨n, n2, Ψ, Sum.elim (D · Ψ) fun i => Φ.comp (MonoidHom.mulSingle (fun _ => U) i), fun _ => rfl, u x, ?_, g⟩
  rintro (s | i)
  · refine ⟨⟨y s, n1 s⟩, (v s trivial).1.1, ?_⟩
    rintro (s' | i) n
    exacts [(v s trivial).2 s' fun q => n (congrArg _ q), ((r i trivial).1.2 s trivial).1]
  · refine ⟨⟨(isAffineDiscMap_comp_mulSingle i).ch z, MonoidHom.ext fun w => (MonoidHom.pow_apply ..).trans ((MonoidHom.pow_apply Φ _ (Pi.mulSingle i w)).symm.trans (DFunLike.congr_fun o _))⟩, (r i trivial).1.1, ?_⟩
    rintro (s | i') n
    exacts [((r i trivial).1.2 s trivial).2, (r i trivial).2 i' fun q => n (congrArg _ q)]
theorem eq_coboundaries_or_eq_cocycles_on_torsion_translates (cj : Continuous j) (hζ : ∀ ζ : Pt p U, ζ.comp j = 1 → ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ p ^ 1 = 1) {M : Set (U → U)} {N : Set (O → O)} (hM : consistsOfCharacterFixingHoms p M) (hN : consistsOfCharacterFixingHoms p N) (v : I → Pt p U → U → ℂ_[p])
    (R : holdsOffThinPairs fun δ π => isCocyclePreservingStep j t δ π ∧ ∀ i, v i δ ∈ ContinuousTwistedCocycles δ ∧ t i δ π ∈ DirectionSteps N (δ.comp j) (π.comp j) (v i δ ∘ j)) {P : Pt p U → Prop} {P' : Pt p U → Pt p U → Prop} (dj : holdsOffThinPairs fun ψ χ => P' ψ χ ∧ P ψ) (ne : HoldsOffThinSet fun χ : Pt p U => χ.comp j ≠ 1)
    {h : ℕ} (gt : ∀ R : Pt p (Fin h → U) → Prop, HoldsAtGeneralFiniteOrderPoints R → ∀ᶠ n in atTop, ∃ Ψ ∈ FiniteOrderCharacters₂ p _, R Ψ ∧ Ψ ^ p ^ n = 1 ∧ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → ζ ∈ Submonoid.closure (Set.range fun i => Ψ.comp (MonoidHom.mulSingle (fun _ => U) i)))
    {i₀ : I} (a1 : holdsOffThinPairs fun δ π => ∃ c ∈ ContinuousTwistedCocycles (π.comp j), t i₀ δ π c ∉ TwistedCoboundaries ((δ * π).comp j)) {J S : Type} [Fintype S] {c : J → ℕ → S} {k : J → ℕ} {ι : S → I} {D : S → Pt p (S → U) → Pt p U} (d0 : ∀ s : S, ∃ s', s ≠ s') (d1 : ∀ s, isAffineDiscMap (D s) ∧
      ∀ s', s ≠ s' → ∀ a b : Pt p U, Continuous a → Continuous b → ∃ Ψ : Pt p (S → U), Continuous Ψ ∧ D s Ψ = a ∧ D s' Ψ = b) (d2 : ∀ Ψ l, (∏ i ∈ range (k l), D (c l i) Ψ).comp j = 1) (d3 : holdsOffThinPairs fun Ψ (χ : Pt p U) => χ.comp j ≠ 1 →
        ∀ w : J → _, (w = fun l => stepOperatorProduct t (fun i => D (c l i) Ψ) (fun i => ι (c l i)) χ (k l)) → (∀ l, ∀ x ∈ ContinuousTwistedCocycles (χ.comp j), w l x ∈ ContinuousTwistedCocycles (χ.comp j)) → (∀ l, ∀ x ∈ TwistedCoboundaries (χ.comp j), w l x ∈ TwistedCoboundaries (χ.comp j)) → isIrreducibleBetween (TwistedCoboundaries (χ.comp j)) (ContinuousTwistedCocycles (χ.comp j)) w) :
    ∃ n ≠ 0, ∃ (T : Finset (Pt p U)) (v : Pt p U → U → ℂ_[p]) (A : Fa p U), (∀ ψ ∈ T, ψ ∈ FiniteOrderCharacters₂ p U ∧ ψ ^ p ^ n = 1 ∧ IsLeast {W | IsStableCocycleSubmodule M ψ W ∧ v ψ ∈ W} (A ψ) ∧ P ψ ∧ (∀ ψ' ∈ T, ψ' ≠ ψ → P' ψ ψ') ∧
      ∀ ζ : Pt p U, ζ.comp j = 1 → HoldsOffThinSet fun χ => P' χ (χ * ψ * ζ)) ∧ HoldsOffThinSet fun χ : Pt p U => ∀ L : Fa p O, (∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → IsStableCocycleSubmodule N ((χ * ζ).comp j) (L ((χ * ζ).comp j)) ∧ ∀ ψ ∈ T, HasInvariantPrimitives N (ψ.comp j) ((χ * ζ).comp j)
        ((A ψ).map (LinearMap.funLeft _ _ j)) (TwistedCoboundaries ((χ * ζ).comp j)) (L ((χ * ζ).comp j)) (L ((ψ * (χ * ζ)).comp j))) →
        (∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → L ((χ * ζ).comp j) = TwistedCoboundaries ((χ * ζ).comp j)) ∨ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → L ((χ * ζ).comp j) = ContinuousTwistedCocycles ((χ * ζ).comp j) := by
  have := fv.1
  have f2 := (hasFreeFiniteRankHomology_prod_and_pi fv fv).1
  have := isDomain_boundedFunctionRing fv
  have := isDomain_boundedFunctionRing f2
  have n1 : holdsOffThinPairs fun u v : Pt p U => (u * inverseCharacter₃ v).comp j ≠ 1 := holdsOffThinSet_comp_of_surjective₂ f2 (isAffineDiscMap_comp_inl.ml isAffineDiscMap_comp_inr.iv) (fun ψ c => ⟨ψ.coprod 1, c.fst'.mul continuous_const, by
    rw [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr, ← one_mul (inverseCharacter₃ 1), mul_inverseCharacter, mul_one]⟩) ne
  obtain ⟨n, n0, Ψ, e, e1, e2, e3, e4⟩ := exists_directions_generating_torsion_characters bf fv d0 d1 gt (P' := fun u v => (P' u v ∧ P u) ∧ (u * inverseCharacter₃ v).comp j ≠ 1) (Th_and_of_isDomain (holdsOffThinSet_fibres_of_holdsOffThinPairs bf fv fv dj) (Th_and_of_isDomain (holdsOffThinSet_forall_finite (finite_finiteOrderCharacters_pow_eq_one fv 1) fun ζ m => holdsOffThinSet_fibres_of_holdsOffThinPairs bf fv fv
    (holdsOffThinPairs_change_of_coordinates fv (α := fun _ v => v) (β := fun u v => v * u * ζ) isAffineDiscMap_comp_inr ((isAffineDiscMap_comp_inr.ml isAffineDiscMap_comp_inl).ml (isAffineDiscMap_const m.1)) (fun a b c d => ⟨b * inverseCharacter₃ ζ * inverseCharacter₃ a, a, (d.mul (continuous_inverseCharacter (IsLocallyConstant.continuous m.1))).mul (continuous_inverseCharacter c), c, rfl, by
      rw [mul_comm a, mul_inverseCharacter_mul_cancel, mul_inverseCharacter_mul_cancel]⟩) dj)) (Th_and_of_isDomain (holdsOffThinSet_fibres_of_holdsOffThinPairs bf fv fv R) (holdsOffThinSet_fibres_of_holdsOffThinPairs bf fv fv a1)))) (Th_and_of_isDomain dj n1) d3
  have ei : Function.Injective e := fun x y q => by_contra fun o => ((e3 x).2.2 y o).2 (by rw [q, mul_inverseCharacter]; rfl)
  obtain ⟨κ, hκ⟩ : ∃ κ : Pt p U → I, ∀ x, κ (e x) = Sum.elim ι (fun _ => i₀) x := ⟨Function.extend e _ fun _ => i₀, ei.extend_apply _ _⟩
  have ec := fun x => IsLocallyConstant.continuous (e3 x).1.1
  have vz : ∀ x i, v i (e x) ∈ ContinuousTwistedCocycles (e x) := fun x i => ((exists_point_of_holdsOffThinSubset ((e3 x).2.1.2.2.1 (e3 x).1.1)).choose_spec.2.2.2 i).1
  refine ⟨n, n0, Finset.univ.image e, fun ψ => v (κ ψ) ψ, fun ψ => sInf {W | IsStableCocycleSubmodule M ψ W ∧ v (κ ψ) ψ ∈ W}, Finset.forall_mem_image.2 fun x _ => ⟨(e3 x).1.1, (e3 x).1.2, ⟨⟨⟨le_sInf fun W m => m.1.1, sInf_le ⟨cocycles_stable_of_characterFixingHoms hM (ec x), vz x _⟩,
    fun f m y o => mem_sInf.2 fun W l => l.1.2.2 f m y (mem_sInf.1 o W l)⟩, mem_sInf.2 fun W m => m.2⟩, fun W m => sInf_le m⟩, (exists_point_of_holdsOffThinSubset ((e3 x).2.1.1 (e3 x).1.1)).choose_spec.2.2.2,
    Finset.forall_mem_image.2 fun y _ o => ((e3 x).2.2 y fun q => o (q ▸ rfl)).1.1, fun ζ z => holdsOffThinSubset_mono ((e3 x).2.1.2.1 ζ (hζ ζ z) (e3 x).1.1) fun _ _ _ => And.left⟩, ?_⟩
  refine holdsOffThinSubset_mono (holdsOffThinSet_forall_finite (finite_finiteOrderCharacters_pow_eq_one fv n) fun ζ m => holdsOffThinSet_mul_finiteOrder fv m.1 (Th_and_of_isDomain (Th_and_of_isDomain e2 ne) (holdsOffThinSet_forall_finite Set.finite_univ fun x _ => Th_and_of_isDomain ((e3 x).2.1.2.2.1 (e3 x).1.1) ((e3 x).2.1.2.2.2 (e3 x).1.1)))) fun χ _ x r L l =>
    step_stable_family_on_torsion_characters (t := t) (pow_ne_zero n (Fact.out : p.Prime).ne_zero) e (Sum.elim ι fun _ => i₀) (fun x => (e3 x).1) (fun l i => .inl (c l i)) k (by simpa only [e1] using d2 Ψ) .inr e4 χ L ?_
  rintro ζ a b _ rfl
  obtain ⟨⟨r1, r2⟩, r3⟩ := r ζ ⟨a, b⟩
  refine ⟨by simpa only [e1, Sum.elim_inl] using r1 r2, fun y => ⟨(r3 y trivial).1.1, ?_⟩, fun i => (r3 (.inr i) trivial).2, (l ζ a b).1.1, (l ζ a b).1.2.1⟩
  have z := mem_continuousTwistedCocycles_iff₂.1 (vz y (κ (e y)))
  rw [← hκ]
  exact (directionStep_properties hN ((ec y).comp cj) ((x.mul (IsLocallyConstant.continuous a)).comp cj) (mem_continuousTwistedCocycles_iff₂.2 ⟨z.1.comp cj, fun u w => by simp [z.2]⟩) ((r3 y trivial).1.2 _).2).2.2 _ _ _ _
    ((l ζ a b).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))) ⟨_, mem_sInf.2 fun W m => m.2, rfl⟩ (l ζ a b).1.2.1
end ProPGrothendieck.VirtuallySolubleAction
