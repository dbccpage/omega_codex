import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Steps.InverseCharacter

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Filter
open Finset (range)
open scoped Classical
theorem reverseOrderedProduct_succ_mem_span {C E I : Type} [Field C] [AddCommGroup E] [Module C E] {τ : ℕ → End C E} (t : ℕ → I → End C E) (M : ℕ → Submodule C E) {m : ℕ} (h : ∀ i < m + 1, (∀ a, ∀ c ∈ M i, t i a c ∈ M (i + 1)) ∧
    τ i ∈ (M i).compatibleMaps ⊥ ⊔ span C (Set.range (t i))) {c} (o : c ∈ M 0) : reverseOrderedProduct τ (m + 1) c ∈ span C (Set.range fun ι : ℕ → I => reverseOrderedProduct (fun i => t i (ι i)) (m + 1) c) := by
  obtain e | ⟨⟨i⟩⟩ := isEmpty_or_nonempty I
  · refine bot_le (a := span C _) (reverseOrderedProduct_apply_mem (τ := τ) (m := m + 1) (fun | 0 => M 0 | _ + 1 => ⊥) ?_ c o)
    rintro (_ | i) l c o
    · have := (h 0 l).2
      rw [Set.range_eq_empty, span_empty, sup_bot_eq] at this
      exact this o
    · exact (congrArg _ o).trans (map_zero _)
  exact reverseOrderedProduct_mem_span_products i t M h o
variable {p : ℕ} [Fact p.Prime] {U O I : Type} [Group U] [Group O] (j : O →* U) (t : I → Pt p U → Pt p U → End ℂ_[p] (O → ℂ_[p]))
def stepOperatorProduct (D : ℕ → Pt p U) (ι : ℕ → I) (χ : Pt p U) : ℕ → End ℂ_[p] (O → ℂ_[p]) := reverseOrderedProduct fun i => t (ι i) (D i) ((∏ l ∈ range i, D l) * χ)
theorem prod_range_succ_mul_character (D : ℕ → Pt p U) (χ : Pt p U) (i) : (∏ l ∈ range (i + 1), D l) * χ = D i * ((∏ l ∈ range i, D l) * χ) := by rw [Finset.prod_range_succ_comm, mul_assoc]
theorem stepOperatorProduct_apply_mem (M : Pt p O → Submodule ℂ_[p] (O → ℂ_[p])) {D : ℕ → Pt p U} {ι : ℕ → I} {χ : Pt p U} {m : ℕ} (h : ∀ i < m, ∀ c ∈ M (((∏ l ∈ range i, D l) * χ).comp j), t (ι i) (D i) ((∏ l ∈ range i, D l) * χ) c ∈
    M ((D i * ((∏ l ∈ range i, D l) * χ)).comp j)) : ∀ c ∈ M (χ.comp j), stepOperatorProduct t D ι χ m c ∈ M (((∏ l ∈ range m, D l) * χ).comp j) := fun c o =>
  reverseOrderedProduct_apply_mem (fun i => M (((∏ l ∈ range i, D l) * χ).comp j)) (fun i l => by simpa only [prod_range_succ_mul_character] using h i l) c (by simpa using o)
variable {j} in
theorem mul_comp_eq_of_comp_eq_one {ζ : Pt p U} (h : ζ.comp j = 1) (χ : Pt p U) : (ζ * χ).comp j = χ.comp j := by rw [MonoidHom.mul_comp, h, one_mul]
section
variable {J : Type} {K : ℕ} (k : J → ℕ) (ζ : J → Pt p U) (e : J → Fin (K + 3)) (u : J × Fin (K + 3) → Pt p U)
def adjustedStepCharacter (s : J × Fin (K + 3)) : Pt p U := u s * if s.2 = e s.1 then ζ s.1 * inverseCharacter₃ (∏ i ∈ range (k s.1), u (s.1, .ofNat _ i)) else 1
theorem prod_adjustedStepCharacter (l) (a : e l < k l) (b : k l ≤ K + 3) : ∏ i ∈ range (k l), adjustedStepCharacter k ζ e u (l, .ofNat _ i) = ζ l := by
  simp only [adjustedStepCharacter, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single (f := fun i => ite _ _ _) (e l).1 (fun i m n => if_neg fun o => n (by rw [← o, Fin.val_ofNat, Nat.mod_eq_of_lt ((Finset.mem_range.1 m).trans_le b)])) (by simp [a]), if_pos (by simp), mul_comm, mul_inverseCharacter_mul_cancel]
theorem adjustedStepCharacter_eq_self (h : ∀ l, ∏ i ∈ range (k l), u (l, .ofNat _ i) = ζ l) : adjustedStepCharacter k ζ e u = u := funext fun s => by rw [adjustedStepCharacter, h, mul_inverseCharacter, ite_self, mul_one]
end
variable [TopologicalSpace U] [TopologicalSpace O]
def isCocyclePreservingStep (δ π : Pt p U) : Prop := π.comp j ≠ 1 ∧ ∀ i, (∀ c ∈ ContinuousTwistedCocycles (π.comp j), t i δ π c ∈ ContinuousTwistedCocycles ((δ * π).comp j)) ∧ ∀ c ∈ TwistedCoboundaries (π.comp j), t i δ π c ∈ TwistedCoboundaries ((δ * π).comp j)
def characterLoop (χ : Pt p U) : Type := {a : ℕ × (ℕ → Pt p U) × (ℕ → I) // (∏ l ∈ range (a.1 + 3), a.2.1 l).comp j = 1 ∧ ∀ i, Continuous (a.2.1 i) ∧ (i < a.1 + 3 → isCocyclePreservingStep j t (a.2.1 i) ((∏ l ∈ range i, a.2.1 l) * χ))}
variable [IsTopologicalGroup U] {j t} (bf : BoundedFunctionRingProperties) (fv : HasFreeFiniteRankHomology p U) (hζ : ∀ ζ : Pt p U, ζ.comp j = 1 → ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ p ^ 1 = 1)
theorem continuous_inverseCharacter {ψ : Pt p U} (c : Continuous ψ) : Continuous (inverseCharacter₃ ψ) := isAffineDiscMap_id.iv.ct c
include bf fv hζ
theorem isIrreducibleBetween_characterLoop_stepOperatorProduct {N : Set (O → O)} (R : holdsOffThinPairs fun δ π => isCocyclePreservingStep j t δ π ∧ ∀ w ∈ ContinuousTwistedCocycles δ, DirectionSteps N (δ.comp j) (π.comp j) (w ∘ j) ⊆ ↑((ContinuousTwistedCocycles (π.comp j)).compatibleMaps ⊥ ⊔ span ℂ_[p] (Set.range (t · δ π))))
    (tb : HoldsAtGeneralFiniteOrderPoints fun χ : Pt p U => ∀ W, TwistedCoboundaries (χ.comp j) ≤ W → W ≤ ContinuousTwistedCocycles (χ.comp j) → (∀ ζ : Pt p U, ζ.comp j = 1 → ∀ a ∈ GenericPathSpace N j χ (χ * ζ), ∀ c ∈ W, a c ∈ W) → W = TwistedCoboundaries (χ.comp j) ∨ W = ContinuousTwistedCocycles (χ.comp j)) :
    ∃ χ : Pt p U, Continuous χ ∧ χ.comp j ≠ 1 ∧ isIrreducibleBetween (TwistedCoboundaries (χ.comp j)) (ContinuousTwistedCocycles (χ.comp j)) fun a : characterLoop j t χ => stepOperatorProduct t a.1.2.1 a.1.2.2 χ (a.1.1 + 3) := by
  have := isDomain_boundedFunctionRing fv
  have T1 := holdsOffThinPairs_change_of_coordinates fv (α := fun u v => v * inverseCharacter₃ u) (β := fun u _ => u) (isAffineDiscMap_comp_inr.ml isAffineDiscMap_comp_inl.iv) isAffineDiscMap_comp_inl (fun a b c d => ⟨b, a * b, d, c.mul d, by rw [mul_assoc, mul_inverseCharacter, mul_one], rfl⟩) R
  have T2 := holdsOffThinPairs_change_of_coordinates fv (α := fun u v => u * inverseCharacter₃ v) (β := fun _ v => v) (isAffineDiscMap_comp_inl.ml isAffineDiscMap_comp_inr.iv) isAffineDiscMap_comp_inr (fun a b c d => ⟨a * b, b, c.mul d, d, by rw [mul_assoc, mul_inverseCharacter, mul_one], rfl⟩) R
  obtain ⟨χ, x, tb, f1, f2⟩ := exists_finiteOrderCharacter_and₂ tb (condition_of_holdsOffThinSet fv bf (Th_and_of_isDomain (holdsOffThinSet_fibres_of_holdsOffThinPairs bf fv fv T1) (holdsOffThinSet_forall_finite (finite_finiteOrderCharacters_pow_eq_one fv 1) fun ζ m => holdsOffThinSet_mul_finiteOrder fv m.1 (holdsOffThinSet_fibres_of_holdsOffThinPairs bf fv fv T2))))
  have xc := IsLocallyConstant.continuous x
  refine ⟨χ, xc, (exists_point_of_holdsOffThinSubset (f1 x)).choose_spec.2.2.1.1, fun W l1 l2 st => tb W l1 l2 fun ζ z a m c o => sup_le (c := W.comap (LinearMap.applyₗ c)) (fun a m => l1 ?_) (span_le.2 ?_) m⟩
  · exact mul_comp_eq_of_comp_eq_one z χ ▸ mul_comm χ ζ ▸ m (l2 o)
  rintro _ ⟨k, Ξ, π, δ, τ, g, p0, p1, p2, p3, rfl⟩
  have y := IsLocallyConstant.mul x (hζ ζ z).1
  have d : ∀ i < k + 3, π (i + 1) * inverseCharacter₃ (π i) = δ i := fun i l => by rw [(p3 i l).1, mul_assoc, mul_inverseCharacter, mul_one]
  have pc : ∀ i ≤ k + 3, Continuous (π i) := by
    rintro (_ | i) l
    · exact p0 ▸ xc
    obtain rfl | l := (Nat.le_of_succ_le_succ l).eq_or_lt
    exacts [p1 ▸ y.continuous, p2 ⟨i, l⟩ ▸ (isAffineDiscMap_comp_mulSingle _).ct g.2.1]
  let D := fun i => if i < k + 3 then δ i else 1
  have e : ∀ i ≤ k + 3, (∏ l ∈ range i, D l) * χ = π i := fun i => by
    induction i with
    | zero => simp [p0]
    | succ i h => exact fun l => by rw [prod_range_succ_mul_character, h (by omega), (p3 i l).1, show D i = δ i from if_pos l]
  have r : ∀ i < k + 3, isCocyclePreservingStep j t (δ i) (π i) ∧ ∀ w ∈ ContinuousTwistedCocycles (δ i), DirectionSteps N ((δ i).comp j) ((π i).comp j) (w ∘ j) ⊆ ↑((ContinuousTwistedCocycles ((π i).comp j)).compatibleMaps ⊥ ⊔ span ℂ_[p] (Set.range (t · (δ i) (π i)))) := by
    rintro (_ | i) l <;> rw [← d _ l]
    · rw [p0, p2 ⟨0, by omega⟩]; exact g.2.2 _ (holdsOffThinSet_comp_mulSingle fv _ (f1 x))
    obtain e | l' := (Nat.le_of_lt_succ l).eq_or_lt
    · rw [show π (i + 1 + 1) = _ from (congrArg π (by omega)).trans p1, p2 ⟨i, by omega⟩]; exact g.2.2 _ (holdsOffThinSet_comp_mulSingle fv _ (f2 ζ (hζ ζ z) y))
    · rw [p2 ⟨i + 1, l'⟩, p2 ⟨i, by omega⟩]; exact g.2.2 _ (holdsOffThinSet_comp_mulSingle_pair fv (by simp) T1)
  have q := reverseOrderedProduct_succ_mem_span (τ := τ) (fun i a => t a (D i) ((∏ l ∈ range i, D l) * χ)) (fun i => ContinuousTwistedCocycles ((π i).comp j)) (m := k + 2) (fun i l => by
    rw [e i l.le, show D i = δ i from if_pos l, (p3 i l).1]
    exact ⟨fun a => ((r i l).1.2 a).1, (p3 i l).2.elim fun w h => (r i l).2 w h.1 h.2⟩) (c := c) (p0 ▸ l2 o)
  refine (span_le (p := W)).2 ?_ q
  rintro _ ⟨ι, rfl⟩
  refine st ⟨(k, D, ι), ?_, fun i => ⟨?_, fun l => by dsimp only; rw [e i l.le, show D i = δ i from if_pos l]; exact (r i l).1⟩⟩ c o
  · rw [← mul_one (Finset.prod _ _), ← mul_inverseCharacter χ, ← mul_assoc, e _ le_rfl, p1, mul_right_comm, mul_inverseCharacter, one_mul, z]
  · simp only [D]
    split_ifs with l
    exacts [d i l ▸ (pc _ l).mul (continuous_inverseCharacter (pc _ l.le)), continuous_const]
omit bf fv hζ
omit [IsTopologicalGroup U] in
theorem continuous_prod_range_character (D : ℕ → Pt p U) (k) (h : ∀ i, Continuous (D i)) : Continuous (∏ i ∈ range k, D i :) := (continuous_finsetProd (range k) fun i _ => h i).congr fun y => by rw [MonoidHom.finsetProd_apply]
theorem exists_step_families_with_given_products {J : Type} [Fintype J] {K : ℕ} (k : J → ℕ) (hK : ∀ l, k l + 3 ≤ K + 3) (ζ : J → Pt p U) (z : ∀ l, ζ l ∈ FiniteOrderCharacters₂ p U) : ∃ D : J × Fin (K + 3) → Pt p (J × Fin (K + 3) → U) → Pt p U, (∀ s, isAffineDiscMap (D s) ∧
    ∀ s', s ≠ s' → ∀ a b : Pt p U, Continuous a → Continuous b → ∃ Ψ : Pt p (_ → U), Continuous Ψ ∧ D s Ψ = a ∧ D s' Ψ = b) ∧ (∀ Ψ l, ∏ i ∈ range (k l + 3), D (l, .ofNat _ i) Ψ = ζ l) ∧
    ∀ u : J × Fin (K + 3) → Pt p U, (∀ s, Continuous (u s)) → (∀ l, ∏ i ∈ range (k l + 3), u (l, .ofNat _ i) = ζ l) → ∃ Ψ : Pt p (_ → U), Continuous Ψ ∧ ∀ s, D s Ψ = u s := by
  let D := fun s (Ψ : Pt p (J × Fin (K + 3) → U)) => adjustedStepCharacter (k · + 3) ζ 0 (fun s => Ψ.comp (MonoidHom.mulSingle (fun _ => U) s)) s
  have on : ∀ u : J × Fin (K + 3) → Pt p U, (∀ s, Continuous (u s)) → (∀ l, ∏ i ∈ range (k l + 3), u (l, .ofNat _ i) = ζ l) → ∃ Ψ : Pt p (_ → U), Continuous Ψ ∧ ∀ s, D s Ψ = u s := fun u c h =>
    (exists_continuous_comp_mulSingle_eq₂ u c).imp fun Ψ o => ⟨o.1, fun s => by simp only [D, o.2, adjustedStepCharacter_eq_self _ _ _ u h]⟩
  refine ⟨D, fun s => ⟨(isAffineDiscMap_comp_mulSingle s).ml ?_, fun s' ne u v c d => ?_⟩, fun Ψ l => prod_adjustedStepCharacter _ ζ 0 _ l (by simp) (hK l), on⟩
  · split_ifs
    exacts [(isAffineDiscMap_const (z _)).ml (isAffineDiscMap_prod _ fun i => isAffineDiscMap_comp_mulSingle _).iv, isAffineDiscMap_const (.const 1)]
  obtain ⟨i, i1, i2, i3⟩ : ∃ i : Fin (K + 3), i.1 < 3 ∧ s.2 ≠ i ∧ s'.2 ≠ i := by
    by_contra! z
    have a := z ⟨0, by omega⟩
    have b := z ⟨1, by omega⟩
    have c := z ⟨2, by omega⟩
    simp only [Ne, Fin.ext_iff] at a b c
    omega
  have q : ∀ r, Continuous (if r = s then u else v :) := fun _ => by split_ifs <;> assumption
  obtain ⟨Ψ, f, g⟩ := on (adjustedStepCharacter (k · + 3) ζ (fun _ => i) fun r => if r = s then u else v) (fun r => (q r).mul (by
    split_ifs
    exacts [(IsLocallyConstant.continuous (z _)).mul (continuous_inverseCharacter (continuous_prod_range_character _ _ fun _ => q _)), continuous_const])) fun l => prod_adjustedStepCharacter _ ζ _ _ l (by omega) (hK l)
  exact ⟨Ψ, f, by simp [g, adjustedStepCharacter, i2, i3, ne.symm]⟩
variable {S₀ : Type} {m : ℕ} (s : S₀ → Pt p U → O → ℂ_[p]) (s1 : ∀ i y, (s i · y) ∈ BoundedCharacterFunctions p U) (s2 : ∀ χ : Pt p U, Continuous χ → (∀ i, s i χ ∈ ContinuousTwistedCocycles (χ.comp j)) ∧ TwistedCoboundaries (χ.comp j) ≤ ContinuousTwistedCocycles (χ.comp j) ∧ (χ.comp j ≠ 1 →
      ContinuousTwistedCocycles (χ.comp j) ≤ span ℂ_[p] (Set.range (s · χ)) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles (χ.comp j)) = m + 3))
    (ho : ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (α β : Pt p V → Pt p U), HasFreeFiniteRankHomology p V → isAffineDiscMap α → isAffineDiscMap β → ∀ i, preservesBoundedSections fun Ψ => t i (α Ψ) (β Ψ))
    {χ : Pt p U} (c : Continuous χ) (n : χ.comp j ≠ 1) (ir : isIrreducibleBetween (TwistedCoboundaries (χ.comp j)) (ContinuousTwistedCocycles (χ.comp j)) fun a : characterLoop j t χ => stepOperatorProduct t a.1.2.1 a.1.2.2 χ (a.1.1 + 3))
include s2 c n
omit [IsTopologicalGroup U] in
theorem finrank_coboundaries_and_cohomology : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles (χ.comp j)) ∧ finrank ℂ_[p] (TwistedCoboundaries (χ.comp j)) = 1 ∧ finrank ℂ_[p] ((ContinuousTwistedCocycles (χ.comp j)).map (TwistedCoboundaries (χ.comp j)).mkQ) = m + 2 := by
  have e := ((s2 χ c).2.2 n).2
  have := Module.finite_of_finrank_eq_succ e
  have b : finrank ℂ_[p] (TwistedCoboundaries (χ.comp j)) = 1 := finrank_span_singleton fun o => n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun o y))
  have := finrank_map_add_finrank_inf_ker₂ (ContinuousTwistedCocycles (χ.comp j)) (TwistedCoboundaries (χ.comp j)).mkQ
  rw [ker_mkQ, inf_eq_right.2 (s2 χ c).2.1] at this
  exact ⟨‹_›, b, by omega⟩
include fv s1 ho ir
theorem exists_step_not_mem_coboundaries : ∃ i, holdsOffThinPairs fun δ π => ∃ c ∈ ContinuousTwistedCocycles (π.comp j), t i δ π c ∉ TwistedCoboundaries ((δ * π).comp j) := by
  have := fv.1
  obtain ⟨_, d1, -⟩ := finrank_coboundaries_and_cohomology s s2 c n
  obtain ⟨⟨⟨k, D, ι⟩, a1, a2⟩, x, m, o⟩ := exists_apply_not_mem_of_isIrreducibleBetween (s2 χ c).2.1 (by rw [d1, ((s2 χ c).2.2 n).2]; omega) ir
  have f2 := (hasFreeFiniteRankHomology_prod_and_pi fv fv).1
  have q := stepOperatorProduct_apply_mem j t ContinuousTwistedCocycles (ι := ι) (m := k + 2) (fun i l => (((a2 i).2 (l.trans (by simp))).2 _).1) x m
  have c' : Continuous ((∏ i ∈ range (k + 2), D i) * χ :) := (continuous_prod_range_character D _ fun i => (a2 i).1).mul c
  have a3 := a2 (k + 2)
  have a4 := mul_comp_eq_of_comp_eq_one a1 χ
  simp only [stepOperatorProduct, reverseOrderedProduct_succ _ (k + 2), End.mul_apply, prod_range_succ_mul_character D χ (k + 2)] at o q a3 a4
  generalize (∏ i ∈ range (k + 2), D i) * χ = π at o q a3 a4 c'
  obtain ⟨i, y, z⟩ : ∃ i y, coboundaryDefiningForm ((D (k + 2) * π).comp j) y (t (ι (k + 2)) (D (k + 2)) π (s i π)) ≠ 0 := by
    by_contra! z
    rw [a4] at z
    exact o ((span_le (p := (TwistedCoboundaries (χ.comp j)).comap (t (ι (k + 2)) (D (k + 2)) π))).2 (Set.range_subset_iff.2 fun i => mem_coboundaries_of_coboundaryDefiningForm_eq_zero n _ (z i)) (((s2 _ c').2.2 (a3.2 (by simp)).1).1 q))
  exact ⟨ι (k + 2), _, coboundaryDefiningForm_mem_boundedFunctions (χ := fun Ψ : Pt p (U × U) => (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)).comp j) (fun y => (isAffineDiscMap_comp_inl.ml isAffineDiscMap_comp_inr).bf f2 (character_apply_mem_boundedFunctions (j y))) (ho _ _ _ f2 isAffineDiscMap_comp_inl isAffineDiscMap_comp_inr (ι (k + 2)) _ fun y => isAffineDiscMap_comp_inr.bf f2 (s1 i y)) y,
    ⟨(D (k + 2)).coprod π, trivial, a3.1.fst'.mul c'.snd', by simpa only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr, Function.comp_apply] using z⟩, fun Ψ _ d z => ⟨_, (s2 _ (isAffineDiscMap_comp_inr.ct d)).1 i, fun o => z (coboundaryDefiningForm_eq_zero_of_mem _ y _ o)⟩⟩
omit c n ir in
theorem isIrreducibleBetween_coboundaries_cocycles {V J : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) {D : J → ℕ → Pt p V → Pt p U} (h : ∀ l i, isAffineDiscMap (D l i)) (ι : J → ℕ → I) (k : J → ℕ) (a : Fin ((m + 2) * (m + 2)) → List J)
    (b : Fin ((m + 2) * (m + 2)) → S₀ × O × O) {Ψ : Pt p V} (c' : Continuous Ψ) (c : Continuous χ) (dt : (Matrix.of fun i l => coboundaryDefiningForm (χ.comp j) (b i).2 (((a l).map fun l => stepOperatorProduct t (D l · Ψ) (ι l) χ (k l)).prod (s (b i).1 χ))).det ≠ 0) :
    holdsOffThinPairs fun Ψ (χ : Pt p U) => χ.comp j ≠ 1 → ∀ w : J → _, (w = fun l => stepOperatorProduct t (D l · Ψ) (ι l) χ (k l)) → (∀ l, ∀ x ∈ ContinuousTwistedCocycles (χ.comp j), w l x ∈ ContinuousTwistedCocycles (χ.comp j)) → (∀ l, ∀ x ∈ TwistedCoboundaries (χ.comp j), w l x ∈ TwistedCoboundaries (χ.comp j)) →
      isIrreducibleBetween (TwistedCoboundaries (χ.comp j)) (ContinuousTwistedCocycles (χ.comp j)) w := by
  have := fv.1
  have f2 := (hasFreeFiniteRankHomology_prod_and_pi f fv).1
  have wo : ∀ l, preservesBoundedSections fun Ψ : Pt p (V × U) => stepOperatorProduct t (D l · (Ψ.comp (.inl _ _))) (ι l) (Ψ.comp (.inr _ _)) (k l) := fun l =>
    preservesBoundedSections_reverseOrderedProduct (fun i => ho _ _ _ f2 (h l i).c1 ((isAffineDiscMap_prod (range i) fun r => (h l r).c1).ml isAffineDiscMap_comp_inr) (ι l i)) (k l)
  have q := fun i l => coboundaryDefiningForm_mem_boundedFunctions (χ := fun Ψ : Pt p (V × U) => (Ψ.comp (.inr _ _)).comp j) (fun y => isAffineDiscMap_comp_inr.bf f2 (character_apply_mem_boundedFunctions (j y))) (preservesBoundedSections_list_prod wo (a l) (fun Ψ => s (b i).1 (Ψ.comp (.inr _ _))) fun y => isAffineDiscMap_comp_inr.bf f2 (s1 (b i).1 y)) (b i).2
  refine ⟨_, det_mem_boundedFunctions (M := fun Ψ => .of fun i l => _) q, ⟨Ψ.coprod χ, trivial, c'.fst'.mul c.snd', ?_⟩, fun Ψ _ d z n w o h1 h2 => ?_⟩
  · simp only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]
    exact dt
  · obtain ⟨_, -, d2⟩ := finrank_coboundaries_and_cohomology s s2 (isAffineDiscMap_comp_inr.ct d) n
    subst o
    exact (isIrreducibleBetween_iff_det_ne_zero p (s2 _ (isAffineDiscMap_comp_inr.ct d)).2.1 h1 h2 _ (s2 _ (isAffineDiscMap_comp_inr.ct d)).1 _ (coboundaryDefiningForm_eq_zero_of_mem _) d2).2 a b z
include hζ
theorem g7_A2 : ∃ (J S : Type) (_ : Fintype S) (c : J → ℕ → S) (k : J → ℕ) (ι : S → I) (D : S → Pt p (S → U) → Pt p U), (∀ s : S, ∃ s', s ≠ s') ∧ (∀ s, isAffineDiscMap (D s) ∧
      ∀ s', s ≠ s' → ∀ a b : Pt p U, Continuous a → Continuous b → ∃ Ψ : Pt p (S → U), Continuous Ψ ∧ D s Ψ = a ∧ D s' Ψ = b) ∧ (∀ Ψ l, (∏ i ∈ range (k l), D (c l i) Ψ).comp j = 1) ∧ holdsOffThinPairs fun Ψ (χ : Pt p U) => χ.comp j ≠ 1 →
        ∀ w : J → _, (w = fun l => stepOperatorProduct t (fun i => D (c l i) Ψ) (fun i => ι (c l i)) χ (k l)) → (∀ l, ∀ x ∈ ContinuousTwistedCocycles (χ.comp j), w l x ∈ ContinuousTwistedCocycles (χ.comp j)) → (∀ l, ∀ x ∈ TwistedCoboundaries (χ.comp j), w l x ∈ TwistedCoboundaries (χ.comp j)) → isIrreducibleBetween (TwistedCoboundaries (χ.comp j)) (ContinuousTwistedCocycles (χ.comp j)) w := by
  have := fv.1
  obtain ⟨_, -, d2⟩ := finrank_coboundaries_and_cohomology s s2 c n
  have wz : ∀ a : characterLoop j t χ, (∀ x ∈ ContinuousTwistedCocycles (χ.comp j), stepOperatorProduct t a.1.2.1 a.1.2.2 χ (a.1.1 + 3) x ∈ ContinuousTwistedCocycles (χ.comp j)) ∧ ∀ x ∈ TwistedCoboundaries (χ.comp j), stepOperatorProduct t a.1.2.1 a.1.2.2 χ (a.1.1 + 3) x ∈ TwistedCoboundaries (χ.comp j) := fun a => by
    have u := stepOperatorProduct_apply_mem j t ContinuousTwistedCocycles (ι := a.1.2.2) fun i l => (((a.2.2 i).2 l).2 _).1
    have v := stepOperatorProduct_apply_mem j t TwistedCoboundaries (ι := a.1.2.2) fun i l => (((a.2.2 i).2 l).2 _).2
    rw [mul_comp_eq_of_comp_eq_one a.2.1] at u v
    exact ⟨u, v⟩
  obtain ⟨a, b, dt⟩ := (isIrreducibleBetween_iff_det_ne_zero p (s2 χ c).2.1 (fun a => (wz a).1) (fun a => (wz a).2) (s · χ) (s2 χ c).1 (coboundaryDefiningForm (χ.comp j)) (coboundaryDefiningForm_eq_zero_of_mem _) d2).1 ((s2 χ c).2.2 n).1 (mem_coboundaries_of_coboundaryDefiningForm_eq_zero n) ir
  obtain ⟨J, _, e, a, rfl⟩ : ∃ (J : Type) (_ : Fintype J) (e : J → characterLoop j t χ) (a' : _ → List J), a = fun i => (a' i).map e :=
    ⟨Σ i, Fin (a i).length, inferInstance, fun l => (a l.1).get l.2, fun i => .ofFn fun l => ⟨i, l⟩, funext fun i => by rw [List.map_ofFn]; exact (List.ofFn_get _).symm⟩
  obtain ⟨K, hK⟩ := (Set.finite_range fun l => (e l).1.1).bddAbove
  replace hK : ∀ l, (e l).1.1 + 3 ≤ K + 3 := fun l => Nat.add_le_add_right (hK ⟨l, rfl⟩) 3
  obtain ⟨D, da, db, on⟩ := exists_step_families_with_given_products _ hK _ fun l => (hζ _ (e l).2.1).1
  have md : ∀ l, ∀ i < (e l).1.1 + 3, (Fin.ofNat (K + 3) i).1 = i := fun l i o => Nat.mod_eq_of_lt (o.trans_le (hK l))
  refine ⟨J, J × Fin (K + 3), inferInstance, fun l i => (l, .ofNat _ i), fun l => (e l).1.1 + 3, fun s => (e s.1).1.2.2 s.2, D, fun s => (exists_ne s.2).elim fun i o => ⟨(s.1, i), fun q => o (congrArg Prod.snd q).symm⟩, da,
    fun Ψ l => by rw [db]; exact (e l).2.1, ?_⟩
  obtain ⟨Ψ, f, g⟩ := on (fun s => (e s.1).1.2.1 s.2) (fun s => ((e _).2.2 _).1) fun l => Finset.prod_congr rfl fun i o => by rw [md l i (Finset.mem_range.1 o)]
  refine isIrreducibleBetween_coboundaries_cocycles fv s s1 s2 ho ((hasFreeFiniteRankHomology_prod_and_pi fv fv).2 _) (D := fun l i => D (l, .ofNat _ i)) (fun l i => (da _).1) _ _ a b f c ?_
  have w0 : (fun l => stepOperatorProduct t (fun i => D (l, .ofNat _ i) Ψ) (fun i => (e l).1.2.2 (Fin.ofNat (K + 3) i)) χ ((e l).1.1 + 3)) = (fun a : characterLoop j t χ => stepOperatorProduct t a.1.2.1 a.1.2.2 χ (a.1.1 + 3)) ∘ e := funext fun l => by
    simp only [g]
    exact reverseOrderedProduct_congr fun i o => by beta_reduce; rw [md l i o, Finset.prod_congr rfl fun r q => by rw [md l r ((Finset.mem_range.1 q).trans o)]]
  simpa only [w0, List.map_map] using dt
end ProPGrothendieck.VirtuallySolubleAction
