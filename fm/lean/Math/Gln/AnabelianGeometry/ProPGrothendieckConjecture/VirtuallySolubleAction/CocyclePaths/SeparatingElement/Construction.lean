import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : Type}
variable (p V) in
abbrev cyE : Type := End ℂ_[p] (V → ℂ_[p]) × End ℂ_[p] (V × V → ℂ_[p])
variable (p) in
def precompositionPair (k : V → V) : cyE p V := (LinearMap.funLeft _ _ k, LinearMap.funLeft _ _ (Prod.map k k))
variable (p) in
def cyA (N : Set (V → V)) : Submodule ℂ_[p] (cyE p V) := span _ (precompositionPair p '' N)
def cyT : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V × V → ℂ_[p] :=
  LinearMap.mk₂ _ (fun v c z => v z.1 * c z.2) (fun _ _ _ => funext fun _ => add_mul ..) (fun _ _ _ => funext fun _ => mul_assoc ..) (fun _ _ _ => funext fun _ => mul_add ..) fun _ _ _ => funext fun _ => mul_left_comm ..
variable {N : Set (V → V)} {a e : cyE p V}
theorem linearCombination_precompositionPair_apply (b : (V → V) →₀ ℂ_[p]) : (∀ c, (Finsupp.linearCombination _ (precompositionPair p) b).1 c = b.sum fun k t => t • c ∘ k) ∧ ∀ v c, (Finsupp.linearCombination _ (precompositionPair p) b).2 (cyT v c) = b.sum fun k t => t • cyT (v ∘ k) (c ∘ k) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, LinearMap.sum_apply]
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem mem_precompositionPairSpan_iff : a ∈ cyA p N ↔ ∃ b : (V → V) →₀ ℂ_[p], ↑b.support ⊆ N ∧ Finsupp.linearCombination _ (precompositionPair p) b = a := Finsupp.mem_span_image_iff_linearCombination _
theorem fst_apply_mem_of_precomposition_stable (m : a ∈ cyA p N) {W : Submodule ℂ_[p] (V → ℂ_[p])} (h : ∀ k ∈ N, ∀ c ∈ W, c ∘ k ∈ W) {c} (n : c ∈ W) : a.1 c ∈ W := by
  obtain ⟨b, s, rfl⟩ := mem_precompositionPairSpan_iff.1 m
  rw [(linearCombination_precompositionPair_apply b).1]
  exact sum_mem fun k o => smul_mem _ _ (h k (s o) c n)
theorem snd_tensor_slice_mem_of_precomposition_stable (m : a ∈ cyA p N) {W : Submodule ℂ_[p] (V → ℂ_[p])} (h : ∀ k ∈ N, ∀ c ∈ W, c ∘ k ∈ W) {c} (n : c ∈ W) (v y) : (fun x => a.2 (cyT c v) (x, y)) ∈ W ∧ (fun x => a.2 (cyT v c) (y, x)) ∈ W := by
  induction m using span_induction with
  | mem _ o =>
    obtain ⟨k, o, rfl⟩ := o
    exact ⟨by convert smul_mem _ (v (k y)) (h k o c n) using 1; exact funext fun _ => mul_comm .., smul_mem _ (v (k y)) (h k o c n)⟩
  | zero => exact ⟨zero_mem _, zero_mem _⟩
  | add _ _ _ _ s t => exact ⟨add_mem s.1 t.1, add_mem s.2 t.2⟩
  | smul r _ _ s => exact ⟨smul_mem _ r s.1, smul_mem _ r s.2⟩
theorem precompositionPair_apply_of_invariant (m : a ∈ cyA p N) {f : V → ℂ_[p]} (h : ∀ k ∈ N, ∀ y, f (k y) = f y) (c x y) : a.2 (cyT f c) (x, y) = f x * a.1 c y ∧ a.2 (cyT c f) (x, y) = a.1 c x * f y ∧ a.1 (c * f) x = a.1 c x * f x := by
  induction m using span_induction with
  | mem _ o =>
    obtain ⟨k, o, rfl⟩ := o
    exact ⟨congrArg (· * c (k y)) (h k o x), congrArg (c (k x) * ·) (h k o y), congrArg (c (k x) * ·) (h k o x)⟩
  | zero => simp
  | add _ _ _ _ s t => simp [s, t, mul_add, add_mul]
  | smul r _ _ s => simp [s, mul_assoc, mul_left_comm]
variable [Group V] [TopologicalSpace V] {ψ χ : Pt p V} {v c s : V → ℂ_[p]}
variable (p V) in
def continuousFunctionSubmodule₂ : Submodule ℂ_[p] (V → ℂ_[p]) := ⟨⟨⟨{f | Continuous f}, Continuous.add⟩, continuous_const⟩, fun _ _ => continuous_const.mul⟩
def cyL (ω : Pt p V) : (V → ℂ_[p]) →ₗ[ℂ_[p]] V × V → ℂ_[p] := ⟨⟨fun s z => s (z.1 * z.2) - s z.1 - ω z.1 * s z.2, fun _ _ => funext fun _ => by simp; ring⟩, fun _ _ => funext fun _ => by simp; ring⟩
def twistedProductBilinear (χ : Pt p V) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V × V → ℂ_[p] := cyT ∘ₗ LinearMap.mulRight _ ⇑χ
theorem Pr_iff_continuous_and_cyL_eq : IsCupProductPrimitive₂ ψ χ v c s ↔ s ∈ continuousFunctionSubmodule₂ p V ∧ cyL (ψ * χ) s = twistedProductBilinear χ v c := and_congr_right fun _ =>
  ⟨fun h => funext fun z => show s (z.1 * z.2) - s z.1 - ψ z.1 * χ z.1 * s z.2 = v z.1 * χ z.1 * c z.2 by rw [h]; ring, fun h x y => by
    have : s (x * y) - s x - ψ x * χ x * s y = v x * χ x * c y := congrFun h (x, y)
    linear_combination this⟩
theorem mem_cocycles_iff_continuous_and_eq_zero : s ∈ ContinuousTwistedCocycles ψ ↔ s ∈ continuousFunctionSubmodule₂ p V ∧ cyL ψ s = 0 := mem_Zc_iff_continuous_cocycle.trans (and_congr_right fun _ =>
  ⟨fun h => funext fun z => show s (z.1 * z.2) - s z.1 - ψ z.1 * s z.2 = 0 by rw [h]; ring, fun h x y => by
    have : s (x * y) - s x - ψ x * s y = 0 := congrFun h (x, y)
    linear_combination this⟩)
theorem sub_mem_cocycles_of_isCupProductPrimitive {s'} (h : IsCupProductPrimitive₂ ψ χ v c s) (h' : IsCupProductPrimitive₂ ψ χ v c s') : s - s' ∈ ContinuousTwistedCocycles (ψ * χ) := mem_cocycles_iff_continuous_and_eq_zero.2 ⟨sub_mem (Pr_iff_continuous_and_cyL_eq.1 h).1 (Pr_iff_continuous_and_cyL_eq.1 h').1, by rw [map_sub, (Pr_iff_continuous_and_cyL_eq.1 h).2, (Pr_iff_continuous_and_cyL_eq.1 h').2, sub_self]⟩
theorem coboundaries_le_cocycles₂ (h : Continuous ψ) : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := span_le.2 (by rintro _ rfl; exact mem_Zc_iff_continuous_cocycle.2 ⟨h.sub continuous_const, fun u v => by rw [map_mul]; ring⟩)
variable (p N) in
def isCharacterFixingMonoid : Prop := id ∈ N ∧ ∀ k ∈ N, (∀ k' ∈ N, k ∘ k' ∈ N) ∧ Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ φ : Pt p V, Continuous φ → ∀ y, φ (k y) = φ y
variable (ψ χ) in
def killsCocyclePairs (a : cyE p V) : Prop := ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, a.2 (cyT v c) = 0
variable (N ψ χ) in
def killsPairsAndProductCocycles (a : cyE p V) : Prop := a ∈ cyA p N ∧ (∀ c ∈ ContinuousTwistedCocycles (ψ * χ), a.1 c = 0) ∧ killsCocyclePairs ψ χ a
variable (N ψ χ) in
def hasSeparatingElement : Prop := ∃ e ∈ cyA p N, (∀ c ∈ ContinuousTwistedCocycles (ψ * χ), e.1 c - c ∈ TwistedCoboundaries (ψ * χ)) ∧ killsCocyclePairs ψ χ e
theorem mem_directionSteps_iff {T} : T ∈ DirectionSteps N ψ χ v ↔ ∃ a, killsPairsAndProductCocycles N ψ χ a ∧ ∀ c ∈ ContinuousTwistedCocycles χ, ∀ s, IsCupProductPrimitive₂ ψ χ v c s → T c = a.1 s := by
  have k : ∀ b : (V → V) →₀ ℂ_[p], killsCocyclePairs ψ χ (Finsupp.linearCombination _ (precompositionPair p) b) ↔ ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ x y, (b.sum fun k a => a * (v (k x) * c (k y))) = 0 := fun b => by
    simp only [killsCocyclePairs, (linearCombination_precompositionPair_apply b).2, funext_iff, Prod.forall, Finsupp.sum, Finset.sum_apply]
    rfl
  refine ⟨fun ⟨b, ⟨m, n⟩, h⟩ => ⟨_, ⟨mem_precompositionPairSpan_iff.2 ⟨b, m.1, rfl⟩, fun c o => ((linearCombination_precompositionPair_apply b).1 c).trans (m.2 c o), (k b).2 n⟩, fun c o s q => (h c o s q).trans ((linearCombination_precompositionPair_apply b).1 s).symm⟩, fun ⟨a, m, h⟩ => ?_⟩
  obtain ⟨b, n, rfl⟩ := mem_precompositionPairSpan_iff.1 m.1
  exact ⟨b, ⟨⟨n, fun c o => ((linearCombination_precompositionPair_apply b).1 c).symm.trans (m.2.1 c o)⟩, (k b).1 m.2.2⟩, fun c o s q => (h c o s q).trans ((linearCombination_precompositionPair_apply b).1 s)⟩
variable (hN : isCharacterFixingMonoid p N)
include hN
theorem mul_mem_precompositionPairSpan (m : a ∈ cyA p N) (n : e ∈ cyA p N) : a * e ∈ cyA p N := by
  have := mul_mem_mul m n
  rw [cyA, span_mul_span] at this
  refine span_mono ?_ this
  rintro _ ⟨_, ⟨k, o, rfl⟩, _, ⟨k', o', rfl⟩, rfl⟩
  exact ⟨k' ∘ k, (hN.2 k' o').1 k o, rfl⟩
theorem one_mem_precompositionPairSpan : 1 ∈ cyA p N := subset_span ⟨id, hN.1, rfl⟩
theorem cocycle_comp_mem_cocycles (h : Continuous ψ) : ∀ k ∈ N, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k ∈ ContinuousTwistedCocycles ψ := fun k m c n =>
  mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 n).1.comp (hN.2 k m).2.1, fun u v => by simp only [Function.comp, (hN.2 k m).2.2.1, (mem_Zc_iff_continuous_cocycle.1 n).2, (hN.2 k m).2.2.2 ψ h]⟩
theorem character_sub_one_apply_invariant (h : Continuous ψ) : ∀ k ∈ N, ∀ y, (⇑ψ - 1 :) (k y) = (⇑ψ - 1 :) y := fun k m y => congrArg (· - 1) ((hN.2 k m).2.2.2 ψ h y)
variable (cψ : Continuous ψ) (cχ : Continuous χ)
include cψ cχ
theorem Pr_comp_of_mem (h : IsCupProductPrimitive₂ ψ χ v c s) {k} (m : k ∈ N) : IsCupProductPrimitive₂ ψ χ (v ∘ k) (c ∘ k) (s ∘ k) :=
  ⟨h.1.comp (hN.2 k m).2.1, fun x y => by simp only [Function.comp, (hN.2 k m).2.2.1, h.2, (hN.2 k m).2.2.2 ψ cψ, (hN.2 k m).2.2.2 χ cχ]⟩
theorem apply_mem_cocycles_of_Pr (m : a ∈ cyA p N) (h : IsCupProductPrimitive₂ ψ χ v c s) (o : a.2 (cyT v c) = 0) : a.1 s ∈ ContinuousTwistedCocycles (ψ * χ) := by
  obtain ⟨b, n, rfl⟩ := mem_precompositionPairSpan_iff.1 m
  refine mem_cocycles_iff_continuous_and_eq_zero.2 ⟨fst_apply_mem_of_precomposition_stable m (fun k q _ r => Continuous.comp r (hN.2 k q).2.1) h.1, funext fun z => ?_⟩
  rw [(linearCombination_precompositionPair_apply b).2] at o
  have := congrArg (χ z.1 * · z) o
  simp only [(linearCombination_precompositionPair_apply b).1, Finsupp.sum, map_sum, map_smul, Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero] at this ⊢
  refine (Finset.sum_congr rfl fun k q => ?_).trans this
  rw [(Pr_iff_continuous_and_cyL_eq.1 (Pr_comp_of_mem hN cψ cχ h (n q))).2]
  show b k * (v (k z.1) * χ z.1 * c (k z.2)) = χ z.1 * (b k * (v (k z.1) * c (k z.2)))
  ring
theorem separatingElement_sq (x : hasSeparatingElement N ψ χ) (n1 : ψ ≠ 1) (n2 : χ ≠ 1) (ex : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∃ s, IsCupProductPrimitive₂ ψ χ v c s) {A C D} (hA : A ≤ ContinuousTwistedCocycles ψ) (hC : C ≤ ContinuousTwistedCocycles χ) (hD : TwistedCoboundaries (ψ * χ) ≤ D)
    (h : ∀ a, killsPairsAndProductCocycles N ψ χ a → ∀ v ∈ A, ∀ c ∈ C, ∀ s, IsCupProductPrimitive₂ ψ χ v c s → a.1 s ∈ D) : HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D := by
  obtain ⟨e, m, e3, ek⟩ := x
  have b1 := coboundaries_le_cocycles₂ cψ (sub_one_mem_coboundaries₂ ψ)
  have b2 := coboundaries_le_cocycles₂ cχ (sub_one_mem_coboundaries₂ χ)
  obtain ⟨y1, n1⟩ := DFunLike.ne_iff.1 n1
  obtain ⟨y2, n2⟩ := DFunLike.ne_iff.1 n2
  have e2 : ∀ c ∈ ContinuousTwistedCocycles χ, e.1 c = 0 := fun c o => funext fun y => (mul_eq_zero.1 ((precompositionPair_apply_of_invariant m (character_sub_one_apply_invariant hN cψ) c y1 y).1.symm.trans (congrFun (ek _ b1 c o) _))).resolve_left (sub_ne_zero.2 n1)
  have e1 : ∀ v ∈ ContinuousTwistedCocycles ψ, e.1 (v * χ) = 0 := fun c o => funext fun y => by
    rw [(precompositionPair_apply_of_invariant m (fun k q => (hN.2 k q).2.2.2 χ cχ) c y y).2.2, (mul_eq_zero.1 ((precompositionPair_apply_of_invariant m (character_sub_one_apply_invariant hN cχ) c y y2).2.1.symm.trans (congrFun (ek c o _ b2) _))).resolve_right (sub_ne_zero.2 n2), zero_mul]
    rfl
  have eb : ∀ c ∈ TwistedCoboundaries (ψ * χ), e.1 c = 0 := fun c o => by
    obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 o
    rw [show ⇑(ψ * χ) - 1 = (⇑ψ - 1) * χ + (⇑χ - 1) from funext fun y => by simp; ring, map_smul, map_add, e1 _ b1, e2 _ b2, add_zero, smul_zero]
  have p2 : ∀ v ∈ ContinuousTwistedCocycles ψ, IsCupProductPrimitive₂ ψ χ v (⇑χ - 1) (v * χ) := fun v o => ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.mul cχ, fun x y => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2]; ring⟩
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one ℂ_[p] (show ⇑χ - 1 ≠ 0 from fun o => n2 (sub_eq_zero.1 (congrFun o y2)))
  obtain ⟨T, hT⟩ := exists_bilinear_section (twistedProductBilinear χ) (cyL (ψ * χ)) (continuousFunctionSubmodule₂ p V) (fun v o c o' => (ex v o c o').imp fun _ => Pr_iff_continuous_and_cyL_eq.1) (zero_mem _) b2 0 l 0 (LinearMap.mulRight _ ⇑χ) (fun _ _ _ => by simp) (fun v o => Pr_iff_continuous_and_cyL_eq.1 (p2 v o)) hl
  replace hT : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, IsCupProductPrimitive₂ ψ χ v c (T v c) := fun v o c o' => Pr_iff_continuous_and_cyL_eq.2 (hT v o c o').1
  let S := T.compr₂ (1 - e.1)
  have hS : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ s, IsCupProductPrimitive₂ ψ χ v c s → S v c - (s - e.1 s) ∈ TwistedCoboundaries (ψ * χ) := fun v o c o' s q => by
    convert neg_mem (e3 _ (sub_mem_cocycles_of_isCupProductPrimitive (hT v o c o') q)) using 1
    simp only [S, LinearMap.compr₂_apply, LinearMap.sub_apply, End.one_apply, map_sub]
    abel
  have s2 : ∀ v ∈ ContinuousTwistedCocycles ψ, S v (⇑χ - 1) - v * χ ∈ TwistedCoboundaries (ψ * χ) := fun v o => by simpa only [e1 v o, sub_zero] using hS v o _ b2 _ (p2 v o)
  refine ⟨S, fun v o c o' => ?_⟩
  have q := hT v (hA o) c (hC o')
  have z := mem_cocycles_iff_continuous_and_eq_zero.1 (apply_mem_cocycles_of_Pr hN cψ cχ m q (ek v (hA o) c (hC o')))
  refine ⟨Pr_iff_continuous_and_cyL_eq.2 ⟨sub_mem (Pr_iff_continuous_and_cyL_eq.1 q).1 z.1, (map_sub _ _ _).trans (by rw [z.2, sub_zero]; exact (Pr_iff_continuous_and_cyL_eq.1 q).2)⟩, ?_, by rintro rfl; exact s2 v (hA o), fun k n => mem_inf.2 ⟨?_, ?_⟩⟩
  · rintro rfl -
    simpa only [map_neg, e2 c (hC o'), neg_zero, sub_zero, sub_neg_eq_add] using hS _ b1 c (hC o') (-c) ⟨(mem_Zc_iff_continuous_cocycle.1 (hC o')).1.neg, fun x y => by simp [(mem_Zc_iff_continuous_cocycle.1 (hC o')).2]; ring⟩
  · have kA : precompositionPair p k ∈ cyA p N := subset_span ⟨k, n, rfl⟩
    have uA := sub_mem (mul_mem_precompositionPairSpan hN kA m) (mul_mem_precompositionPairSpan hN m kA)
    have uK : killsCocyclePairs ψ χ (precompositionPair p k * e - e * precompositionPair p k) := fun v o c o' => by
      show (precompositionPair p k).2 (e.2 _) - e.2 (cyT (v ∘ k) (c ∘ k)) = 0
      rw [ek v o c o', ek _ (cocycle_comp_mem_cocycles hN cψ k n v o) _ (cocycle_comp_mem_cocycles hN cχ k n c o'), map_zero, sub_zero]
    have := h _ ⟨mul_mem_precompositionPairSpan hN m uA, fun c o => eb _ (by
      convert sub_mem (e3 c o) (e3 _ (cocycle_comp_mem_cocycles hN (cψ.mul cχ) k n c o)) using 1
      rw [← comp_eq_self_of_mem_bc ((hN.2 k n).2.2.2 _ (cψ.mul cχ)) (e3 c o)]
      exact (sub_sub_sub_cancel_right _ _ (c ∘ k)).symm), fun v o c o' => (congrArg e.2 (uK v o c o')).trans (map_zero _)⟩ v o c o' _ q
    convert add_mem (hD (hS _ (cocycle_comp_mem_cocycles hN cψ k n v (hA o)) _ (cocycle_comp_mem_cocycles hN cχ k n c (hC o')) _ (Pr_comp_of_mem hN cψ cχ q n))) (sub_mem this (hD (e3 _ (apply_mem_cocycles_of_Pr hN cψ cχ uA q (uK v (hA o) c (hC o')))))) using 1
    show _ - (T v c ∘ k - e.1 (T v c) ∘ k) = _ + (e.1 ((precompositionPair p k * e - e * precompositionPair p k).1 (T v c)) - (_ - (e.1 (T v c) ∘ k - e.1 (T v c ∘ k))))
    abel
  · split_ifs with r
    · rw [comp_eq_self_of_mem_bc ((hN.2 k n).2.2.2 _ cχ) r]
      obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 r
      convert smul_mem _ t (sub_mem (s2 _ (cocycle_comp_mem_cocycles hN cψ k n v (hA o))) (s2 v (hA o))) using 1
      rw [← comp_eq_self_of_mem_bc ((hN.2 k n).2.2.2 _ (cψ.mul cχ)) (s2 v (hA o)), map_smul, map_smul]
      exact funext fun y => by simp [(hN.2 k n).2.2.2 χ cχ, -map_sub]; ring
    · trivial
theorem hasSeparatingElement_of_kills_cocycles {Y} (f : TensorHasNoCommonConstituent N ψ χ Y) (hY : ContinuousTwistedCocycles χ ≤ Y) (m : e ∈ cyA p N) (e1 : ∀ c ∈ ContinuousTwistedCocycles ψ, e.1 c = 0) (e2 : ∀ c ∈ ContinuousTwistedCocycles χ, e.1 c = 0) (e3 : ∀ c ∈ ContinuousTwistedCocycles (ψ * χ), e.1 c - c ∈ TwistedCoboundaries (ψ * χ)) : hasSeparatingElement N ψ χ := by
  obtain ⟨b, ⟨n, b3⟩, f⟩ := f
  refine ⟨_, mul_mem_precompositionPairSpan hN m (sub_mem (one_mem_precompositionPairSpan hN) (mem_precompositionPairSpan_iff.2 ⟨b, n, rfl⟩)), fun c o => ?_, fun v o c o' => funext fun z => ?_⟩
  · convert sub_mem (e3 _ (sub_mem o (coboundaries_le_cocycles₂ (cψ.mul cχ) (b3 c o)))) (b3 c o) using 1
    rw [← (linearCombination_precompositionPair_apply b).1, sub_sub, sub_add_cancel]
    rfl
  obtain ⟨π, h⟩ := (ContinuousTwistedCocycles ψ).subtype.exists_leftInverse_of_injective (ker_subtype _)
  obtain ⟨π', h'⟩ := (ContinuousTwistedCocycles χ).subtype.exists_leftInverse_of_injective (ker_subtype _)
  replace h : ∀ v ∈ ContinuousTwistedCocycles ψ, (π v).1 = v := fun v o => congrArg Subtype.val (LinearMap.congr_fun h ⟨v, o⟩)
  replace h' : ∀ v ∈ ContinuousTwistedCocycles χ, (π' v).1 = v := fun v o => congrArg Subtype.val (LinearMap.congr_fun h' ⟨v, o⟩)
  let S := (cyT.compr₂ (LinearMap.proj z ∘ₗ e.2)).compl₁₂ ((ContinuousTwistedCocycles ψ).subtype ∘ₗ π) ((ContinuousTwistedCocycles χ).subtype ∘ₗ π')
  have hS : ∀ v c, S v c = e.2 (cyT (π v).1 (π' c).1) z := fun _ _ => rfl
  have := f S (LinearMap.ext fun c => by rw [hS, h _ (coboundaries_le_cocycles₂ cψ (sub_one_mem_coboundaries₂ ψ)), (precompositionPair_apply_of_invariant m (character_sub_one_apply_invariant hN cψ) _ z.1 z.2).1, e2 _ (π' c).2]; simp)
    (LinearMap.ext fun c => by rw [LinearMap.flip_apply, hS, h' _ (coboundaries_le_cocycles₂ cχ (sub_one_mem_coboundaries₂ χ)), (precompositionPair_apply_of_invariant m (character_sub_one_apply_invariant hN cχ) _ z.1 z.2).2.1, e1 _ (π c).2]; simp) v o c (hY o')
  show e.2 (cyT v c - (Finsupp.linearCombination _ (precompositionPair p) b).2 _) z = 0
  rw [hS, h v o, h' c o'] at this
  rw [map_sub, Pi.sub_apply, ← this, (linearCombination_precompositionPair_apply b).2, Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_apply, sub_eq_zero]
  exact Finset.sum_congr rfl fun k q => by rw [hS, h _ (cocycle_comp_mem_cocycles hN cψ k (n q) v o), h' _ (cocycle_comp_mem_cocycles hN cχ k (n q) c o'), map_smul]; rfl
end ProPGrothendieck.VirtuallySolubleAction
