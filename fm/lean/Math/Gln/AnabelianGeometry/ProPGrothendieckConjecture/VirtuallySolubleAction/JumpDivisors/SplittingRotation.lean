import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.NormalPartExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule MonoidHom
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V W : Type} [Group V] [Group W] {N : Set (V → V)} {ψ χ ω : Pt p V} {A C D : Submodule ℂ_[p] (V → ℂ_[p])} {M : Fa p V} {R : Pt p V → Prop}
def inverseCharacterByInversion (ψ : Pt p V) : Pt p V := ⟨⟨fun y => ψ y⁻¹, by simp⟩, fun x y => by simp [mul_comm]⟩
theorem jv_mul_self (ψ : Pt p V) : inverseCharacterByInversion ψ * ψ = 1 := MonoidHom.ext fun y => (map_mul ψ _ _).symm.trans (by simp)
theorem eq_jv_of_mul_eq_one (h : χ * ψ = 1) : χ = inverseCharacterByInversion ψ := left_inv_eq_right_inv h (mul_comm _ ψ ▸ jv_mul_self ψ)
theorem jv_jv₂ (ψ : Pt p V) : inverseCharacterByInversion (inverseCharacterByInversion ψ) = ψ := (eq_jv_of_mul_eq_one (mul_comm _ ψ ▸ jv_mul_self ψ)).symm
variable [TopologicalSpace V] [TopologicalSpace W]
variable (M) in
def jS : Type := {s : Pt p V → V → ℂ_[p] // (∀ y, (s · y) ∈ BoundedCharacterFunctions p V) ∧ (∀ χ : Pt p V, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ) ∧ HoldsOffThinSet fun χ => s χ ∈ M χ}
theorem one_mem_boundedFunctions : (1 : Pt p V → ℂ_[p]) ∈ BoundedCharacterFunctions p V := mem_boundedFunctions_congr (character_apply_mem_boundedFunctions 1) fun _ _ => (map_one _).symm
theorem saturation_eq_span_range_sections (b : ∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ) (ψ) : sat M ψ = span _ (Set.range fun s : jS M => s.1 ψ) := by
  refine le_antisymm (sup_le (span_le.2 ?_) (span_mono fun _ ⟨s, a, b, c, e⟩ => ⟨⟨s, a, b, c⟩, e.symm⟩)) (le_sup_of_le_right (span_mono fun _ ⟨s, e⟩ => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2, e.symm⟩))
  rintro _ rfl
  exact subset_span ⟨⟨fun ψ => ⇑ψ - 1, fun y => sub_mem (character_apply_mem_boundedFunctions y) one_mem_boundedFunctions, fun _ c => character_sub_one_mem_Zc c, Th_of_forall_continuous fun ψ c => b ψ c (sub_one_mem_coboundaries₂ ψ)⟩, rfl⟩
theorem coboundaries_le_of_sat_eq (h : sat M = M) (ψ) : TwistedCoboundaries ψ ≤ M ψ := h ▸ le_sup_left
theorem holdsOffThinSet_ne_one₂ (c : Continuous ψ) (n : ψ ≠ 1) : HoldsOffThinSet fun ψ : Pt p V => ψ ≠ 1 := let ⟨y, o⟩ := exists_apply_sub_one_ne_zero_of_ne_one n; ⟨_, sub_mem (character_apply_mem_boundedFunctions y) one_mem_boundedFunctions, ⟨ψ, trivial, c, o⟩, by rintro _ - - o rfl; simp at o⟩
theorem eq_zero_of_holdsOffThinSet_eq_zero [IsDomain (Br p V)] {φ} (m : φ ∈ BoundedCharacterFunctions p V) (h : HoldsOffThinSet (φ · = 0)) (c : Continuous ψ) : φ ψ = 0 := by_contra fun n =>
  let ⟨_, _, _, a⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain h (show HoldsOffThinSet (φ · ≠ 0) from ⟨φ, m, ⟨ψ, trivial, c, n⟩, fun _ _ _ => id⟩)); a.2 a.1
variable (p N) in
def IsCharacterFixingGroup : Prop := _root_.id ∈ N ∧ ∀ k ∈ N, ∃ g : MulAut V, ⇑g = k ∧ Continuous g ∧ ⇑g.symm ∈ N ∧ (∀ φ : Pt p V, Continuous φ → ∀ y, φ (g y) = φ y) ∧ ∀ k ∈ N, g ∘ k ∈ N
theorem IsCharacterFixingGroup.z (h : IsCharacterFixingGroup p N) (c : Continuous ψ) : IsStableCocycleSubmodule N ψ (ContinuousTwistedCocycles ψ) ∧ IsStableCocycleSubmodule N ψ (TwistedCoboundaries ψ) := by
  have : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := span_le.2 (by rintro _ rfl; exact character_sub_one_mem_Zc c)
  refine ⟨⟨this, le_rfl, fun k m u w => ?_⟩, le_rfl, this, fun k m u w => ?_⟩ <;> obtain ⟨g, rfl, g1, -, g3, -⟩ := h.2 k m
  · exact mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 w).1.comp g1, fun x y => by simp [(mem_continuousTwistedCocycles_iff₂.1 w).2, g3 ψ c]⟩
  · rwa [comp_eq_self_of_mem_bc (g3 ψ c) w]
theorem coboundaries_le_pq_of_mul_eq_one (c : Continuous ω) (e : χ * ω = 1) (d : D ≤ ContinuousTwistedCocycles χ) : TwistedCoboundaries ω ≤ pq ω D := span_le.2 (by
  rintro _ rfl
  have e := DFunLike.congr_fun e
  refine (mem_pq_iff_of_mul_eq_one e).2 ⟨character_sub_one_mem_Zc c, fun v m => ⟨v * ω, (mem_continuousTwistedCocycles_iff₂.1 (d m)).1.mul c, fun x y => ?_⟩⟩
  simp only [Pi.mul_apply, (mem_continuousTwistedCocycles_iff₂.1 (d m)).2, map_mul]; ring)
theorem IsCharacterFixingGroup.pq (h : IsCharacterFixingGroup p N) (c : Continuous ω) (c' : Continuous χ) (e : χ * ω = 1) (d : IsStableCocycleSubmodule N χ D) : IsStableCocycleSubmodule N ω (pq ω D) := ⟨coboundaries_le_pq_of_mul_eq_one c e d.2.1, fun _ m => (mem_pq_iff₂.1 m).1, fun k o u m => by
  rw [mem_pq_iff_of_mul_eq_one (DFunLike.congr_fun e)] at m ⊢
  refine ⟨(h.z c).1.2.2 k o u m.1, fun v n => ?_⟩
  obtain ⟨g, rfl, g1, g2, g3, -⟩ := h.2 k o
  obtain ⟨b, b1, b2⟩ := m.2 _ (d.2.2 _ g2 v n)
  exact ⟨b ∘ g, b1.comp g1, fun x y => by simp [b2, g3 _ c, g3 _ c']⟩⟩
theorem IsCharacterFixingGroup.sat (h : IsCharacterFixingGroup p N) (s : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ)) (c : Continuous ψ) : IsStableCocycleSubmodule N ψ (sat M ψ) := by
  refine ⟨le_sup_left, ?_, fun k o => ?_⟩ <;> rw [saturation_eq_span_range_sections fun ψ c => (s ψ c).1]
  · exact span_le.2 (by rintro _ ⟨t, rfl⟩; exact t.2.2.1 ψ c)
  · refine fun u m => funLeft_eq_comp k u ▸ mem_comap.1 (span_le.2 ?_ m)
    rintro _ ⟨t, rfl⟩
    exact subset_span ⟨⟨(t.1 · ∘ k), fun y => t.2.1 _, fun χ c => (h.z c).1.2.2 k o _ (t.2.2.1 χ c), holdsOffThinSubset_mono t.2.2.2 fun χ _ c => (s χ c).2.2 k o _⟩, rfl⟩
variable (p N) in
def SplittingRotationSymmetry : Prop := ∀ (ψ χ ω : Pt p V) A C D, Continuous ψ → Continuous χ → χ ≠ 1 → ω ≠ 1 → ψ * χ * ω = 1 → IsStableCocycleSubmodule N ψ A → IsStableCocycleSubmodule N χ C → IsStableCocycleSubmodule N (ψ * χ) D → HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D →
  (ψ ≠ 1 → HasInvariantPrimitives N χ ψ C (TwistedCoboundaries ψ) A D) ∧ HasInvariantPrimitives N ψ ω A (TwistedCoboundaries ω) (pq ω D) (pq (ψ * ω) C)
theorem IsCharacterFixingGroup.rt (h : IsCharacterFixingGroup p N) (s : SplittingRotationSymmetry p N) (c1 : Continuous ψ) (c2 : Continuous χ) (c3 : Continuous ω) (n1 : ψ ≠ 1) (n2 : χ ≠ 1) (n3 : ω ≠ 1) (e : ψ * χ * ω = 1) (a : IsStableCocycleSubmodule N ψ A) (c : IsStableCocycleSubmodule N χ C) (d : IsStableCocycleSubmodule N (ψ * χ) D)
    (q : HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D) : HasInvariantPrimitives N ω χ (VirtuallySolubleAction.pq ω D) (TwistedCoboundaries χ) C (VirtuallySolubleAction.pq (ω * χ) A) := mul_comm χ ω ▸
  (s χ ω ψ _ _ _ c2 c3 n3 n1 (by rw [← e]; ac_rfl) c (h.pq c3 (c1.mul c2) e d) (h.pq (c2.mul c3) c1 (mul_assoc ψ χ ω ▸ e) a)
    (s χ ψ ω _ _ _ c2 c1 n1 n3 (mul_comm ψ χ ▸ e) c a (mul_comm ψ χ ▸ d) ((s ψ χ ω _ _ _ c1 c2 n2 n3 e a c d q).1 n1)).2).1 n2
variable (ψ) in
def Gd : Prop := ∃ S, (IsPrimeDivisorOfDisc S ∨ S = Set.univ) ∧ IsGenericPointOf S ψ
theorem eq_zero_on_of_gp {S φ} (g : IsGenericPointOf S ψ) (m : φ ∈ BoundedCharacterFunctions p V) (o : φ ψ = 0) : ∀ χ ∈ S, Continuous χ → φ χ = 0 := fun χ a c => by_contra fun n => g.2.2 (φ · ≠ 0) ⟨φ, m, ⟨χ, a, c, n⟩, fun _ _ _ => id⟩ o
variable [IsTopologicalGroup V] [IsTopologicalGroup W]
theorem continuous_jv₂ (c : Continuous ψ) : Continuous (inverseCharacterByInversion ψ) := c.comp continuous_inv
omit [IsTopologicalGroup V] in
theorem comp_mem_bf_of_continuous [CompactSpace V] (f : HasFreeFiniteRankHomology p W) (τ : Pt p W → Pt p V) {j : V → W} (c : Continuous j) (h : ∀ Ψ y, τ Ψ y = Ψ (j y)) {φ} (m : φ ∈ BoundedCharacterFunctions p V) : φ ∘ τ ∈ BoundedCharacterFunctions p W :=
  (boundedRingNoetherianFactorial_holds p W f).2.2.2.2.2 V j τ 1 (.const 1) c (fun _ _ => (h _ _).trans (mul_one _).symm) φ m
omit [IsTopologicalGroup V] in
theorem th_comp_of_surjective_pullback [CompactSpace V] (f : HasFreeFiniteRankHomology p W) (τ : Pt p W → Pt p V) {j : V → W} (c : Continuous j) (h : ∀ Ψ y, τ Ψ y = Ψ (j y)) (s : ∀ ψ : Pt p V, Continuous ψ → ∃ Ψ : Pt p W, Continuous Ψ ∧ τ Ψ = ψ) (t : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ => R (τ Ψ) :=
  let ⟨_, m, ⟨ψ, _, a, n⟩, k⟩ := t
  let ⟨Ψ, b, e⟩ := s ψ a
  ⟨_, comp_mem_bf_of_continuous f τ c h m, ⟨Ψ, trivial, b, fun o => n (e ▸ o)⟩, fun Ψ _ d => k _ trivial ((d.comp c).congr fun y => (h Ψ y).symm)⟩
variable (f : HasFreeFiniteRankHomology p V)
include f
theorem comp_jv_mem_bf {φ} (m : φ ∈ BoundedCharacterFunctions p V) : φ ∘ inverseCharacterByInversion ∈ BoundedCharacterFunctions p V := have := f.1; comp_mem_bf_of_continuous f inverseCharacterByInversion continuous_inv (fun _ _ => rfl) m
theorem ti_preimage_jv {S} (t : HoldsOffThinSubset S R) : HoldsOffThinSubset (inverseCharacterByInversion ⁻¹' S) fun ψ => R (inverseCharacterByInversion ψ) :=
  let ⟨φ, m, ⟨ψ, a, c, n⟩, k⟩ := t; ⟨_, comp_jv_mem_bf f m, ⟨inverseCharacterByInversion ψ, by simpa [jv_jv₂] using a, continuous_jv₂ c, by simpa [jv_jv₂] using n⟩, fun _ b d => k _ b (continuous_jv₂ d)⟩
theorem Gd.inverseCharacter₆ (g : Gd ψ) : Gd (inverseCharacterByInversion ψ) := by
  obtain ⟨S, h, g⟩ := g
  have e : ∀ S : Set (Pt p V), VirtuallySolubleAction.inverseCharacterByInversion ⁻¹' (VirtuallySolubleAction.inverseCharacterByInversion ⁻¹' S) = S := fun S => Set.ext fun ψ => by simp [jv_jv₂]
  refine ⟨VirtuallySolubleAction.inverseCharacterByInversion ⁻¹' S, h.imp ?_ (by rintro rfl; rfl), by simpa [jv_jv₂] using g.1, continuous_jv₂ g.2.1, fun R t => g.2.2 (fun ψ => R (VirtuallySolubleAction.inverseCharacterByInversion ψ)) (e S ▸ ti_preimage_jv f t)⟩
  rintro ⟨⟨φ, m, rfl⟩, ⟨χ, n⟩, t, q⟩
  exact ⟨⟨_, comp_jv_mem_bf f m, Set.ext fun ψ => and_congr_left' ⟨fun c => jv_jv₂ ψ ▸ continuous_jv₂ c, continuous_jv₂⟩⟩, ⟨VirtuallySolubleAction.inverseCharacterByInversion χ, by simpa [jv_jv₂] using n⟩, ti_preimage_jv f t, fun a u b v o =>
    (q _ (comp_jv_mem_bf f u) _ (comp_jv_mem_bf f v) fun ψ w => o _ (by simpa [jv_jv₂] using w)).imp (fun k ψ w => jv_jv₂ ψ ▸ k _ w) fun k ψ w => jv_jv₂ ψ ▸ k _ w⟩
theorem dvd_of_gp_of_vl_eq_zero {g a : Br p V} (q : Prime g) {Ψ : ContinuousCharacterPoint p V} (h : IsGenericPointOf (Subtype.val '' {Ψ | vl Ψ g = 0}) Ψ.1) (o : vl Ψ a = 0) : g ∣ a := by
  obtain ⟨-, ⟨_, -⟩, gp, -⟩ := boundedRingNoetherianFactorial_holds p V f
  obtain ⟨Φ, e⟩ := gp _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
  obtain ⟨φ, m, k⟩ := exists_boundedFunction_eq_value a
  exact Ideal.mem_span_singleton.1 (e.le ((k Φ).symm.trans (eq_zero_on_of_gp h m ((k Ψ).trans o) _ ⟨Φ, e.ge (Ideal.mem_span_singleton_self g), rfl⟩ Φ.2)))
theorem finite_divisors_genericPoint_not_of_holdsOffThinSet (t : HoldsOffThinSet R) : {S | IsPrimeDivisorOfDisc S ∧ ∃ ψ, IsGenericPointOf S ψ ∧ ¬ R ψ}.Finite := by
  obtain ⟨-, ⟨_, _⟩, -, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p V f
  obtain ⟨a, a0, k⟩ := Th_iff_exists_ne_zero_function.1 t
  refine ((UniqueFactorizationMonoid.factors a).finite_toSet.image fun g => Subtype.val '' {Ψ | vl Ψ g = 0}).subset ?_
  rintro S ⟨h, ψ, g, n⟩
  obtain ⟨q, r, rfl⟩ := (pd S).1 h
  obtain ⟨q', m, e⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd a0 r.irreducible (dvd_of_gp_of_vl_eq_zero f r (Ψ := ⟨ψ, g.2.1⟩) g (by_contra fun o => n (k _ o)))
  exact ⟨q', m, congrArg _ (Set.ext fun Φ => ⟨Ideal.mem_of_dvd (RingHom.ker (vl Φ)) e.symm.dvd, Ideal.mem_of_dvd (RingHom.ker (vl Φ)) e.dvd⟩)⟩
theorem Gd.ne {J : Type} {x : J → V} (r : IsRegularInEveryOrder (uc p V ∘ x - 1)) {i j : J} (n : j ≠ i) (g : Gd ψ) : ψ ≠ 1 := by
  rintro rfl
  obtain ⟨-, ⟨_, _⟩, -, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p V f
  obtain ⟨S, h, g⟩ := g
  have z : ∀ i, vl ⟨1, g.2.1⟩ ((uc p V ∘ x - 1) i) = 0 := fun i => by simp [vl_uc_apply]
  generalize uc p V ∘ x - 1 = ξ at r z
  have x0 : ξ i ≠ 0 := fun o => by
    have := r ∅ i (Set.notMem_empty i) 1 (by rw [o, mul_zero]; exact zero_mem _)
    rw [Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at this
    exact one_ne_zero this
  obtain h | rfl := h
  · obtain ⟨q, u, rfl⟩ := (pd S).1 h
    obtain ⟨a, ha⟩ := dvd_of_gp_of_vl_eq_zero f u g (z i)
    obtain ⟨b, hb⟩ := dvd_of_gp_of_vl_eq_zero f u g (z j)
    have := r {i} j n a
    rw [Set.image_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton, ha, hb] at this
    exact u.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right (right_ne_zero_of_mul (ha ▸ x0))).1 (by simpa using this ⟨b, by ring⟩)))
  · exact x0 ((Gp_univ_iff_value_injective (Ψ := ⟨1, g.2.1⟩)).1 g ((z i).trans (map_zero _).symm))
theorem pp_le_pq_jv {J : Type} [Fintype J] {x : J → V} {κ : J → J → Br p V} (k : ∀ Ψ : ContinuousCharacterPoint p V, ∀ v ∈ ContinuousTwistedCocycles (inverseCharacterByInversion Ψ.1), ∀ c ∈ ContinuousTwistedCocycles Ψ.1, (∃ b, IsCupProductPrimitive₂ (inverseCharacterByInversion Ψ.1) Ψ.1 v c b) ↔ ∑ i, ∑ j, vl Ψ (κ i j) * v (x i) * c (x j) = 0)
    (s : sat M = M) (c : Continuous ψ) : pp M ψ ≤ pq ψ (M (inverseCharacterByInversion ψ)) := by
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p V f
  have e := fun ψ => (congrFun s ψ).symm.trans (saturation_eq_span_range_sections (fun ψ _ => coboundaries_le_of_sat_eq s ψ) ψ)
  have z : ∀ ψ : Pt p V, Continuous ψ → M ψ ≤ ContinuousTwistedCocycles ψ := fun ψ c => (e ψ).trans_le (span_le.2 (by rintro _ ⟨t, rfl⟩; exact t.2.2.1 ψ c))
  rw [pp, saturation_eq_span_range_sections fun ψ c => le_iInf₂ fun χ o => coboundaries_le_pq_of_mul_eq_one c o (z χ (eq_jv_of_mul_eq_one o ▸ continuous_jv₂ c)), span_le]
  rintro _ ⟨t, rfl⟩
  refine (mem_pq_iff_of_mul_eq_one (DFunLike.congr_fun (jv_mul_self ψ))).2 ⟨t.2.2.1 ψ c, fun v m => (k ⟨ψ, c⟩ v (z _ (continuous_jv₂ c) m) _ (t.2.2.1 ψ c)).2 ?_⟩
  rw [e] at m
  choose φ a b using fun i j => exists_boundedFunction_eq_value (κ i j)
  simp only [← b]
  induction m using span_induction with
  | zero => simp
  | add _ _ _ _ u w => simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, u, w, add_zero]
  | smul r _ _ u => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, mul_assoc r, ← Finset.mul_sum, u, mul_zero]
  | mem _ m =>
    obtain ⟨u, rfl⟩ := m
    simpa using eq_zero_of_holdsOffThinSet_eq_zero (sum_mem fun i _ => sum_mem fun j _ => mul_mem_boundedFunctions (mul_mem_boundedFunctions (a i j) (comp_jv_mem_bf f (u.2.1 (x i)))) (t.2.1 (x j))) (holdsOffThinSubset_mono (Th_and_of_isDomain t.2.2.2 (ti_preimage_jv f u.2.2.2)) fun χ _ d o => by
      simpa [← b] using (k ⟨χ, d⟩ _ (u.2.2.1 _ (continuous_jv₂ d)) _ (t.2.2.1 χ d)).1 ((mem_pq_iff₂.1 ((mem_iInf _).1 ((mem_iInf _).1 o.1 (inverseCharacterByInversion χ)) (jv_mul_self χ))).2 _ o.2 _ (jv_mul_self χ))) c
variable (f' : HasFreeFiniteRankHomology p (V × V))
include f'
theorem inl_inr_mul_mem_bf {φ} (m : φ ∈ BoundedCharacterFunctions p V) : (fun Ψ : Pt p (V × V) => φ (Ψ.comp (inl _ _))) ∈ BoundedCharacterFunctions p _ ∧ (fun Ψ : Pt p (V × V) => φ (Ψ.comp (inr _ _))) ∈ BoundedCharacterFunctions p _ ∧ (fun Ψ : Pt p (V × V) => φ (Ψ.comp (inl _ _) * Ψ.comp (inr _ _))) ∈ BoundedCharacterFunctions p _ :=
  have := f.1
  ⟨comp_mem_bf_of_continuous f' _ (.prodMk_left 1) (fun _ _ => rfl) m, comp_mem_bf_of_continuous f' _ (.prodMk_right 1) (fun _ _ => rfl) m, comp_mem_bf_of_continuous f' _ (continuous_id.prodMk continuous_id) (fun Ψ _ => (map_mul Ψ _ _).symm.trans (by simp)) m⟩
theorem th_inl_inr_mul (t : HoldsOffThinSet R) : (HoldsOffThinSet fun Ψ : Pt p (V × V) => R (Ψ.comp (inl _ _))) ∧ (HoldsOffThinSet fun Ψ : Pt p (V × V) => R (Ψ.comp (inr _ _))) ∧ HoldsOffThinSet fun Ψ : Pt p (V × V) => R (Ψ.comp (inl _ _) * Ψ.comp (inr _ _)) :=
  have := f.1
  ⟨th_comp_of_surjective_pullback f' _ (.prodMk_left 1) (fun _ _ => rfl) (fun ψ c => ⟨ψ.comp (fst _ _), c.comp continuous_fst, rfl⟩) t, th_comp_of_surjective_pullback f' _ (.prodMk_right 1) (fun _ _ => rfl) (fun ψ c => ⟨ψ.comp (snd _ _), c.comp continuous_snd, rfl⟩) t,
    th_comp_of_surjective_pullback f' _ (continuous_id.prodMk continuous_id) (fun Ψ _ => (map_mul Ψ _ _).symm.trans (by simp)) (fun ψ c => ⟨ψ.comp (fst _ _), c.comp continuous_fst, MonoidHom.ext fun y => by simp⟩) t⟩
theorem splitPart_f2 (s : sat M = M) (z : ∀ ψ : Pt p V, Continuous ψ → ψ ≠ 1 → ContinuousTwistedCocycles ψ ≤ sat ContinuousTwistedCocycles ψ) {Φ : Pt p (V × V)} (c : Continuous Φ) (h : TensorHasNoCommonConstituent N (Φ.comp (inl _ _)) (Φ.comp (inr _ _)) (M (Φ.comp (inr _ _)))) :
    ∃ φ ∈ BoundedCharacterFunctions p (V × V), φ Φ ≠ 0 ∧ ∀ (Ψ : Pt p (V × V)) ψ χ, Continuous Ψ → ψ = Ψ.comp (inl _ _) → χ = Ψ.comp (inr _ _) → (∀ F ∈ BoundedCharacterFunctions p _, F Φ = 0 → F Ψ = 0) → φ Ψ ≠ 0 → ψ ≠ 1 → χ ≠ 1 → ψ * χ ≠ 1 → TensorHasNoCommonConstituent N ψ χ (M χ) := by
  have e := fun ψ => (congrFun s ψ).symm.trans (saturation_eq_span_range_sections (fun ψ _ => coboundaries_le_of_sat_eq s ψ) ψ)
  have e' := saturation_eq_span_range_sections (p := p) (V := V) (M := ContinuousTwistedCocycles) fun ψ c => span_le.2 (by rintro _ rfl; exact character_sub_one_mem_Zc c)
  have l : ∀ {Ψ : Pt p (V × V)}, Continuous Ψ → Continuous (Ψ.comp (inl _ _)) ∧ Continuous (Ψ.comp (inr _ _)) := fun c => ⟨c.comp (.prodMk_left 1), c.comp (.prodMk_right 1)⟩
  obtain ⟨d, d0, k⟩ := ft_spread_of_generic_point (fun y => uc p _ (y, 1)) (fun y => uc p _ (1, y)) (fun (t : jS ContinuousTwistedCocycles) y => bq (inl_inr_mul_mem_bf f f' (t.2.1 y)).1) (fun (t : jS M) y => bq (inl_inr_mul_mem_bf f f' (t.2.1 y)).2.1) (fun (t : jS ContinuousTwistedCocycles) y => bq (inl_inr_mul_mem_bf f f' (t.2.1 y)).2.2)
    (vl ⟨Φ, c⟩) rfl rfl (fun t => t.2.2.1 _ (l c).1) (fun t => (e _).ge (subset_span ⟨t, rfl⟩)) (fun t => t.2.2.1 _ ((l c).1.mul (l c).2)) h
  obtain ⟨φ, m, q⟩ := exists_boundedFunction_eq_value d
  refine ⟨φ, m, (q ⟨Φ, c⟩).trans_ne d0, ?_⟩
  rintro Ψ _ _ c' rfl rfl le o n1 n2 n3
  exact k (vl ⟨Ψ, c'⟩) _ _ _ rfl rfl (fun a u => let ⟨F, m, q⟩ := exists_boundedFunction_eq_value a; (q ⟨Ψ, c'⟩).symm.trans (le F m ((q ⟨Φ, c⟩).trans u))) ((q ⟨Ψ, c'⟩).symm.trans_ne o) n1 n2 n3
    ((z _ (l c').1 n1).trans_eq (e' _)) (e _).le ((z _ ((l c').1.mul (l c').2) n3).trans_eq (e' _))
omit f in
theorem holdsOffThinSet_prod_inv_mul {R : Pt p V → Pt p V → Prop} (h : HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (inl _ _) → χ = Ψ.comp (inr _ _) → R ψ χ) : HoldsOffThinSet fun Ψ : Pt p (V × V) => R (inverseCharacterByInversion (Ψ.comp (inl _ _) * Ψ.comp (inr _ _))) (Ψ.comp (inr _ _)) := by
  have := f'.1
  obtain ⟨τ, hτ⟩ : ∃ τ : Pt p (V × V) → Pt p (V × V), ∀ Ψ, τ Ψ = (inverseCharacterByInversion (Ψ.comp (inl _ _) * Ψ.comp (inr _ _))).coprod (Ψ.comp (inr _ _)) := ⟨_, fun _ => rfl⟩
  have e : ∀ Ψ y, τ Ψ y = Ψ (y.1⁻¹, y.1⁻¹ * y.2) := fun Ψ y => by
    rw [hτ, show (y.1⁻¹, y.1⁻¹ * y.2) = (y.1⁻¹, 1) * (1, y.1⁻¹) * (1, y.2) by simp, map_mul, map_mul]; rfl
  have c : Continuous fun y : V × V => (y.1⁻¹, y.1⁻¹ * y.2) := by fun_prop
  refine holdsOffThinSubset_mono (th_comp_of_surjective_pullback f' τ c e (fun Ψ d => ⟨τ Ψ, (d.comp c).congr fun y => (e Ψ y).symm, MonoidHom.ext fun y => by rw [e, e]; simp⟩) h) fun Ψ _ _ k => k _ _ ?_ ?_
  · rw [hτ, coprod_comp_inl]
  · rw [hτ, coprod_comp_inr]
theorem holdsOffThinSet_rotated_splitting {A C D A' D' : Fa p V} (n : HoldsOffThinSet fun ψ : Pt p V => ψ ≠ 1) (g : IsCharacterFixingGroup p N) (g' : SplittingRotationSymmetry p N) (s : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (A ψ) ∧ IsStableCocycleSubmodule N ψ (C ψ) ∧ IsStableCocycleSubmodule N ψ (D ψ))
    (a : HoldsOffThinSet fun ψ => A' ψ = pq ψ (A (inverseCharacterByInversion ψ))) (d : HoldsOffThinSet fun ψ => D' ψ = pq ψ (D (inverseCharacterByInversion ψ))) (h : HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (inl _ _) → χ = Ψ.comp (inr _ _) → HasInvariantPrimitives N ψ χ (A ψ) (TwistedCoboundaries χ) (C χ) (D (ψ * χ))) :
    HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (inl _ _) → χ = Ψ.comp (inr _ _) → HasInvariantPrimitives N ψ χ (D' ψ) (TwistedCoboundaries χ) (C χ) (A' (ψ * χ)) := by
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f'
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (holdsOffThinSet_prod_inv_mul f' h) (Th_and_of_isDomain (th_inl_inr_mul f f' (Th_and_of_isDomain n d)).1 (Th_and_of_isDomain (th_inl_inr_mul f f' n).2.1 (th_inl_inr_mul f f' (Th_and_of_isDomain n a)).2.2))) ?_
  rintro Ψ - c h ψ χ u w
  have l1 : Continuous ψ := u ▸ c.comp (.prodMk_left 1)
  have l2 : Continuous χ := w ▸ c.comp (.prodMk_right 1)
  rw [← u, ← w] at h
  obtain ⟨h, ⟨n1, d⟩, n2, n3, a⟩ := h
  have e : inverseCharacterByInversion (ψ * χ) * χ * ψ = 1 := by rw [mul_assoc, mul_comm χ, jv_mul_self]
  have c1 : Continuous (inverseCharacterByInversion (ψ * χ)) := continuous_jv₂ (l1.mul l2)
  rw [a, d, ← eq_jv_of_mul_eq_one e]
  exact g.rt g' c1 l2 l1 (fun o => n3 (by rw [← jv_mul_self (ψ * χ), o, one_mul])) n2 n1 e (s _ c1).1 (s _ l2).2.1 (s _ (c1.mul l2)).2.2 h
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {A C D A' D' : Fa p U}
theorem splitting_rotation (f : HasFreeFiniteRankHomology p U) (f' : HasFreeFiniteRankHomology p (U × U)) (n : HoldsOffThinSet fun ψ : Pt p U => ψ ≠ 1) (g : HoldsForDeepGroups p G U fun N => IsCharacterFixingGroup p N ∧ SplittingRotationSymmetry p N) (s : HoldsForDeepGroups p G U fun N => ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (A ψ) ∧ IsStableCocycleSubmodule N ψ (C ψ) ∧ IsStableCocycleSubmodule N ψ (D ψ))
    (a : HoldsOffThinSet fun ψ => A' ψ = pq ψ (A (inverseCharacterByInversion ψ))) (d : HoldsOffThinSet fun ψ => D' ψ = pq ψ (D (inverseCharacterByInversion ψ))) (h : SplitsOffThinSet G A TwistedCoboundaries C D) : SplitsOffThinSet G D' TwistedCoboundaries C A' :=
  ev_mono₃ (ev_and₂ (ev_and₂ g s) h) fun _ k => holdsOffThinSet_rotated_splitting f f' n k.1.1.1 k.1.1.2 k.1.2 a d k.2
end ProPGrothendieck.VirtuallySolubleAction
