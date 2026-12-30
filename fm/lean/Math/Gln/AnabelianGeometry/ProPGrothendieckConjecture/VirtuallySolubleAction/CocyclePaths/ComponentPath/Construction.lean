import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.FrattiniOpen
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule
section
variable {C W : Type} [Field C] [AddCommGroup W] [Module C W] {t t' : ℕ → End C W} {m : ℕ}
def composedPathOperator (t : ℕ → End C W) (m : ℕ) : End C W := ((List.range m).map t).reverse.prod
theorem composedPathOperator_succ : composedPathOperator t (m + 1) = t m * composedPathOperator t m := by simp [composedPathOperator, List.range_succ]
theorem composedPathOperator_congr (h : ∀ i < m, t i = t' i) : composedPathOperator t m = composedPathOperator t' m := by rw [composedPathOperator, composedPathOperator, List.map_congr_left fun i o => h i (List.mem_range.1 o)]
theorem composedPathOperator_add (k : ℕ) : composedPathOperator t (m + k) = composedPathOperator (fun i => t (m + i)) k * composedPathOperator t m := by
  induction k with
  | zero => simp [composedPathOperator]
  | succ k ih => rw [← add_assoc, composedPathOperator_succ, composedPathOperator_succ, ih, mul_assoc]
theorem composedPathOperator_apply_mem (Z : ℕ → Submodule C W) (h : ∀ i < m, ∀ c ∈ Z i, t i c ∈ Z (i + 1)) : ∀ c ∈ Z 0, composedPathOperator t m c ∈ Z m := by
  induction m with
  | zero => simp [composedPathOperator]
  | succ m ih => exact fun c o => composedPathOperator_succ (t := t) ▸ h m (by omega) _ (ih (fun i l => h i (by omega)) c o)
theorem mul_mem_of_mem_sup_span {A B D : Submodule C (End C W)} {S T : Set (End C W)} (h1 : ∀ a ∈ A, ∀ b ∈ T, a * b ∈ D) (h2 : ∀ a ∈ A ⊔ span C S, ∀ b ∈ B, a * b ∈ D) (h3 : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ D) :
    ∀ a ∈ A ⊔ span C S, ∀ b ∈ B ⊔ span C T, a * b ∈ D := fun a o => (sup_le (h2 a o) (span_le.2 fun b q =>
      (sup_le (fun a o => h1 a o b q) (span_le.2 fun a o => h3 a o b q) : _ ≤ D.comap (LinearMap.mulRight C b)) o) : _ ≤ D.comap (LinearMap.mulLeft C a))
theorem composedPathOperator_mem_sup_span {I : Type} (Z : ℕ → Submodule C W) (s : ℕ → I → End C W) (h : ∀ i < m, (∀ a, ∀ c ∈ Z i, s i a c ∈ Z (i + 1)) ∧ t i ∈ (Z i).compatibleMaps ⊥ ⊔ span C (Set.range (s i))) :
    composedPathOperator t m ∈ (Z 0).compatibleMaps ⊥ ⊔ span C {T | ∃ u : ℕ → End C W, (∀ i < m, ∃ a, u i = s i a) ∧ T = composedPathOperator u m} := by
  induction m with
  | zero => exact mem_sup_right (subset_span ⟨t, by simp, rfl⟩)
  | succ m ih =>
    rw [composedPathOperator_succ]
    refine mul_mem_of_mem_sup_span ?_ (fun a _ b o => ?_) ?_ _ (h m (by omega)).2 _ (ih fun i l => h i (by omega))
    · rintro a o _ ⟨u, v, rfl⟩
      exact mem_sup_left fun c q => o (composedPathOperator_apply_mem Z (fun i l => (v i l).elim fun a e => e ▸ (h i (by omega)).1 a) c q)
    · exact mem_sup_left fun c q => show a (b c) = 0 by rw [show b c = 0 from o q, map_zero]
    · rintro _ ⟨a, rfl⟩ _ ⟨u, v, rfl⟩
      refine mem_sup_right (subset_span ⟨Function.update u m (s m a), fun i l => ?_, by rw [composedPathOperator_succ, Function.update_self, composedPathOperator_congr fun i l => (Function.update_of_ne l.ne _ _).symm]⟩)
      obtain rfl | l := (Nat.lt_succ_iff.1 l).eq_or_lt
      exacts [⟨a, Function.update_self ..⟩, Function.update_of_ne l.ne _ u ▸ v i l]
end
section
variable {p : ℕ} [Fact p.Prime] {U V O : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V] [Group O] [TopologicalSpace O]
theorem continuous_apply_of_ulO {ω : Pt p V → Pt p U} (h : pointMapCondition ω) {Ψ : Pt p V} (c : Continuous Ψ) : Continuous (ω Ψ) :=
  let ⟨_, _, z, d, o⟩ := h; ((c.comp d).mul (IsLocallyConstant.continuous z)).congr fun y => (o _ y).symm
theorem pointMapCondition_comp (j : U →* V) (c : Continuous j) : pointMapCondition fun Ψ : Pt p V => Ψ.comp j := ⟨j, 1, IsLocallyConstant.const _, c, by simp⟩
theorem pointMapCondition_const {ζ} (m : ζ ∈ FiniteOrderCharacters₂ p U) : pointMapCondition fun _ : Pt p V => ζ := ⟨1, ζ, m, continuous_const, by simp⟩
theorem comp_mem_boundedFunctions_of_ulO [IsTopologicalGroup V] [CompactSpace U] (fv : HasFreeFiniteRankHomology p V) {ω : Pt p V → Pt p U} (h : pointMapCondition ω) {φ} (m : φ ∈ BoundedCharacterFunctions p U) : φ ∘ ω ∈ BoundedCharacterFunctions p V :=
  let ⟨j, ζ, z, d, o⟩ := h; (boundedRingNoetherianFactorial_holds p V fv).2.2.2.2.2 U j ω ζ z d o φ m
theorem holdsOffThinSet_ne_zero_of_pointMapCondition [IsTopologicalGroup V] [CompactSpace U] (fv : HasFreeFiniteRankHomology p V) {ω : Pt p V → Pt p U} (h : pointMapCondition ω) {φ} (m : φ ∈ BoundedCharacterFunctions p U) {Ψ : Pt p V} (c : Continuous Ψ) (n : φ (ω Ψ) ≠ 0) : HoldsOffThinSet fun Ψ => φ (ω Ψ) ≠ 0 :=
  ⟨_, comp_mem_boundedFunctions_of_ulO fv h m, ⟨Ψ, trivial, c, n⟩, fun _ _ _ => id⟩
theorem sum_eq_zero_of_forall_generic {Y : Type} (c : Y → ℂ_[p]) (s : Finset Y) : ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (f : Y → Pt p V → ℂ_[p]), HasFreeFiniteRankHomology p V → (∀ i, f i ∈ BoundedCharacterFunctions p V) →
    (∀ Ξ, IsGenericPointOf Set.univ Ξ → ∑ i ∈ s, f i Ξ * c i = 0) → ∀ Ψ : Pt p V, Continuous Ψ → ∑ i ∈ s, f i Ψ * c i = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    intro V _ _ _ f fv m h Ψ k
    simp only [Finset.sum_insert n] at h ⊢
    by_cases z : f a Ψ = 0 ∧ ∀ Ξ, IsGenericPointOf Set.univ Ξ → f a Ξ = 0
    · rw [z.1, zero_mul, zero_add]
      exact ih V f fv m (fun Ξ g => by simpa [z.2 Ξ g] using h Ξ g) Ψ k
    obtain ⟨-, ⟨_, -⟩, pt, -⟩ := boundedRingNoetherianFactorial_holds p V fv
    obtain ⟨Ξ, g, o⟩ : ∃ Ξ, IsGenericPointOf Set.univ Ξ ∧ f a Ξ ≠ 0 := by
      by_contra! o
      obtain ⟨Ξ, g⟩ := pt ⊥ inferInstance
      replace g := Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 g)
      exact g.2.2 (f a · ≠ 0) ⟨_, m a, ⟨Ψ, trivial, k, fun q => z ⟨q, o⟩⟩, fun _ _ _ => id⟩ (o _ g)
    obtain ⟨a1, a2, a3, _, x, χ, a4⟩ := id fv
    have f2 := fv_holds₂ (exists_isUniversalCharacterBasis_prod (x := x) (x' := x) ⟨a1, a2, a3, a4⟩ ⟨a1, a2, a3, a4⟩).choose_spec
    have o1 := pointMapCondition_comp (p := p) (.inl V V) (.prodMk_left 1)
    have o2 := pointMapCondition_comp (p := p) (.inr V V) (.prodMk_right 1)
    have := ih (V × V) _ f2 (fun i => sub_mem (mul_mem_boundedFunctions (comp_mem_boundedFunctions_of_ulO f2 o2 (m a)) (comp_mem_boundedFunctions_of_ulO f2 o1 (m i))) (mul_mem_boundedFunctions (comp_mem_boundedFunctions_of_ulO f2 o1 (m a)) (comp_mem_boundedFunctions_of_ulO f2 o2 (m i)))) (fun Θ q => by
      have h1 := h _ ⟨trivial, continuous_apply_of_ulO o1 q.2.1, fun R ⟨φ, u, ⟨ψ, _, v, w⟩, r⟩ => r _ trivial (continuous_apply_of_ulO o1 q.2.1) (q.2.2 _ (holdsOffThinSet_ne_zero_of_pointMapCondition f2 o1 u (Ψ := ψ.coprod ψ) (v.fst'.mul v.snd') (by simpa using w)))⟩
      have h2 := h _ ⟨trivial, continuous_apply_of_ulO o2 q.2.1, fun R ⟨φ, u, ⟨ψ, _, v, w⟩, r⟩ => r _ trivial (continuous_apply_of_ulO o2 q.2.1) (q.2.2 _ (holdsOffThinSet_ne_zero_of_pointMapCondition f2 o2 u (Ψ := ψ.coprod ψ) (v.fst'.mul v.snd') (by simpa using w)))⟩
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination f a (Θ.comp (.inr V V)) * h1 - f a (Θ.comp (.inl V V)) * h2) (Ψ.coprod Ξ) (k.fst'.mul g.2.1.snd')
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] at this
    exact mul_left_cancel₀ o (by linear_combination this + f a Ψ * h Ξ g)
theorem mem_of_forall_Gp_mem [IsTopologicalGroup V] {Y : Type} [Fintype Y] (fv : HasFreeFiniteRankHomology p V) (f : Pt p V → Y → ℂ_[p]) (m : ∀ i, (f · i) ∈ BoundedCharacterFunctions p V) (M : Submodule ℂ_[p] (Y → ℂ_[p])) (h : ∀ Ξ, IsGenericPointOf Set.univ Ξ → f Ξ ∈ M) {Ψ : Pt p V} (c : Continuous Ψ) : f Ψ ∈ M := by
  classical
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff M _).1 fun l o => (l.pi_apply_eq_sum_univ _).trans (sum_eq_zero_of_forall_generic _ _ V _ fv m
    (fun Ξ g => (l.pi_apply_eq_sum_univ _).symm.trans ((mem_dualAnnihilator l).1 o _ (h Ξ g))) Ψ c)
def paE {n : ℕ} (x : Fin n → O) (P : Pt p V → End ℂ_[p] (O → ℂ_[p])) : Prop := ∃ τ : Pt p V → Fin n → O → ℂ_[p], (∀ a y, (τ · a y) ∈ BoundedCharacterFunctions p V) ∧ ∀ Ψ c, P Ψ c = ∑ a, c (x a) • τ Ψ a
omit [Group O] [TopologicalSpace O] in
theorem componentPath_e {n : ℕ} {x : Fin n → O} {P : Pt p V → ℕ → End ℂ_[p] (O → ℂ_[p])} (h : ∀ i, paE x (P · i)) (m : ℕ) : paE x fun Ψ => composedPathOperator (P Ψ) (m + 1) := by
  induction m with
  | zero => simpa [composedPathOperator] using h 0
  | succ m ih =>
    obtain ⟨τ, a, b⟩ := h (m + 1)
    obtain ⟨σ, c, d⟩ := ih
    refine ⟨fun Ψ l => P Ψ (m + 1) (σ Ψ l), fun l y => ?_, fun Ψ e => by simp only at d; simp only [composedPathOperator_succ (m := m + 1), End.mul_apply, d, map_sum, map_smul]⟩
    convert sum_mem (t := Finset.univ) fun i _ => mul_mem_boundedFunctions (c l (x i)) (a i y) using 1
    funext Ψ; simp only at b; simp [b]
omit [Group O] [TopologicalSpace O] in
theorem mem_of_forall_generic_mem [IsTopologicalGroup V] {n : ℕ} {x : Fin n → O} {J : Type} [Fintype J] (z : J → O) (fv : HasFreeFiniteRankHomology p V) {P : Pt p V → End ℂ_[p] (O → ℂ_[p])} (e : paE x P) {Z Z' : Submodule ℂ_[p] (O → ℂ_[p])} (i : ∀ c ∈ Z', c ∘ z = 0 → c = 0)
    {M : Submodule ℂ_[p] (End ℂ_[p] (O → ℂ_[p]))} (l : Z.compatibleMaps ⊥ ≤ M) (h : ∀ Ξ, IsGenericPointOf Set.univ Ξ → P Ξ ∈ M ⊓ Z.compatibleMaps Z') {Ψ : Pt p V} (c : Continuous Ψ) (o : P Ψ ∈ Z.compatibleMaps Z') : P Ψ ∈ M := by
  obtain ⟨τ, a, b⟩ := e
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (Fin n → O → ℂ_[p]) →ₗ[ℂ_[p]] End ℂ_[p] (O → ℂ_[p]), ∀ σ c, Λ σ c = ∑ a, c (x a) • σ a :=
    ⟨∑ a, (LinearMap.smulRightₗ (LinearMap.proj (x a))).comp (LinearMap.proj a), fun σ c => by simp⟩
  have e : ∀ Ξ, Λ (τ Ξ) = P Ξ := fun Ξ => LinearMap.ext fun c => (hΛ _ c).trans (b Ξ c).symm
  obtain ⟨σ, u, v⟩ := mem_of_forall_Gp_mem fv (fun Ξ (y : Fin n × J) => τ Ξ y.1 (z y.2)) (fun y => a _ _) (((M ⊓ Z.compatibleMaps Z').comap Λ).map (LinearMap.pi fun y : Fin n × J => (LinearMap.proj (z y.2) : (O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]).comp (LinearMap.proj y.1)))
    (fun Ξ g => ⟨τ Ξ, show Λ _ ∈ _ from e Ξ ▸ h Ξ g, rfl⟩) c
  rw [← sub_add_cancel (P Ψ) (Λ σ)]
  refine add_mem (l fun d m => i _ (sub_mem o u.2 m) (funext fun y => ?_)) u.1
  simp [b, hΛ, show ∀ a, σ a (z y) = τ Ψ a (z y) from fun a => congrFun v (a, y)]
theorem directionSteps_map_cocycles_and_coboundaries {N : Set (O → O)} (hN : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ φ : Pt p O, Continuous φ → ∀ y, φ (k y) = φ y) {ψ χ : Pt p O} (c : Continuous ψ) (c' : Continuous χ) {v} (m : v ∈ ContinuousTwistedCocycles ψ)
    (e : ∀ d ∈ ContinuousTwistedCocycles χ, ∃ s, IsCupProductPrimitive₂ ψ χ v d s) {T} (h : T ∈ DirectionSteps N ψ χ v) : (∀ d ∈ ContinuousTwistedCocycles χ, T d ∈ ContinuousTwistedCocycles (ψ * χ)) ∧ ∀ d ∈ TwistedCoboundaries χ, T d = 0 := by
  obtain ⟨b, ⟨⟨b1, -⟩, b2⟩, h⟩ := h
  refine ⟨fun d o => ?_, fun d o => ?_⟩
  · obtain ⟨s, r⟩ := e d o
    rw [h d o s r, Finsupp.sum]
    refine mem_Zc_iff_continuous_cocycle.2 ⟨(continuous_finsetSum _ fun k q => continuous_const.mul (r.1.comp (hN k (b1 q)).1)).congr fun y => (Finset.sum_apply ..).symm, fun x y => ?_⟩
    rw [← add_zero (_ + _), ← mul_zero (χ x), ← b2 v m d o x y]
    simp only [Finset.sum_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k q => ?_
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, (hN k (b1 q)).2.1, r.2, (hN k (b1 q)).2.2 _ c, (hN k (b1 q)).2.2 _ c', MonoidHom.mul_apply]; ring
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 o
  have z := twistedCoboundaries_le_cocycles c' (subset_span rfl)
  by_cases n : (fun u => χ u - 1) = 0
  · rw [n, smul_zero, map_zero]
  obtain ⟨w, n⟩ := Function.ne_iff.1 n
  rw [map_smul, h _ z (v * χ) ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.mul c', fun x y => by simp only [Pi.mul_apply, (mem_Zc_iff_continuous_cocycle.1 m).2, map_mul]; ring⟩]
  refine smul_eq_zero_of_right _ (funext fun y => mul_left_cancel₀ n ?_)
  rw [Pi.zero_apply, mul_zero, ← mul_zero (χ y), ← b2 v m _ z y w]
  simp only [Finset.sum_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k q => ?_
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.mul_apply, (hN k (b1 q)).2.2 _ c']; ring
def stepBetweenCharacters (π π' : Pt p U) : Pt p (U × U) := (π' * invMonoidHom.comp π).coprod π
omit [TopologicalSpace U] in
theorem stepBetweenCharacters_apply (π π' : Pt p U) (y) : stepBetweenCharacters π π' y = π' y.1 * π (y.1⁻¹ * y.2) := by simp [stepBetweenCharacters, mul_assoc]
omit [TopologicalSpace U] in
theorem stepBetweenCharacters_mul (δ π : Pt p U) : stepBetweenCharacters π (δ * π) = δ.coprod π := MonoidHom.ext fun y => by rw [stepBetweenCharacters_apply, MonoidHom.mul_apply, mul_assoc, ← map_mul]; simp
omit [TopologicalSpace U] in
theorem character_eq_mul_inv_mul (π π' : Pt p U) : π' = π' * invMonoidHom.comp π * π := MonoidHom.ext fun y => by simp [((Group.isUnit y).map π).ne_zero]
theorem ulO_stepBetweenCharacters [IsTopologicalGroup U] [IsTopologicalGroup V] {ω ω' : Pt p V → Pt p U} (h : pointMapCondition ω) (h' : pointMapCondition ω') : pointMapCondition fun Ψ => stepBetweenCharacters (ω Ψ) (ω' Ψ) := by
  obtain ⟨j, ζ, z, c, o⟩ := h
  obtain ⟨j', ζ', z', c', o'⟩ := h'
  refine ⟨fun y => j' y.1 * j (y.1⁻¹ * y.2), stepBetweenCharacters ζ ζ', show IsLocallyConstant _ from funext (stepBetweenCharacters_apply ζ ζ') ▸ (IsLocallyConstant.comp_continuous (f := Prod.fst) z' continuous_fst).mul
    (IsLocallyConstant.comp_continuous (f := fun y : U × U => y.1⁻¹ * y.2) z (by fun_prop)), by fun_prop, fun Ψ y => ?_⟩
  rw [stepBetweenCharacters_apply, stepBetweenCharacters_apply, o, o', map_mul Ψ]; ring
open Classical in
def paP (χ ω : Pt p U) {k : ℕ} (Ξ : Pt p (Fin (k + 2) → U)) : ℕ → Pt p U
  | 0 => χ
  | i + 1 => if h : i < k + 2 then Ξ.comp (MonoidHom.mulSingle (fun _ => U) (⟨i, h⟩ : Fin (k + 2))) else ω
theorem ulO_paP {χ ω : Pt p U} (m : χ ∈ FiniteOrderCharacters₂ p U) (m' : ω ∈ FiniteOrderCharacters₂ p U) {k : ℕ} (i : ℕ) : pointMapCondition fun Ξ => paP χ ω (k := k) Ξ i := by
  rcases i with _ | i
  · exact pointMapCondition_const m
  simp only [paP]
  split_ifs
  exacts [pointMapCondition_comp _ (continuous_mulSingle (A := fun _ => U) _), pointMapCondition_const m']
omit [TopologicalSpace U] in
open Classical in
theorem paP_eq_of_comp_mulSingle {k : ℕ} {Ξ : Pt p (Fin (k + 2) → U)} {π : ℕ → Pt p U} (h : ∀ i : Fin (k + 2), π (i.1 + 1) = Ξ.comp (MonoidHom.mulSingle _ i)) : ∀ i ≤ k + 3, paP (π 0) (π (k + 3)) Ξ i = π i := by
  rintro (_ | i) l
  · rfl
  simp only [paP]
  split_ifs with o
  exacts [(h ⟨i, o⟩).symm, congrArg π (by omega)]
open Classical in
theorem exists_continuous_paP_eq {k : ℕ} (π : ℕ → Pt p U) (c : ∀ i < k + 3, Continuous (π i)) : ∃ Ξ : Pt p (Fin (k + 2) → U), Continuous Ξ ∧ ∀ i ≤ k + 3, paP (π 0) (π (k + 3)) Ξ i = π i := by
  refine ⟨∏ i : Fin (k + 2), (π (i + 1)).comp (Pi.evalMonoidHom _ i), (continuous_finsetProd .univ fun (i : Fin (k + 2)) _ => (c (i + 1) (by omega)).comp (continuous_apply i)).congr fun y => by rw [MonoidHom.finsetProd_apply]; rfl,
    paP_eq_of_comp_mulSingle fun i => MonoidHom.ext fun y => ?_⟩
  rw [MonoidHom.comp_apply, MonoidHom.finsetProd_apply, Finset.prod_eq_single i (fun l _ n => by simp [n]) (by simp)]; simp
end
end ProPGrothendieck.VirtuallySolubleAction
