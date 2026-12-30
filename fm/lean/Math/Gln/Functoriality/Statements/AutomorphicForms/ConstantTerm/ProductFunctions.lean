import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.AutomorphicRepresentations.StableModules
import Gln.Functoriality.Statements.AutomorphicRepresentations.KFiniteVectors
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.TestFunctions
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Irreducible
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StandardModules
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.ProductFunctions
section gen
variable {r : ℕ} {H : Fin r → Type}
def productOfVariables (φ : ∀ i, H i → ℂ) : (∀ i, H i) → ℂ := fun y => ∏ i, φ i (y i)
theorem productOfVariables_update (φ : ∀ i, H i → ℂ) (a : Fin r) (x : H a → ℂ) (y : ∀ i, H i) :
    productOfVariables (Function.update φ a x) y = x (y a) * ∏ i ∈ Finset.univ.erase a, φ i (y i) := by
  unfold productOfVariables
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
def actInVariable (a : Fin r) (T : Module.End ℂ (H a → ℂ)) : Module.End ℂ ((∀ i, H i) → ℂ) where
  toFun Φ y := T (fun h => Φ (Function.update y a h)) (y a)
  map_add' Φ Ψ := funext fun y => by
    have e : (fun h => (Φ + Ψ) (Function.update y a h)) =
      (fun h => Φ (Function.update y a h)) + fun h => Ψ (Function.update y a h) := rfl
    simp only [e, map_add]; rfl
  map_smul' c Φ := funext fun y => by
    have e : (fun h => (c • Φ) (Function.update y a h)) = c • fun h => Φ (Function.update y a h) := rfl
    simp only [e, map_smul]; rfl
theorem actInVariable_apply (a : Fin r) (T : Module.End ℂ (H a → ℂ)) (Φ : (∀ i, H i) → ℂ) (y : ∀ i, H i) :
    actInVariable a T Φ y = T (fun h => Φ (Function.update y a h)) (y a) := rfl
theorem oneV_productOfVariables (a : Fin r) (T : Module.End ℂ (H a → ℂ)) (φ : ∀ i, H i → ℂ) :
    actInVariable a T (productOfVariables φ) = productOfVariables (Function.update φ a (T (φ a))) := funext fun y => by
  have e : (fun h => productOfVariables φ (Function.update y a h)) = (∏ i ∈ Finset.univ.erase a, φ i (y i)) • φ a := funext fun h => by
    have t := productOfVariables_update φ a (φ a) (Function.update y a h)
    rw [Function.update_eq_self, Function.update_self] at t
    rw [t, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [productOfVariables_update, actInVariable_apply, e, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem exists_end_productOfVariables (T : ∀ i, Module.End ℂ (H i → ℂ)) (S : Finset (Fin r)) :
    ∃ P : Module.End ℂ ((∀ i, H i) → ℂ), ∀ φ, P (productOfVariables φ) = productOfVariables fun i => if i ∈ S then T i (φ i) else φ i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun φ => by simp⟩
  | insert a S ha ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨actInVariable a (T a) * P, fun φ => ?_⟩
    rw [Module.End.mul_apply, hP, oneV_productOfVariables]
    congr 1
    funext i
    by_cases e : i = a
    · subst e
      simp [ha]
    · simp [e]
variable {C : Fin r → Type} (E : ∀ i, C i → Submodule ℂ (H i → ℂ))
def gen : Submodule ℂ ((∀ i, H i) → ℂ) :=
  Submodule.span ℂ {Φ | ∃ (c : ∀ i, C i) (φ : ∀ i, H i → ℂ), (∀ i, φ i ∈ E i (c i)) ∧ Φ = productOfVariables φ}
theorem productOfVariables_mem_gen_aux (S : Finset (Fin r)) : ∀ φ : ∀ i, H i → ℂ, (∀ i ∈ S, φ i ∈ ⨆ c, E i c) → (∀ i, i ∉ S → ∃ c, φ i ∈ E i c) →
    productOfVariables φ ∈ gen E := by
  induction S using Finset.induction_on with
  | empty =>
    intro φ _ h
    choose c hc using fun i => h i (Finset.notMem_empty i)
    exact Submodule.subset_span ⟨c, φ, hc, rfl⟩
  | insert a S ha ih =>
    intro φ h h'
    have key : ∀ x ∈ ⨆ c, E a c, productOfVariables (Function.update φ a x) ∈ gen E := fun x hx => by
      induction hx using Submodule.iSup_induction' with
      | mem c x hx =>
        refine ih _ (fun i hi => ?_) fun i hi => ?_
        · have e : i ≠ a := fun e => ha (e ▸ hi)
          rw [Function.update_of_ne e]
          exact h i (Finset.mem_insert_of_mem hi)
        · by_cases e : i = a
          · subst e
            exact ⟨c, by rwa [Function.update_self]⟩
          · rw [Function.update_of_ne e]
            exact h' i (by simp [e, hi])
      | zero =>
        have : productOfVariables (Function.update φ a 0) = 0 := funext fun y => by rw [productOfVariables_update]; simp
        rw [this]; exact zero_mem _
      | add x y _ _ p q =>
        have : productOfVariables (Function.update φ a (x + y)) = productOfVariables (Function.update φ a x) + productOfVariables (Function.update φ a y) :=
          funext fun z => by rw [Pi.add_apply, productOfVariables_update, productOfVariables_update, productOfVariables_update, Pi.add_apply, add_mul]
        rw [this]; exact add_mem p q
    have := key _ (h a (Finset.mem_insert_self _ _))
    rwa [Function.update_eq_self] at this
theorem productOfVariables_mem_gen (φ : ∀ i, H i → ℂ) (h : ∀ i, φ i ∈ ⨆ c, E i c) : productOfVariables φ ∈ gen E :=
  productOfVariables_mem_gen_aux E Finset.univ φ (fun i _ => h i) fun i hi => (hi (Finset.mem_univ i)).elim
theorem dec_gen (p : ∀ i, C i → Module.End ℂ (H i → ℂ)) (P : (∀ i, C i) → Module.End ℂ ((∀ i, H i) → ℂ))
    (h₁ : ∀ i c, (∀ φ ∈ E i c, p i c φ = φ) ∧ ∀ c', c' ≠ c → ∀ φ ∈ E i c', p i c φ = 0)
    (h₂ : ∀ (c : ∀ i, C i) (φ : ∀ i, H i → ℂ), (∀ i, φ i ∈ ⨆ c, E i c) → P c (productOfVariables φ) = productOfVariables fun i => p i (c i) (φ i))
    (Φ : (∀ i, H i) → ℂ) (hΦ : Φ ∈ gen E) : (Function.support fun c => P c Φ).Finite ∧ Φ = ∑ᶠ c, P c Φ := by
  induction hΦ using Submodule.span_induction with
  | mem Φ h =>
    obtain ⟨c₀, φ, hφ, rfl⟩ := h
    have sup : ∀ i, φ i ∈ ⨆ c, E i c := fun i => le_iSup (E i) (c₀ i) (hφ i)
    have same : P c₀ (productOfVariables φ) = productOfVariables φ := by
      rw [h₂ c₀ φ sup]
      congr 1
      funext i
      exact (h₁ i (c₀ i)).1 _ (hφ i)
    have diff : ∀ c, c ≠ c₀ → P c (productOfVariables φ) = 0 := fun c hc => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      rw [h₂ c φ sup]
      funext y
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by show p i (c i) (φ i) (y i) = 0; rw [(h₁ i (c i)).2 (c₀ i) (Ne.symm hi) _ (hφ i)]; rfl)
    refine ⟨(Set.finite_singleton c₀).subset fun c hc => ?_, ?_⟩
    · by_contra e
      exact hc (diff c e)
    · rw [finsum_eq_single _ c₀ diff, same]
  | zero => simp
  | add x y _ _ a b =>
    simp only [map_add]
    refine ⟨(a.1.union b.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib a.1 b.1, ← a.2, ← b.2]
  | smul t x _ a =>
    simp only [map_smul]
    refine ⟨a.1.subset (Function.support_const_smul_subset t _), ?_⟩
    rw [← smul_finsum' t a.1, ← a.2]
end gen
end AutomorphicRepComparison.V.ProductFunctions
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.ProductFunctions
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open ScalarSubquotient (Ops)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem eqv_ops {V : Submodule ℂ (Fa K n)} {T : Fa K n →ₗ[ℂ] Fa K n} :
    Eqv V T ↔ ∀ φ ∈ V, ∀ A ∈ Ops K n, T (A φ) = A (T φ) :=
  forall₂_congr fun φ _ => (ScalarSubquotient.ops_iff fun A => T (A φ) = A (T φ)).symm
theorem isAdelicLieCompactSubmodule_iSup {ι : Type} (s : ι → Submodule ℂ (Fa K n)) (h : ∀ i, IsAdelicLieCompactSubmodule (s i)) (F : ∀ i, ∀ φ ∈ s i, Fin' φ) :
    (∀ φ ∈ ⨆ i, s i, Fin' φ) ∧ IsAdelicLieCompactSubmodule (⨆ i, s i) := by
  have a : ∀ φ ∈ ⨆ i, s i, Fin' φ := fun φ hφ => by
    induction hφ using Submodule.iSup_induction' with
    | mem i x hx => exact F i x hx
    | zero => exact (InducedModule.finC K n).2.1 0
    | add x y _ _ p q => exact ((InducedModule.finC K n).1 x y p q).1
  refine ⟨a, ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.2 fun φ hφ A hA => ?_⟩
  have L := ScalarSubquotient.line_ops (V := ⨆ i, s i) (fun φ h => (a φ h).sm) A hA
  have : φ ∈ (⨆ i, s i) ∧ A φ ∈ ⨆ i, s i := by
    induction hφ using Submodule.iSup_induction' with
    | mem i x hx => exact ⟨le_iSup s i hx, le_iSup s i (ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.1 (h i) x hx A hA)⟩
    | zero =>
      have e : A 0 = 0 := by simpa using L.2 0 0
      exact ⟨zero_mem _, by rw [e]; exact zero_mem _⟩
    | add x y _ _ p q =>
      refine ⟨add_mem p.1 q.1, ?_⟩
      rw [L.1 x p.1 y q.1]
      exact add_mem p.2 q.2
  exact this.2
theorem proj_ex {Q W : Submodule ℂ (Fa K n)} (sQ : IsAdelicLieCompactSubmodule Q) (sW : IsAdelicLieCompactSubmodule W) (sm : ∀ φ ∈ Q ⊔ W, RankinSelbergTheory.Sm φ) (d : Disjoint Q W) :
    ∃ T : Fa K n →ₗ[ℂ] Fa K n, (∀ f, T f ∈ Q) ∧ (∀ φ ∈ Q, T φ = φ) ∧ (∀ φ ∈ W, T φ = 0) ∧ Eqv (Q ⊔ W) T := by
  obtain ⟨T, t, t'⟩ := ScalarSubquotient.ex_lift Q W
  have a : ∀ φ ∈ Q, T φ = φ := fun φ h => by
    have m : T φ - φ ∈ Q ⊓ W := ⟨Q.sub_mem (t φ) h, t' φ (Submodule.mem_sup_left h)⟩
    rw [d.eq_bot] at m
    exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 m)
  have b : ∀ φ ∈ W, T φ = 0 := fun φ h => by
    have m : T φ ∈ Q ⊓ W := ⟨t φ, by simpa using W.add_mem (t' φ (Submodule.mem_sup_right h)) h⟩
    rw [d.eq_bot] at m
    exact (Submodule.mem_bot ℂ).1 m
  refine ⟨T, t, a, b, eqv_ops.2 fun φ hφ A hA => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hφ
  have L := ScalarSubquotient.line_ops sm A hA
  rw [L.1 x (Submodule.mem_sup_left hx) y (Submodule.mem_sup_right hy), map_add, map_add,
    a _ (ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.1 sQ x hx A hA), b _ (ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.1 sW y hy A hA), a x hx, b y hy, add_zero, add_zero]
def cuspidalSetModule (A : Set (Cusp K (Fin n))) : Submodule ℂ (Fa K n) := ⨆ π : A, fin π.1
section facts
variable (hn : 0 < n)
include hn
theorem irr_f (π : Cusp K (Fin n)) : IsIrreducibleAdelicModule (fin π) := u4 u1 K n hn π
theorem fin_f (π : Cusp K (Fin n)) : ∀ φ ∈ fin π, Fin' φ := fun φ h =>
  ((u5 u1 u2 u4 twP K n hn π).1.2 φ h).1.toFin'
theorem sub_f (π : Cusp K (Fin n)) : ∀ φ ∈ fin π, φ ∈ π.1 := fun φ h => by
  have m : φ ∈ (fin π : Set (Fa K n)) := h
  rw [(u1 K n hn π).1] at m
  exact m.1
theorem set_f (A : Set (Cusp K (Fin n))) : (∀ φ ∈ cuspidalSetModule A, Fin' φ) ∧ IsAdelicLieCompactSubmodule (cuspidalSetModule A) :=
  isAdelicLieCompactSubmodule_iSup _ (fun π => (irr_f hn π.1).1) fun π => fin_f hn π.1
end facts
theorem set_sup {A : Set (Cusp K (Fin n))} {π : Cusp K (Fin n)} (h : π ∈ A) : cuspidalSetModule A = fin π ⊔ cuspidalSetModule (A \ {π}) := by
  refine le_antisymm (iSup_le fun ρ => ?_) (sup_le (le_iSup (fun ρ : A => fin ρ.1) ⟨π, h⟩)
    (iSup_le fun ρ => le_iSup (fun ρ : A => fin ρ.1) ⟨ρ.1, ρ.2.1⟩))
  by_cases e : ρ.1 = π
  · rw [e]; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup (fun ρ : ↥(A \ {π}) => fin ρ.1) ⟨ρ.1, ρ.2, e⟩)
theorem mem_set {S : Finset (Cusp K (Fin n))} {x : Fa K n} (hx : x ∈ cuspidalSetModule (S : Set (Cusp K (Fin n)))) :
    ∃ v : Cusp K (Fin n) → Fa K n, (∀ ρ ∈ S, v ρ ∈ fin ρ) ∧ x = ∑ ρ ∈ S, v ρ := by
  unfold cuspidalSetModule at hx
  induction hx using Submodule.iSup_induction' with
  | mem ρ x hx =>
    refine ⟨fun σ => if σ = ρ.1 then x else 0, fun σ _ => ?_, ?_⟩
    · by_cases e : σ = ρ.1
      · subst e; simpa using hx
      · simp [e]
    · rw [Finset.sum_ite_eq' S ρ.1]
      simp [Finset.mem_coe.1 ρ.2]
  | zero => exact ⟨0, fun _ _ => zero_mem _, by simp⟩
  | add x y _ _ p q =>
    obtain ⟨v, hv, rfl⟩ := p
    obtain ⟨w, hw, rfl⟩ := q
    exact ⟨v + w, fun ρ h => add_mem (hv ρ h) (hw ρ h), by simp [Finset.sum_add_distrib]⟩
def Rel (S : Finset (Cusp K (Fin n))) : Prop :=
  ∀ v : Cusp K (Fin n) → Fa K n, (∀ ρ ∈ S, v ρ ∈ fin ρ) → ∑ ρ ∈ S, v ρ = 0 → ∀ ρ ∈ S, v ρ = 0
theorem disj_rel {S : Finset (Cusp K (Fin n))} (J : Rel S) {π : Cusp K (Fin n)} (h : π ∈ S) :
    Disjoint (fin π) (cuspidalSetModule ((S : Set (Cusp K (Fin n))) \ {π})) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  rw [← Finset.coe_erase] at hx'
  obtain ⟨v, hv, e⟩ := mem_set hx'
  have z := J (fun ρ => if ρ = π then -x else v ρ) (fun ρ hρ => ?_) ?_ π h
  · simpa using z
  · by_cases c : ρ = π
    · subst c; simpa using hx
    · simpa [c] using hv ρ (Finset.mem_erase.2 ⟨c, hρ⟩)
  · rw [← Finset.add_sum_erase S _ h, if_pos rfl, e,
      Finset.sum_congr rfl fun ρ hρ => if_neg (Finset.ne_of_mem_erase hρ)]
    simp
theorem no_meet (hn : 0 < n) {S : Finset (Cusp K (Fin n))} (J : Rel S) {p : Cusp K (Fin n)} (hp : p ∉ S) :
    Disjoint (fin p) (cuspidalSetModule (S : Set (Cusp K (Fin n)))) := by
  rw [Submodule.disjoint_def]
  intro x hx hxV
  by_contra x0
  have I := irr_f hn p
  have sV := (set_f hn (S : Set (Cusp K (Fin n)))).2
  have le : fin p ≤ cuspidalSetModule (S : Set (Cusp K (Fin n))) := by
    rcases I.2.2 (fin p ⊓ cuspidalSetModule (S : Set (Cusp K (Fin n)))) inf_le_left (StableModules.isAdelicLieCompactSubmodule_inf I.1 sV) with z | z
    · exact (x0 ((Submodule.mem_bot ℂ).1 (z ▸ Submodule.mem_inf.2 ⟨hx, hxV⟩))).elim
    · exact z ▸ inf_le_right
  obtain ⟨v, hv, e⟩ := mem_set hxV
  obtain ⟨π, hπ, vn⟩ : ∃ π ∈ S, v π ≠ 0 := by
    by_contra c
    push Not at c
    exact x0 (e.trans (Finset.sum_eq_zero c))
  have ee := set_sup (A := (S : Set (Cusp K (Fin n)))) (Finset.mem_coe.2 hπ)
  obtain ⟨T, t, a, b, q⟩ := proj_ex (irr_f hn π).1 (set_f hn _).2 (fun φ h => ((set_f hn _).1 φ (ee ▸ h)).sm) (disj_rel J hπ)
  have eq' : Eqv (fin p) T := StableModules.eqv_mono (le.trans ee.le) q
  have tx : T x = v π := by
    rw [e, map_sum, ← Finset.add_sum_erase S _ hπ, a _ (hv π hπ), Finset.sum_eq_zero, add_zero]
    intro ρ hρ
    refine b _ ?_
    have hρ' := Finset.mem_erase.1 hρ
    exact le_iSup (fun ρ : ↥((S : Set (Cusp K (Fin n))) \ {π}) => fin ρ.1) ⟨ρ, Finset.mem_coe.2 hρ'.2, hρ'.1⟩ (hv ρ hρ'.2)
  have inj : ∀ φ ∈ fin p, T φ = 0 → φ = 0 := by
    rcases I.2.2 (fin p ⊓ LinearMap.ker T) inf_le_left (End.isAdelicLieCompactSubmodule_inf_ker I.1 eq') with z | z
    · exact fun φ hφ e => (Submodule.mem_bot ℂ).1 (z ▸ Submodule.mem_inf.2 ⟨hφ, e⟩)
    · have m := hx
      rw [← z] at m
      exact (vn (tx ▸ (Submodule.mem_inf.1 m).2)).elim
  have := m1 u1 u6 K n hn p π T eq' fun φ hφ => ⟨sub_f hn π _ (t φ), inj φ hφ⟩
  exact hp (this ▸ hπ)
end AutomorphicRepComparison.V.ProductFunctions
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace ProductFunctions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rel_all (hn : 0 < n) (S : Finset (Cusp K (Fin n))) : Rel S := by
  induction S using Finset.induction_on with
  | empty => exact fun _ _ _ _ h => (Finset.notMem_empty _ h).elim
  | insert p S hp ih =>
    intro v hv hs ρ hρ
    rw [Finset.sum_insert hp] at hs
    have m : ∑ ρ ∈ S, v ρ ∈ cuspidalSetModule (S : Set (Cusp K (Fin n))) := sum_mem fun ρ h =>
      le_iSup (fun ρ : (S : Set (Cusp K (Fin n))) => fin ρ.1) ⟨ρ, Finset.mem_coe.2 h⟩ (hv ρ (Finset.mem_insert_of_mem h))
    have e : v p = -∑ ρ ∈ S, v ρ := eq_neg_of_add_eq_zero_left hs
    have z : v p = 0 := Submodule.disjoint_def.1 (no_meet hn ih hp) _ (hv p (Finset.mem_insert_self _ _)) (e ▸ neg_mem m)
    rw [z, zero_add] at hs
    rcases Finset.mem_insert.1 hρ with rfl | h
    · exact z
    · exact ih v (fun σ h => hv σ (Finset.mem_insert_of_mem h)) hs ρ h
theorem indep (hn : 0 < n) : iSupIndep (fun π : Cusp K (Fin n) => fin π) :=
  (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun S v hv hs => rel_all hn S v hv hs
theorem sig_eq (π : Cusp K (Fin n)) : Sig K n = fin π ⊔ cuspidalSetModule ({π}ᶜ) := by
  refine le_antisymm (iSup_le fun ρ => ?_) (sup_le (le_iSup (fun ρ : Cusp K (Fin n) => fin ρ) π)
    (iSup_le fun ρ => le_iSup (fun ρ : Cusp K (Fin n) => fin ρ) ρ.1))
  by_cases e : ρ = π
  · rw [e]; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup (fun ρ : ↥({π}ᶜ : Set (Cusp K (Fin n))) => fin ρ.1) ⟨ρ, e⟩)
end ProductFunctions
theorem prj : Prj := fun K _ _ n hn => by
  have B := ProductFunctions.isAdelicLieCompactSubmodule_iSup (fun π : Cusp K (Fin n) => fin π) (fun π => (ProductFunctions.irr_f hn π).1) (ProductFunctions.fin_f hn)
  have ex : ∀ π : Cusp K (Fin n), ∃ T : Fa K n →ₗ[ℂ] Fa K n, (∀ f, T f ∈ fin π) ∧ (∀ φ ∈ fin π, T φ = φ) ∧
      (∀ φ ∈ ProductFunctions.cuspidalSetModule ({π}ᶜ), T φ = 0) ∧ Eqv (fin π ⊔ ProductFunctions.cuspidalSetModule ({π}ᶜ)) T := fun π =>
    ProductFunctions.proj_ex (ProductFunctions.irr_f hn π).1 (ProductFunctions.set_f hn _).2 (fun φ h => (B.1 φ (show φ ∈ Sig K n by rw [ProductFunctions.sig_eq π]; exact h)).sm)
      ((ProductFunctions.indep hn π).mono_right (iSup_le fun ρ => le_iSup₂_of_le ρ.1 ρ.2 le_rfl))
  choose p h₁ h₂ h₃ h₄ using ex
  refine ⟨B.2, B.1, p, fun π => ⟨by rw [ProductFunctions.sig_eq π]; exact h₄ π, fun φ _ => h₁ π φ, h₂ π, fun π' e φ hφ => h₃ π φ ?_⟩⟩
  exact le_iSup (fun ρ : ↥({π}ᶜ : Set (Cusp K (Fin n))) => fin ρ.1) ⟨π', e⟩ hφ
theorem tensorOperatorExistence_holds : TensorOperatorExistence := fun K _ _ r m hm => by
  refine ⟨fun p => ?_, fun p P h₁ h₂ Φ hΦ => ?_⟩
  · obtain ⟨P, hP⟩ := ProductFunctions.exists_end_productOfVariables p Finset.univ
    exact ⟨P, fun φ _ => by
      have e := hP φ
      simp only [Finset.mem_univ, if_true] at e
      exact e⟩
  · have l : leviTensorSpace K m ≤ ProductFunctions.gen (fun i (π : Cusp K (Fin (m i))) => fin π) := Submodule.span_le.2 (by
      rintro _ ⟨φ, hφ, rfl⟩
      exact ProductFunctions.productOfVariables_mem_gen _ φ hφ)
    have d := ProductFunctions.dec_gen (fun i (π : Cusp K (Fin (m i))) => fin π) p P h₁ (fun c φ hφ => h₂ c φ hφ) Φ (l hΦ)
    refine ⟨d.1, fun z => ?_⟩
    rw [d.2]
    simp [z]
end AutomorphicRepComparison.V
end
end
