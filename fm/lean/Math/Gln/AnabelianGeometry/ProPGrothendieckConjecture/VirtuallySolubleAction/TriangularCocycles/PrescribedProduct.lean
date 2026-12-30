import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Slices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.BoundedFunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {U I : Type} [Group U] {Ψ : Pt p (I → U)} {D : Finset I} {d : I} {γ : Pt p U}
theorem prod_co_apply_eq_apply_ite (Ψ : Pt p (I → U)) (D : Finset I) (u) : (∏ i ∈ D, co Ψ i) u = Ψ fun j => if j ∈ D then u else 1 := by
  induction D using Finset.induction_on with
  | empty => exact (map_one Ψ).symm
  | insert i D n h =>
    rw [Finset.prod_insert n, MonoidHom.mul_apply, h]
    refine (Ψ.map_mul _ _).symm.trans (congrArg Ψ (funext fun j => ?_))
    by_cases e : j = i <;> simp [e, n]
variable (Ψ D d γ) in
def adjustToPrescribedProduct : Pt p (I → U) := Ψ * (invCharacter (∏ i ∈ D, co Ψ i) * γ).comp (Pi.evalMonoidHom _ d)
theorem adjustToPrescribedProduct_apply (y) : adjustToPrescribedProduct Ψ D d γ y = Ψ (y * fun j => if j ∈ D then (y d)⁻¹ else 1) * γ (y d) := by rw [map_mul, ← prod_co_apply_eq_apply_ite, mul_assoc]; rfl
theorem coordinate_adjustToPrescribedProduct (j) : co (adjustToPrescribedProduct Ψ D d γ) j = co Ψ j * if j = d then invCharacter (∏ i ∈ D, co Ψ i) * γ else 1 := MonoidHom.ext fun u => by
  split_ifs with e
  · subst e; simp [adjustToPrescribedProduct]
  · simp [adjustToPrescribedProduct, Ne.symm e]
theorem coordinate_adjustToPrescribedProduct_of_ne {j} (n : j ≠ d) : co (adjustToPrescribedProduct Ψ D d γ) j = co Ψ j := by rw [coordinate_adjustToPrescribedProduct, if_neg n, mul_one]
theorem prod_coordinate_adjustToPrescribedProduct (m : d ∈ D) : ∏ i ∈ D, co (adjustToPrescribedProduct Ψ D d γ) i = γ := by
  simp only [coordinate_adjustToPrescribedProduct, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos m]
  rw [← mul_assoc, mul_comm _ (invCharacter _), invCharacter_mul_self, one_mul]
theorem adjustToPrescribedProduct_prod_self : adjustToPrescribedProduct Ψ D d (∏ i ∈ D, co Ψ i) = Ψ := by rw [adjustToPrescribedProduct, invCharacter_mul_self, MonoidHom.one_comp, mul_one]
variable [TopologicalSpace U]
theorem continuous_pi_ite_mem_one : Continuous fun (u : U) (j : I) => if j ∈ D then u else 1 := continuous_pi fun j => by split_ifs; exacts [continuous_id, continuous_const]
variable [IsTopologicalGroup U]
theorem continuous_mul_ite_mem_inv : Continuous fun y : I → U => y * fun j => if j ∈ D then (y d)⁻¹ else 1 := continuous_id.mul (continuous_pi_ite_mem_one.comp (continuous_apply d).inv)
theorem continuous_adjustToPrescribedProduct (c : Continuous Ψ) (c' : Continuous γ) : Continuous (adjustToPrescribedProduct Ψ D d γ) := ((c.comp continuous_mul_ite_mem_inv).mul (c'.comp (continuous_apply d))).congr fun y => (adjustToPrescribedProduct_apply y).symm
end
theorem prescribedProduct_holds : ProductSliceStatement := by
  rintro p _ U _ _ _ ⟨f1, f2, f3, n, x, θ, f4, f5, f6⟩ I _ B P S hP hS
  have u : IsUniversalCharacterBasis x θ := ⟨f1, f2, f3, f4, f5, f6⟩
  obtain ⟨θ', u'⟩ := exists_isUniversalCharacterBasis_pi u I
  have kr := boundedRingNoetherianFactorial_holds p _ (fv_holds₂ u')
  have := kr.2.1.1
  have pb := kr.2.2.2.2.2
  have gt := (boundedFunctionRingProperties_of_noetherianFactorial boundedRingNoetherianFactorial_holds mk_holds p _ _ _ θ' u'.2.2.1 u'.2.2.2.1 u'.2.2.2.2.1 u'.2.2.2.2.2).2.1
  have hπ : ∏ i ∈ B, co P i ∈ FiniteOrderCharacters₂ p U := by
    have := IsLocallyConstant.comp_continuous hP (continuous_pi_ite_mem_one (D := B))
    exact show IsLocallyConstant _ by rw [funext (prod_co_apply_eq_apply_ite P B)]; exact this
  have mS : ∀ Ψ, Ψ ∈ S ↔ ∏ i ∈ B, co Ψ i = ∏ i ∈ B, co P i := fun _ => hS ▸ .rfl
  obtain ⟨ρ, r1, r2, r3, r4, r5⟩ : ∃ ρ : Pt p (I → U) → Pt p (I → U), (∀ φ ∈ BoundedCharacterFunctions p _, φ ∘ ρ ∈ BoundedCharacterFunctions p _) ∧ (∀ Ψ : Pt p _, Continuous Ψ → Continuous (ρ Ψ)) ∧ (∀ Ψ ∈ FiniteOrderCharacters₂ p _, ρ Ψ ∈ FiniteOrderCharacters₂ p _) ∧ (∀ Ψ, ρ Ψ ∈ S) ∧ ∀ Ψ ∈ S, ρ Ψ = Ψ := by
    obtain rfl | ⟨b, m⟩ := B.eq_empty_or_nonempty
    · exact ⟨id, fun _ => id, fun _ => id, fun _ => id, fun _ => (mS _).2 rfl, fun _ _ => rfl⟩
    have z := IsLocallyConstant.comp_continuous hπ (continuous_apply (A := fun _ : I => U) b)
    refine ⟨(adjustToPrescribedProduct · B b (∏ i ∈ B, co P i)), pb _ _ _ ((∏ i ∈ B, co P i).comp (Pi.evalMonoidHom _ b)) z continuous_mul_ite_mem_inv fun _ => adjustToPrescribedProduct_apply, fun _ c => continuous_adjustToPrescribedProduct c hπ.continuous, fun Ψ c => ?_, fun _ => (mS _).2 (prod_coordinate_adjustToPrescribedProduct m),
      fun Ψ s => by rw [← (mS _).1 s]; exact adjustToPrescribedProduct_prod_self⟩
    have := (IsLocallyConstant.comp_continuous c (continuous_mul_ite_mem_inv (D := B) (d := b))).mul z
    exact show IsLocallyConstant (adjustToPrescribedProduct Ψ B b _) by rw [funext adjustToPrescribedProduct_apply]; exact this
  have up : ∀ {R}, HoldsOffThinSubset S R → HoldsOffThinSet fun Ψ => R (ρ Ψ) := fun ⟨φ, a, ⟨Ψ, s, c, n⟩, k⟩ => ⟨_, r1 φ a, ⟨Ψ, trivial, c, by rwa [Function.comp, r5 Ψ s]⟩, fun Ψ _ c => k _ (r4 Ψ) (r2 Ψ c)⟩
  have ce : ∀ i {α : Pt p U}, Continuous α → Continuous (α.comp (Pi.evalMonoidHom (fun _ : I => U) i)) ∧ co (α.comp (Pi.evalMonoidHom _ i)) i = α := fun i α c => ⟨c.comp (continuous_apply i), MonoidHom.ext fun y => by simp⟩
  have dn : ∀ (V : Type) [Group V] [TopologicalSpace V] [CompactSpace V] (j : V → I → U) (ω : Pt p (I → U) → Pt p V), Continuous j → (∀ Ψ y, ω Ψ y = Ψ (j y)) →
      (∀ ψ : Pt p V, Continuous ψ → ∃ Ψ ∈ S, Continuous Ψ ∧ ω Ψ = ψ) → ∀ R, HoldsOffThinSet R → HoldsOffThinSubset S fun Ψ => R (ω Ψ) := by
    rintro V _ _ _ j ω c e su R ⟨φ, m, ⟨ψ, -, a, n⟩, k⟩
    obtain ⟨Ψ, s, b, rfl⟩ := su ψ a
    exact ⟨_, pb V j ω 1 (.const 1) c (fun _ _ => (e _ _).trans (mul_one _).symm) φ m, ⟨Ψ, s, b, n⟩, fun Ψ _ b => k _ trivial ((b.comp c).congr fun y => (e Ψ y).symm)⟩
  refine ⟨⟨⟨{A | ∃ R, HoldsOffThinSubset S R ∧ ∀ Ψ : ContinuousCharacterPoint p (I → U), Ψ.1 ∈ FiniteOrderCharacters₂ p _ → Ψ.1 ∈ S → R Ψ.1 → Ψ ∈ A}, ?_, fun ⟨R, t, k⟩ l => ⟨R, t, fun Ψ a b c => l (k Ψ a b c)⟩, ?_⟩, ⟨fun e => ?_⟩, ?_, fun R t => ⟨R, t, fun _ _ _ => id⟩⟩, fun i ni => ?_⟩
  rotate_left
  · rintro A A' ⟨R, ⟨φ, a, n, k⟩, l⟩ ⟨R', ⟨φ', a', n', k'⟩, l'⟩
    obtain ⟨Ψ, -, c, o⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain (up (R := (φ · ≠ 0)) ⟨φ, a, n, fun _ _ _ => id⟩) (up (R := (φ' · ≠ 0)) ⟨φ', a', n', fun _ _ _ => id⟩))
    exact ⟨fun Ψ => R Ψ ∧ R' Ψ, ⟨_, mul_mem_boundedFunctions a a', ⟨_, r4 Ψ, r2 Ψ c, mul_ne_zero o.1 o.2⟩, fun Ψ s c o => ⟨k Ψ s c (left_ne_zero_of_mul o), k' Ψ s c (right_ne_zero_of_mul o)⟩⟩, fun Ψ a b c => ⟨l Ψ a b c.1, l' Ψ a b c.2⟩⟩
  · obtain ⟨R, t, k⟩ := Filter.empty_mem_iff_bot.2 e
    obtain ⟨Ψ, a, b⟩ := exists_finiteOrderCharacter_satisfying (gt _ (up t))
    exact k ⟨_, (r3 Ψ a).continuous⟩ (r3 Ψ a) (r4 Ψ) b
  rotate_left 2
  iterate 2 exact ⟨fun _ => True, ⟨_, character_apply_mem_boundedFunctions 1, ⟨P, (mS _).2 rfl, hP.continuous, by simp⟩, fun _ _ _ _ => trivial⟩, by simp +contextual⟩
  have fx : ∀ α : Pt p U, Continuous α → ∃ Ψ ∈ S, Continuous Ψ ∧ co Ψ i = α := fun α c => by
    obtain e | ⟨b, m⟩ := (B.erase i).eq_empty_or_nonempty
    · obtain rfl := ((Finset.erase_eq_empty_iff _ _).1 e).resolve_right ni
      exact ⟨α.comp (Pi.evalMonoidHom _ i), (mS _).2 rfl, ce i c⟩
    · exact ⟨adjustToPrescribedProduct _ B b _, (mS _).2 (prod_coordinate_adjustToPrescribedProduct (Finset.mem_of_mem_erase m)), continuous_adjustToPrescribedProduct (ce i c).1 hπ.continuous, (coordinate_adjustToPrescribedProduct_of_ne (Finset.ne_of_mem_erase m).symm).trans (ce i c).2⟩
  have cs : Continuous (Pi.mulSingle (M := fun _ : I => U) i) := continuous_mulSingle (A := fun _ : I => U) i
  refine ⟨dn U _ (co · i) cs (fun _ _ => rfl) fx, fun T R t1 t2 => dn (U × U) (fun y => Pi.mulSingle i y.1 * fun j => if j ∈ T then y.2 else 1) _ ((cs.comp continuous_fst).mul (continuous_pi_ite_mem_one.comp continuous_snd))
    (fun Ψ y => by rw [MonoidHom.coprod_apply, prod_co_apply_eq_apply_ite, map_mul]; rfl) (fun ψ c => ?_) R⟩
  have c1 : Continuous (ψ.comp (.inl _ _)) := c.comp (.prodMk_left 1)
  have c2 : Continuous (ψ.comp (.inr _ _)) := c.comp (.prodMk_right 1)
  suffices ∃ Ψ ∈ S, Continuous Ψ ∧ co Ψ i = ψ.comp (.inl _ _) ∧ ∏ j ∈ T, co Ψ j = ψ.comp (.inr _ _) from this.imp fun Ψ k => ⟨k.1, k.2.1, by rw [k.2.2.1, k.2.2.2, MonoidHom.coprod_unique]⟩
  by_cases o : T.erase i ⊆ B.erase i
  · obtain ⟨b, m, n⟩ := Finset.exists_of_ssubset (o.ssubset_of_ne t2)
    obtain ⟨t, mt⟩ := Finset.nonempty_iff_ne_empty.2 t1
    have bi := Finset.ne_of_mem_erase m
    refine ⟨adjustToPrescribedProduct (adjustToPrescribedProduct _ T t _) B b _, (mS _).2 (prod_coordinate_adjustToPrescribedProduct (Finset.mem_of_mem_erase m)), continuous_adjustToPrescribedProduct (continuous_adjustToPrescribedProduct (ce i c1).1 c2) hπ.continuous, (coordinate_adjustToPrescribedProduct_of_ne bi.symm).trans ((coordinate_adjustToPrescribedProduct_of_ne (Finset.ne_of_mem_erase mt).symm).trans (ce i c1).2),
      (Finset.prod_congr rfl fun j k => coordinate_adjustToPrescribedProduct_of_ne fun e : j = b => n (Finset.mem_erase.2 ⟨bi, e ▸ k⟩)).trans (prod_coordinate_adjustToPrescribedProduct (Finset.mem_of_mem_erase mt))⟩
  · obtain ⟨t, m, n⟩ := Finset.not_subset.1 o
    obtain ⟨Ψ, s, c, e⟩ := fx _ c1
    have ti := Finset.ne_of_mem_erase m
    exact ⟨adjustToPrescribedProduct Ψ T t _, (mS _).2 ((Finset.prod_congr rfl fun j k => coordinate_adjustToPrescribedProduct_of_ne fun e : j = t => n (Finset.mem_erase.2 ⟨ti, e ▸ k⟩)).trans ((mS _).1 s)), continuous_adjustToPrescribedProduct c c2, (coordinate_adjustToPrescribedProduct_of_ne ti.symm).trans e, prod_coordinate_adjustToPrescribedProduct (Finset.mem_of_mem_erase m)⟩
theorem prescribedProduct_of_base_properties (_ : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist) : ProductSliceStatement := prescribedProduct_holds
end ProPGrothendieck.VirtuallySolubleAction
