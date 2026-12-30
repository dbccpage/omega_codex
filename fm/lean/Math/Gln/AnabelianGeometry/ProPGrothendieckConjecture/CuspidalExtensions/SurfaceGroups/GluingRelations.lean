import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DoublingRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {F D Q : Type} [Group F] [TopologicalSpace F] [Pf F] [Group D] [TopologicalSpace D] [Pf D]
  [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p g (n + 1) F)
omit [Pf F] [Pf D] in
theorem map_last_cusp_eq_inv (f : F →ₜ* D) : f (S.c (Fin.last n) (ofAdd 1)) =
    (dbR (fun i => f (S.a i)) (fun i => f (S.b i)) * (List.ofFn fun j : Fin n => f (S.c j.castSucc (ofAdd 1))).prod)⁻¹ := by
  have := map_surface_rel f.toMonoidHom S.a S.b (fun i => S.c i (ofAdd 1))
  rw [S.one, map_one] at this
  exact (rel_eq_one_iff_last_eq _ _ _).1 this.symm

theorem exists_continuousHom_of_free_generators (U : SurfaceUniversalProperty) (hD : IsProPGroup₃ p D) (u v : Fin g → D) (w : Fin n → D) :
    ∃ f : F →ₜ* D, (∀ i, f (S.a i) = u i) ∧ (∀ i, f (S.b i) = v i) ∧ ∀ j : Fin n, f (S.c j.castSucc (ofAdd 1)) = w j := by
  obtain ⟨f, ⟨h1, h2, h3⟩, -⟩ := U p g (n + 1) F S D hD u v (Fin.snoc (α := fun _ => D) w (dbR u v * (List.ofFn w).prod)⁻¹)
    (by rw [rel_eq_one_iff_last_eq]; simp)
  exact ⟨f, h1, h2, fun j => by simp [h3]⟩

theorem continuousHom_ext_of_free_generators (U : SurfaceUniversalProperty) (hD : IsProPGroup₃ p D) (f f' : F →ₜ* D) (h1 : ∀ i, f (S.a i) = f' (S.a i)) (h2 : ∀ i, f (S.b i) = f' (S.b i))
    (h3 : ∀ j : Fin n, f (S.c j.castSucc (ofAdd 1)) = f' (S.c j.castSucc (ofAdd 1))) : f = f' := by
  refine (U p g (n + 1) F S D hD (fun i => f' (S.a i)) (fun i => f' (S.b i)) (fun i => f' (S.c i (ofAdd 1)))
    ((rel_eq_one_iff_last_eq _ _ _).2 (map_last_cusp_eq_inv S f'))).unique ⟨h1, h2, fun j => ?_⟩ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  induction j using Fin.lastCases with
  | last => simp only [map_last_cusp_eq_inv, h1, h2, h3]
  | cast j => exact h3 j

def doubleGluingRelations (f f' : F →ₜ* D) (s : Fin n → D) : Prop := f (S.c (Fin.last n) (ofAdd 1)) = f' (S.c (Fin.last n) (ofAdd 1)) ∧
  ∀ j : Fin n, f (S.c j.castSucc (ofAdd 1)) = s j * f' (S.c j.castSucc (ofAdd 1)) * (s j)⁻¹
def doubleFirstGenerators {D : Type} [Group D] (f f' : F → D) (s : Fin n → D) : Fin (g + g + n) → D :=
  Fin.append (Fin.append (fun i => f' (S.b i.rev)) fun i => f (S.a i)) (conjByPartialProd (fun j => f' (S.c j.castSucc (ofAdd 1))) s)
def doubleSecondGenerators {D : Type} [Group D] (f f' : F → D) : Fin (g + g + n) → D :=
  Fin.append (Fin.append (fun i => f' (S.a i.rev)) fun i => f (S.b i))
    (conjByPartialProd (fun j => f' (S.c j.castSucc (ofAdd 1))) fun j => f' (S.c j.castSucc (ofAdd 1)))

omit [Pf F] in
theorem map_double_generators {D E : Type} [Group D] [Group E] (φ : D →* E) (f f' : F → D) (s : Fin n → D) (k) :
    φ (doubleFirstGenerators S f f' s k) = doubleFirstGenerators S (φ ∘ f) (φ ∘ f') (φ ∘ s) k ∧ φ (doubleSecondGenerators S f f' k) = doubleSecondGenerators S (φ ∘ f) (φ ∘ f') k := by
  induction k using Fin.addCases with
  | left k => induction k using Fin.addCases <;> simp only [doubleFirstGenerators, doubleSecondGenerators, Fin.append_left, Fin.append_right, Function.comp_apply, and_self]
  | right k => simp only [doubleFirstGenerators, doubleSecondGenerators, Fin.append_right, map_conjByPartialProd₂]; exact ⟨rfl, rfl⟩

omit [Pf F] [Pf D] in
theorem doubleGluingRelations_iff_rel (f f' : F →ₜ* D) (s : Fin n → D) (h : ∀ j : Fin n, f (S.c j.castSucc (ofAdd 1)) = s j * f' (S.c j.castSucc (ofAdd 1)) * (s j)⁻¹)
    (c : Fin 0 → D) : doubleGluingRelations S f f' s ↔ rel (doubleFirstGenerators S f f' s) (doubleSecondGenerators S f f') c = 1 := by
  rw [doubleFirstGenerators, doubleSecondGenerators, doubled_rel_eq_one_iff (fun i => f (S.a i)) (fun i => f (S.b i)) (fun i => f' (S.a i)) (fun i => f' (S.b i)), doubleGluingRelations, map_last_cusp_eq_inv, map_last_cusp_eq_inv, inv_inj]
  simp only [h, implies_true, and_true]

theorem exists_doubleGluingRelations_generators_eq (U : SurfaceUniversalProperty) (T : ProPSurfaceGroup p (g + g + n) 0 Q) : ∃ (i i' : F →ₜ* Q) (t : Fin n → Q), doubleGluingRelations S i i' t ∧ T.a = doubleFirstGenerators S i i' t ∧ T.b = doubleSecondGenerators S i i' := by
  obtain ⟨y, t, hy, ht⟩ := conjByPartialProd_surjective (fun j => T.a (Fin.natAdd _ j)) (fun j => T.b (Fin.natAdd _ j))
  obtain ⟨i, h1, h2, h3⟩ := exists_continuousHom_of_free_generators S U T.pro (fun k => T.a (Fin.castAdd n (Fin.natAdd g k))) (fun k => T.b (Fin.castAdd n (Fin.natAdd g k)))
    (fun j => t j * y j * (t j)⁻¹)
  obtain ⟨i', k1, k2, k3⟩ := exists_continuousHom_of_free_generators S U T.pro (fun k => T.b (Fin.castAdd n (Fin.castAdd g k.rev))) (fun k => T.a (Fin.castAdd n (Fin.castAdd g k.rev))) y
  have H : ∀ k, T.a k = doubleFirstGenerators S i i' t k ∧ T.b k = doubleSecondGenerators S i i' k := fun k => by
    induction k using Fin.addCases with
    | left k => induction k using Fin.addCases <;> simp only [doubleFirstGenerators, doubleSecondGenerators, Fin.append_left, Fin.append_right, h1, h2, k1, k2, Fin.rev_rev, and_self]
    | right k => simp only [doubleFirstGenerators, doubleSecondGenerators, Fin.append_right, k3]; exact ⟨(congrFun ht k).symm, (congrFun hy k).symm⟩
  have ha : T.a = doubleFirstGenerators S i i' t := funext fun k => (H k).1
  have hb : T.b = doubleSecondGenerators S i i' := funext fun k => (H k).2
  refine ⟨i, i', t, (doubleGluingRelations_iff_rel S i i' t (fun j => by rw [h3, k3]) fun i => T.c i (ofAdd 1)).2 ?_, ha, hb⟩
  rw [← ha, ← hb]; exact T.one

variable {S} {T : ProPSurfaceGroup p (g + g + n) 0 Q} {i i' : F →ₜ* Q} {t : Fin n → Q}
theorem exists_lift_of_doubleGluingRelations (U : SurfaceUniversalProperty) (hG : doubleGluingRelations S i i' t) (ha : T.a = doubleFirstGenerators S i i' t) (hb : T.b = doubleSecondGenerators S i i') (hD : IsProPGroup₃ p D) (f f' : F →ₜ* D) (s : Fin n → D)
    (h : doubleGluingRelations S f f' s) : ∃ φ : Q →ₜ* D, (∀ x, φ (i x) = f x) ∧ (∀ x, φ (i' x) = f' x) ∧ ∀ j, φ (t j) = s j := by
  obtain ⟨φ, ⟨h1, h2, -⟩, -⟩ := U p _ 0 Q T D hD _ _ Fin.elim0 ((doubleGluingRelations_iff_rel S f f' s h.2 _).1 h)
  have k1 : ∀ k, doubleFirstGenerators S (φ ∘ i) (φ ∘ i') (φ ∘ t) k = doubleFirstGenerators S f f' s k := fun k => by
    rw [← h1, ha]; exact (map_double_generators S φ.toMonoidHom i i' t k).1.symm
  have k2 : ∀ k, doubleSecondGenerators S (φ ∘ i) (φ ∘ i') k = doubleSecondGenerators S f f' k := fun k => by
    rw [← h2, hb]; exact (map_double_generators S φ.toMonoidHom i i' t k).2.symm
  obtain ⟨e1, e2⟩ := conjByPartialProd_injective (funext fun j => by simpa only [doubleSecondGenerators, Fin.append_right] using k2 (Fin.natAdd _ j))
    (funext fun j => by simpa only [doubleFirstGenerators, Fin.append_right] using k1 (Fin.natAdd _ j))
  have e1 : ∀ j : Fin n, φ (i' (S.c j.castSucc (ofAdd 1))) = f' (S.c j.castSucc (ofAdd 1)) := congrFun e1
  have e2 : ∀ j, φ (t j) = s j := congrFun e2
  refine ⟨φ, DFunLike.congr_fun (continuousHom_ext_of_free_generators S U hD (φ.comp i) f (fun k => ?_) (fun k => ?_) fun j => ?_),
    DFunLike.congr_fun (continuousHom_ext_of_free_generators S U hD (φ.comp i') f' (fun k => ?_) (fun k => ?_) e1), e2⟩
  · simpa only [ContinuousMonoidHom.coe_comp, doubleFirstGenerators, Fin.append_left, Fin.append_right] using k1 (Fin.castAdd n (Fin.natAdd g k))
  · simpa only [ContinuousMonoidHom.coe_comp, doubleSecondGenerators, Fin.append_left, Fin.append_right] using k2 (Fin.castAdd n (Fin.natAdd g k))
  · change φ (i _) = _
    rw [hG.2, h.2, map_mul, map_mul, map_inv, e1, e2]
  · simpa only [ContinuousMonoidHom.coe_comp, doubleSecondGenerators, Fin.append_left, Fin.rev_rev] using k2 (Fin.castAdd n (Fin.castAdd g k.rev))
  · simpa only [ContinuousMonoidHom.coe_comp, doubleFirstGenerators, Fin.append_left, Fin.rev_rev] using k1 (Fin.castAdd n (Fin.castAdd g k.rev))

omit [Pf F] in
theorem surjective_of_double_generators_mem_range (N : SurfaceGeneratorsDense₂) (ha : T.a = doubleFirstGenerators S i i' t) (hb : T.b = doubleSecondGenerators S i i') (τ : Q →ₜ* Q) (h1 : ∀ x, i x ∈ τ.toMonoidHom.range)
    (h2 : ∀ x, i' x ∈ τ.toMonoidHom.range) (h3 : ∀ j, t j ∈ τ.toMonoidHom.range) : Function.Surjective τ := by
  choose f hf using h1
  choose f' hf' using h2
  choose s hs using h3
  have H := map_double_generators S τ.toMonoidHom f f' s
  rw [show τ.toMonoidHom ∘ f = i from funext hf, show τ.toMonoidHom ∘ f' = i' from funext hf', show τ.toMonoidHom ∘ s = t from funext hs,
    ← ha, ← hb] at H
  have hle : Subgroup.closure (Set.range T.a ∪ Set.range T.b ∪ Set.range fun i => T.c i (ofAdd 1)) ≤ τ.toMonoidHom.range := by
    rw [Subgroup.closure_le]
    rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
    · exact ⟨_, (H k).1⟩
    · exact ⟨_, (H k).2⟩
    · exact k.elim0
  have hd : Dense (Set.range τ) := (N p _ 0 Q T).mono hle
  rw [← Set.range_eq_univ, ← (isCompact_range (map_continuous τ)).isClosed.closure_eq]
  exact hd.closure_eq

omit [Pf F] [Pf Q] in
theorem double_alternating_form_eq (ha : T.a = doubleFirstGenerators S i i' t) (hb : T.b = doubleSecondGenerators S i i') (l m : Q →ₜ* Multiplicative ℤ_[p]) :
    T.om l m = S.om (l ∘ i) (m ∘ i) - S.om (l ∘ i') (m ∘ i') + ∑ j : Fin n, (toAdd (l (t j)) * toAdd (m (i' (S.c j.castSucc (ofAdd 1)))) -
      toAdd (l (i' (S.c j.castSucc (ofAdd 1)))) * toAdd (m (t j))) := by
  simp only [ProPSurfaceGroup.om, ha, hb, doubleFirstGenerators, doubleSecondGenerators, Fin.sum_univ_add, Fin.append_left, Fin.append_right, conjByPartialProd, map_mul, map_inv, mul_inv_cancel_comm,
    Function.comp_apply, add_left_inj]
  rw [sub_eq_neg_add, add_left_inj, ← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun k => by simp
end
end ProPGrothendieck.CuspidalExtension
