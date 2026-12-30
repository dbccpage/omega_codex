import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.StableSubspace

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k} {Γ : Type} [Group Γ] {τ : Γ → (k ≃+* k)} {R : ℕ}

def coordinateExtendByZero (k : Type) [Field k] {n : ℕ} (e : Fin n → Fin R) : (Fin n → k) →ₗ[k] (Fin R → k) where
  toFun := fun x => ∑ l, x l • Pi.single (e l) (1 : k)
  map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := fun a x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem ext_def {n : ℕ} (e : Fin n → Fin R) (x : Fin n → k) :
    coordinateExtendByZero k e x = ∑ l, x l • Pi.single (e l) (1 : k) := rfl

theorem ext_in {n : ℕ} {e : Fin n → Fin R} (he : Function.Injective e) (x : Fin n → k) (l : Fin n) :
    coordinateExtendByZero k e x (e l) = x l := by
  rw [ext_def, Finset.sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have h : e l ≠ e b := fun h => hb (he h).symm
    simp [Pi.single_eq_of_ne h]
  · simp

theorem coordinateExtendByZero_apply_of_ne {n : ℕ} {e : Fin n → Fin R} (x : Fin n → k) {i : Fin R} (hi : ∀ l, i ≠ e l) :
    coordinateExtendByZero k e x i = 0 := by
  rw [ext_def, Finset.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [Pi.single_eq_of_ne (hi l)]

theorem extend_vectorMap (σ : k ≃+* k) {n : ℕ} (e : Fin n → Fin R) (x : Fin n → k) :
    coordinateExtendByZero k e (vectorMap σ x) = vectorMap σ (coordinateExtendByZero k e x) := by
  rw [ext_def, ext_def, vectorMap_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [vectorMap_smul, vectorMap_single_one, vectorMap_apply]

theorem exists_complementary_coordinates {n : ℕ} (e : Fin n → Fin R) (hn : 0 < n) :
    ∃ (n' : ℕ) (e' : Fin n' → Fin R), n' < R ∧ Function.Injective e' ∧ (∀ l l', e l ≠ e' l') ∧
      ∀ i, (∃ l, e l = i) ∨ ∃ l, e' l = i := by
  classical
  let T := {i : Fin R // i ∉ Set.range e}
  let q := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun l => (q l).1, ?_, Subtype.val_injective.comp q.injective, ?_, ?_⟩
  · have h : Fintype.card T < Fintype.card (Fin R) := Fintype.card_subtype_lt (x := e ⟨0, hn⟩) (by simp)
    rwa [Fintype.card_fin] at h
  · intro l l' h
    exact (q l').2 ⟨l, h⟩
  · intro i
    by_cases h : i ∈ Set.range e
    · exact Or.inl h
    · exact Or.inr ⟨q.symm ⟨i, h⟩, by simp⟩

theorem exists_fixed_matrix_of_stable_quotient (hE : Der E) (hc : ∀ γ, Comm E (τ γ)) (B : Matrix (Fin R) (Fin R) k)
    (hB : ∀ γ i j, τ γ (B i j) = B i j) (W : Submodule k (Fin R → k)) (hS : IsStableSubmodule₈ (nb E B) W)
    (hG : isGroupStableSubspace τ W) (hW : W ≠ ⊥) :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) k) (f : (Fin R → k) →ₗ[k] (Fin n → k)), n < R ∧
      (∀ γ i j, τ γ (M i j) = M i j) ∧ (∀ v, f v = 0 → v ∈ W) ∧
      ∀ v, f (nb E B v) = nb E M (f v) := by
  obtain ⟨n, e, -, h⟩ := exists_bijective_coordinateRestriction W _ (le_finrank_of_surjective_coordinateRestriction W)
  have hn : 0 < n := by
    rw [← finrank_eq_of_bijective_coordinateRestriction W n e h]
    exact Nat.pos_of_ne_zero fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
  obtain ⟨n', e', hlt, he', hd, hcov⟩ := exists_complementary_coordinates e hn
  let q : (Fin R → k) →ₗ[k] (Fin n' → k) := (LinearMap.funLeft k k e').comp
    (LinearMap.id - (graphSection₂ W e h).comp (LinearMap.funLeft k k e))
  have hq : ∀ v, q v = LinearMap.funLeft k k e' (v - graphSection₂ W e h (LinearMap.funLeft k k e v)) := fun _ => rfl
  have hz : ∀ v, q v = 0 → v ∈ W := by
    intro v hv
    have h1 : v = graphSection₂ W e h (LinearMap.funLeft k k e v) := by
      funext i
      rcases hcov i with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact (congrFun (funLeft_graphSection W e h (LinearMap.funLeft k k e v)) l).symm
      · have h2 := congrFun hv l
        rw [hq] at h2
        exact sub_eq_zero.mp h2
    rw [h1]
    exact graphSection_mem W e h _
  have hqW : ∀ v ∈ W, q v = 0 := fun v hv => by rw [hq, graphSection_funLeft W e h hv, sub_self, map_zero]
  have hqs : ∀ x, q (coordinateExtendByZero k e' x) = x := by
    intro x
    have h1 : LinearMap.funLeft k k e (coordinateExtendByZero k e' x) = 0 := by
      funext l
      exact coordinateExtendByZero_apply_of_ne x (hd l)
    rw [hq, h1, map_zero, sub_zero]
    funext l
    exact ext_in he' x l
  obtain ⟨M, hM, hM'⟩ := exists_fixed_matrix_of_fixed_frame hE hc B hB ⊤ q (coordinateExtendByZero k e')
    (fun γ v => by rw [hq, hq, funLeft_vectorMap, section_vectorMap W hG, ← vectorMap_sub, funLeft_vectorMap])
    (fun γ x => extend_vectorMap _ e' x) (fun _ => Submodule.mem_top) hqs
    (fun v _ h0 => hqW _ (hS v (hz v h0)))
  exact ⟨n', M, q, hlt, hM, hz, fun v => hM' v Submodule.mem_top⟩

end
end AbsoluteGrothendieck.HolonomyTower.Desc
