import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.LinearCombinations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule Module
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {h : ℕ} {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {D : DerivationFamily p h}
theorem jt_single_one (l f) : jt ev D l (.single f 1) = ev (l.foldr (D ·) f) := by simp [jt]
theorem foldr_derivation_add (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) (f g) : l.foldr (D ·) (f + g) = l.foldr (D ·) f + l.foldr (D ·) g := l.rec rfl fun x l i => by simp [i]
theorem foldr_derivation_zero (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) : l.foldr (D ·) 0 = 0 := l.rec rfl fun x l i => by simp [i]
theorem continuous_foldr_of_dr (d : IsInvariantDerivation D) (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) : Continuous fun f => l.foldr (D ·) f := l.rec continuous_id fun x _ i => (d x).1.comp i
theorem foldr_derivation_mul_sub_mem_ideal_span (u f : padicIntMvPowerSeries p h) (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) : l.foldr (D ·) (u * f) - u * l.foldr (D ·) f ∈ Ideal.span {g | ∃ l', l' ⊆ l ∧ l'.length < l.length ∧ g = l'.foldr (D ·) f} := by
  induction l with
  | nil => simp
  | cons x l i =>
  have k : ∀ r ∈ Ideal.span {g | ∃ l', l' ⊆ l ∧ l'.length < l.length ∧ g = l'.foldr (D ·) f}, ∀ I, I = Ideal.span {g | ∃ l', l' ⊆ x :: l ∧ l'.length < (x :: l).length ∧ g = l'.foldr (D ·) f} → r ∈ I ∧ D x r ∈ I := fun r m I e => by
    induction m using span_induction with
    | mem r m => obtain ⟨l', a, b, rfl⟩ := m; exact e ▸ ⟨subset_span ⟨l', List.subset_cons_of_subset _ a, b.trans (Nat.lt_succ_self _), rfl⟩, subset_span ⟨x :: l', List.cons_subset_cons _ a, Nat.succ_lt_succ b, rfl⟩⟩
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact ⟨I.add_mem a.1 b.1, I.add_mem a.2 b.2⟩
    | smul c _ _ a => rw [smul_eq_mul, Derivation.leibniz]; exact ⟨I.mul_mem_left _ a.1, I.add_mem (I.mul_mem_left _ a.2) (I.mul_mem_right _ a.1)⟩
  have := Ideal.add_mem _ (k _ i _ rfl).2 (Ideal.mul_mem_right (D x u) _ (subset_span ⟨l, List.subset_cons_self _ _, Nat.lt_succ_self _, rfl⟩))
  convert this using 1
  simp only [List.foldr_cons, map_sub, Derivation.leibniz, smul_eq_mul]; ring
theorem ev_foldr_mul_of_shorter_eq_zero (u : padicIntMvPowerSeries p h) {f} {l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))} (z : ∀ l', l' ⊆ l → l'.length < l.length → ev (l'.foldr (D ·) f) = 0) : ev (l.foldr (D ·) (u * f)) = ev u * ev (l.foldr (D ·) f) := by
  rw [← map_mul, ← sub_eq_zero, ← map_sub]
  exact (Ideal.span_le (I := RingHom.ker ev)).2 (by rintro _ ⟨l', a, b, rfl⟩; exact z l' a b) (foldr_derivation_mul_sub_mem_ideal_span (D := D) u f l)
end
variable {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} {X : LayerWithAutomorphism p U} {δ : (Fin (X.r + 1) → U) → padicIntMvPowerSeries p X.h} {c : padicIntMvPowerSeries p X.h} {ev : padicIntMvPowerSeries p X.h →+* ℂ_[p]}
theorem chi_pow_apply (j : ℕ) : ∀ y, X.χ ((X.t ^ j) y) = (X.σ ^ j) (X.χ y) := j.rec (fun _ => rfl) fun j i y => by
  rw [pow_succ, pow_succ]; exact (i _).trans (congrArg _ (show X.χ (X.t y) = X.σ (X.χ y) by rw [(X.eq _).1, (X.eq y).1, (X.eq y).2]; exact (X.pg.2.1 _).symm))
theorem delta_pow_comp_eq_prod_mul (L : X.IsPrimitiveVectorWithMultiplier δ c) (j : ℕ) (y) : δ (⇑(X.t ^ j) ∘ y) = (∏ i ∈ Finset.range j, X.σ^[i] c) * (X.σ ^ j) (δ y) := j.rec (by simp) fun j i => by
  rw [pow_succ', pow_succ', Finset.prod_range_succ']
  refine (L.2.2.2.1 (⇑(X.t ^ j) ∘ y)).trans ?_
  simp only [i, map_mul, map_prod, Function.iterate_succ_apply', Function.iterate_zero_apply, RingAut.mul_apply]; ring
theorem alternating_eq_zero_of_eq (L : X.IsPrimitiveVectorWithMultiplier δ c) {y i j} (n : i ≠ j) (e : y i = y j) : δ y = 0 := by
  obtain ⟨z, a, a0, -, k⟩ := L.2.2.2.2
  exact (mul_eq_zero.1 ((k y).symm.trans (Matrix.det_zero_of_column_eq n fun _ => by simp [e]))).resolve_left a0
theorem character_sub_one_mul_cons_comm (L : X.IsPrimitiveVectorWithMultiplier δ c) (y y' : U) (k : Fin X.r → X.χ.ker) : (X.χ y' - 1) * δ (Fin.cons y ((↑) ∘ k)) = (X.χ y - 1) * δ (Fin.cons y' ((↑) ∘ k)) := by
  obtain ⟨z, a, a0, z0, e⟩ := L.2.2.2.2
  have : ∀ y, a * δ (Fin.cons y ((↑) ∘ k)) = (X.χ y - 1) * (Matrix.of fun i j => (z (Fin.succ i)).1 (k j)).det := fun y => by
    rw [← e, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by simp [z0, MonoidHom.mem_ker.1 (k j).2]]
    simp [z0, Matrix.submatrix]
  exact mul_left_cancel₀ a0 (by rw [mul_left_comm, this, mul_left_comm a, this, mul_left_comm])
theorem level_zero_iff_comp_character_eq_one (c : Continuous ev) : IsPointOfLevel ev 0 ↔ ev.toMonoidHom.comp X.χ = 1 := ⟨fun l => MonoidHom.ext fun y => by simpa [(X.eq y).1] using l.2 _, fun e => ⟨c, fun a => by
  obtain ⟨y, m, rfl⟩ := X.af.1.2.2 a
  simpa [(X.eq _).1] using DFunLike.congr_fun e ⟨y, m⟩⟩⟩
theorem vanishingOrdersAndWeights_of_lowestForms (ld : LowestForms) : VanishingOrdersAndWeights := by
  intro p hp G _ _ _ _ _ _ U X δ c D B ev n L d s lv st l y o lo
  simp only [jt_single_one] at lo
  replace st : ∀ b ∈ B, X.g^[p ^ n] b ∈ B := fun b m => (p ^ n).rec m fun j i => by rw [Function.iterate_succ_apply']; exact st _ i
  intro lo'
  simp only [jt_single_one] at lo'
  let τ : X.χ.ker → X.χ.ker := fun k => ⟨(X.t ^ p ^ n) k, by rw [MonoidHom.mem_ker, chi_pow_apply, MonoidHom.mem_ker.1 k.2, map_one]⟩
  obtain ⟨w1, w2, -⟩ := X.pu ev n _ τ lv rfl fun _ => rfl
  have sl : ∀ (l' : List (Dual ℤ_[p] (Fin X.h → ℤ_[p]))) y j, (∀ x ∈ l', B ≤ LinearMap.ker x) → l'.length = l.length → (fun s => ev (l'.foldr (D ·) (δ (Function.update y j s)))) ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ) := fun l' y j m e =>
    subset_span ⟨lv.1.comp ((continuous_foldr_of_dr d l').comp (continuous_and_cocycle_of_mem_Zc₂ (L.1 y j)).1), fun u v => by
      beta_reduce
      rw [(continuous_and_cocycle_of_mem_Zc₂ (L.1 y j)).2, foldr_derivation_add, map_add, ev_foldr_mul_of_shorter_eq_zero _ fun l'' a b => lo' _ _ (fun x m' => m x (a m')) (e ▸ b)]; rfl⟩
  split_ifs with z
  · simpa [cb] using ld p _ _ _ _ _ D B ev _ _ n U _ _ _ (fun y => .single (δ y) 1) (∏ i ∈ Finset.range (p ^ n), X.σ^[i] c) 1 X.pg d s lv st (w1 ((level_zero_iff_comp_character_eq_one lv.1).1 z)) (by simp) (fun ev' y _ => by rw [jt_single_one, jt_single_one, delta_pow_comp_eq_prod_mul L, map_one, one_mul]; exact (map_mul _ _ _).symm)
      (fun l' y m => by simp only [jt_single_one]; exact ⟨lo' l' y m, fun e j => sl l' y j m e⟩) l y o rfl (by rwa [jt_single_one])
  obtain ⟨w, nw⟩ := DFunLike.ne_iff.1 (mt (level_zero_iff_comp_character_eq_one lv.1).2 z)
  obtain ⟨y₀, n₀, o₀⟩ : ∃ y₀, ev (X.χ y₀) ≠ 1 ∧ ev (l.foldr (D ·) (δ (Function.update y 0 y₀))) ≠ 0 := by_contra fun q => by
    have q := fun y₀ m => not_not.1 (not_and.1 (not_exists.1 q y₀) m)
    have e : ev (X.χ (y 0)) = 1 := by_contra fun e => lo (by simpa using q _ e)
    have := (continuous_and_cocycle_of_mem_Zc₂ (sl l y 0 o rfl)).2 w (y 0)
    rw [q w nw, q _ (by rwa [map_mul, map_mul, e, mul_one]), zero_add, Function.update_eq_self] at this
    exact mul_ne_zero ((Group.isUnit w).map _).ne_zero lo this.symm
  have k : ∀ S : Finset (Fin X.r), ∃ y' : Fin (X.r + 1) → U, y' 0 = y₀ ∧ ev (l.foldr (D ·) (δ y')) ≠ 0 ∧ ∀ j ∈ S, y' j.succ ∈ X.χ.ker := fun S => S.induction_on ⟨_, by simp, o₀, by simp⟩ fun j S _ ⟨y', a, b, e⟩ => by
    have r := twistedCocycle_rel (c := fun s => ev (l.foldr (D ·) (δ (Function.update y' j.succ s)))) (continuous_and_cocycle_of_mem_Zc₂ (sl l y' j.succ o rfl)).2 ![y₀] ![y' j.succ]
    refine ⟨Function.update y' j.succ (rel ![y₀] ![y' j.succ]), by simpa [(Fin.succ_ne_zero j).symm], r.trans_ne ?_, fun i m => ?_⟩
    · simp [alternating_eq_zero_of_eq L (y := Function.update y' j.succ y₀) (Fin.succ_ne_zero j) (by simp [(Fin.succ_ne_zero j).symm, a]), foldr_derivation_zero, b, sub_ne_zero.2 n₀]
    by_cases q : i = j
    · simp only [q, Function.update_self, rel, MonoidHom.mem_ker, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_mul]
      rw [mul_right_comm (X.χ _), ← map_mul, mul_assoc, ← map_mul]; simp
    rw [Function.update_of_ne (by simpa)]
    exact e i ((Finset.mem_insert.1 m).resolve_left q)
  obtain ⟨y', a, b, e⟩ := k .univ
  have fx : ev (X.χ ((X.t ^ p ^ n) y₀) - 1) = ev (X.χ y₀ - 1) := by rw [chi_pow_apply, map_sub, map_sub]; exact congrArg (· - _) (DFunLike.congr_fun (eval_comp_pow_prime_pow_eq_self X.pg lv) _)
  have n₁ : ev (X.χ y₀ - 1) ≠ 0 := by rwa [map_sub, map_one, sub_ne_zero]
  have := ld p _ _ _ _ _ D B ev _ _ n _ τ _ _ (fun k => .single (δ (Fin.cons y₀ ((↑) ∘ k))) 1) ((X.χ y₀ - 1) * ∏ i ∈ Finset.range (p ^ n), X.σ^[i] c) _ X.pg d s lv st w2 (fx ▸ n₁) (fun ev' k _ => by
      rw [jt_single_one, jt_single_one, List.foldr_nil, List.foldr_nil, ← map_mul, character_sub_one_mul_cons_comm L, show Fin.cons ((X.t ^ p ^ n) y₀) ((↑) ∘ τ ∘ k) = ⇑(X.t ^ p ^ n) ∘ Fin.cons y₀ ((↑) ∘ k) from funext fun j => j.cases rfl fun _ => rfl, delta_pow_comp_eq_prod_mul L, ← mul_assoc]
      exact (map_mul _ _ _).symm) (fun l' k m => by
        simp only [jt_single_one]
        exact ⟨lo' l' _ m, fun q j => ⟨_, sl l' (Fin.cons y₀ ((↑) ∘ k)) j.succ m q, funext fun s => by simp [Function.comp_update, Fin.cons_update]⟩⟩) l (fun j => ⟨_, e j (Finset.mem_univ _)⟩) o rfl (by
      rw [jt_single_one]; convert b; exact funext fun j => j.cases a.symm fun _ => rfl)
  rwa [fx, map_mul, mul_div_cancel_left₀ _ n₁] at this
end ProPGrothendieck.CharacterVariety
