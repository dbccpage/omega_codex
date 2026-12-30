import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.ScalarDichotomy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GrowthBounds.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {R : Type} [CommRing R] {h : ℕ}
def symplecticIndexSign (j : Ix h) : ℤ := j.elim (fun _ => 1) fun _ => -1
theorem symplecticSign_mul_self (j : Ix h) : (symplecticIndexSign j : R) * symplecticIndexSign j = 1 := by cases j <;> simp [symplecticIndexSign]
theorem sy_single_left (j : Ix h) (w : Ix h → R) : sy (Pi.single j 1) w = symplecticIndexSign j * w j.swap := by cases j <;> simp [symplecticIndexSign, sy, Pi.single_apply]
theorem jv_swap_eq_ite (k j : Ix h) : (standardSymplecticMatrix₃ k j.swap : R) = if j = k then (symplecticIndexSign k : R) else 0 := by
  cases j <;> cases k <;> simp [symplecticIndexSign, standardSymplecticMatrix₃, Pi.single_apply]
  split_ifs <;> simp
theorem kv_swap_eq_ite_sub_ite (i k j : Ix h) (d : Ix h → R) : kv i k d j.swap = (if j = k then d i * symplecticIndexSign k else 0) - if j = i then d k * symplecticIndexSign i else 0 := by simp [kv, jv_swap_eq_ite]
theorem index_swap_ne_self (i : Ix h) : i.swap ≠ i := by cases i <;> simp
theorem koszulVector_apply_self_eq_zero {i k : Ix h} (n : k ≠ i.swap) (d : Ix h → R) : kv i k d i = 0 := by
  have := kv_swap_eq_ite_sub_ite i k i.swap d
  rwa [Sum.swap_swap, if_neg n.symm, if_neg (index_swap_ne_self i), sub_zero] at this
theorem mul_eq_sum_koszulVector_of_symplectic_eq_zero (i j : Ix h) {d w : Ix h → R} (z : sy d w = 0) : d i * w j = ∑ m, symplecticIndexSign m * w m.swap * kv i m d j := by
  obtain ⟨j, rfl⟩ : ∃ k : Ix h, k.swap = j := ⟨j.swap, Sum.swap_swap j⟩
  have : ∑ m, symplecticIndexSign m * w m.swap * (d m * symplecticIndexSign i) = 0 := by
    rw [← zero_mul (symplecticIndexSign i : R), ← z]
    simp only [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [sy, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [symplecticIndexSign]; ring
  simp only [kv_swap_eq_ite_sub_ite, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, this, Finset.sum_const_zero, ite_self]
  linear_combination (-(d i * w j.swap)) * symplecticSign_mul_self (R := R) j
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h} {ψ c c' : Q → ℂ_[p]} {κ κ' : MulAut Q}
variable (p O x) in
structure cocyclesDeterminedByValues₂ : Prop where
  m : ∀ i, x i ∈ O
  ex : ∀ {ψ c c' : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c' → (∀ i, c (x i) = c' (x i)) → Set.EqOn c c' O
  z : ∀ {ψ c : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → sy (ψ ∘ x - 1) (c ∘ x) = 0
  k : ∀ {ψ c : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∀ i j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (kc O x i ψ j)
  v : ∀ {ψ c : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∀ i j a, kc O x i ψ j (x a) = kv i j (ψ ∘ x - 1) a
variable (x i e ψ c) in
def signedCocycleCoordinates : Fin r → ℂ_[p] := fun j => symplecticIndexSign (e j) * ((ψ (x i) - 1) * c (x (e j).swap) - c (x i) * (ψ (x (e j).swap) - 1))
theorem my_apply (j k) : my O x i e κ ψ j k = signedCocycleCoordinates x i e ψ (kc O x i (ψ ∘ κ) (e k) ∘ κ.symm) j := sy_single_left _ _
variable (U : cocyclesDeterminedByValues₂ p O x)
include U
theorem cocycle_eq_sum_sign_mul_koszulCocycle (i) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (m : u ∈ O) : (ψ (x i) - 1) * c u = ∑ k, symplecticIndexSign k * c (x k.swap) * kc O x i ψ k u := by
  have := U.ex (dp_lin (ψ (x i) - 1) 0 h h) (dp_sum Finset.univ (fun k => (symplecticIndexSign k : ℂ_[p]) * c (x k.swap)) h (U.k h i)) (fun j => by
    simp only [U.v h, zero_mul, sub_zero]; exact mul_eq_sum_koszulVector_of_symplectic_eq_zero i j (U.z h)) m
  simpa only [zero_mul, sub_zero] using this
theorem cocycle_eq_sum_coordinates_mul_koszulCocycle (en : EnumeratesComplementOfPair₂ i e) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (m : u ∈ O) : (ψ (x i) - 1) * ((ψ (x i) - 1) * c u - c (x i) * (ψ u - 1)) = ∑ k, signedCocycleCoordinates x i e ψ c k * kc O x i ψ (e k) u := by
  refine (cocycle_eq_sum_sign_mul_koszulCocycle U i (dp_lin (ψ (x i) - 1) (c (x i)) h (dp_bd h)) m).trans (Fintype.sum_of_injective e en.1 _ _ (fun k a => ?_) fun k => rfl).symm
  rw [en.2, not_and_or, not_not, not_not] at a
  rcases a with rfl | rfl
  · rw [U.ex (U.k h k k) (dp_z0 h) (fun a => by simp [U.v h, kv]) m, Pi.zero_apply, mul_zero]
  · simp [mul_comm]
variable (en : EnumeratesComplementOfPair₂ i e)
include en
theorem actionMatrix_mulVec_signedCocycleCoordinates (ch : SubgroupLayerCondition O) (k : Continuous κ) (h : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ∘ κ) c) : my O x i e κ ψ *ᵥ signedCocycleCoordinates x i e (ψ ∘ κ) c = (ψ (κ (x i)) - 1) ^ 2 • signedCocycleCoordinates x i e ψ (c ∘ κ.symm) := by
  have f := fun a => cocycle_eq_sum_coordinates_mul_koszulCocycle U en h (u := κ.symm (x a)) ((ch κ k _).1 (by simpa using U.m a))
  simp only [Function.comp_apply, MulEquiv.apply_symm_apply] at f
  ext j
  simp only [Matrix.mulVec, dotProduct, my_apply, Pi.smul_apply, smul_eq_mul]
  have : ∀ a : Fin r → ℂ_[p], ∑ k, signedCocycleCoordinates x i e ψ (kc O x i (ψ ∘ κ) (e k) ∘ κ.symm) j * a k = symplecticIndexSign (e j) * ((ψ (x i) - 1) * ∑ k, a k * kc O x i (ψ ∘ κ) (e k) (κ.symm (x (e j).swap)) -
      (ψ (x (e j).swap) - 1) * ∑ k, a k * kc O x i (ψ ∘ κ) (e k) (κ.symm (x i))) := fun a => by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, signedCocycleCoordinates, Function.comp]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, ← f, ← f, signedCocycleCoordinates, Function.comp, Function.comp]
  ring
theorem actionMatrix_mul_eq_smul_actionMatrix (ch : SubgroupLayerCondition O) (k : Continuous κ) (k' : Continuous κ') (l' : Continuous κ'.symm) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) :
    my O x i e κ ψ * my O x i e κ' (ψ ∘ κ) = (ψ (κ (x i)) - 1) ^ 2 • my O x i e (κ * κ') ψ := by
  ext j a
  have z := dp_comp ch l' (U.k (dp_comp ch k' (dp_comp ch k h)) i (e a))
  rw [show ((ψ ∘ κ) ∘ κ') ∘ κ'.symm = ψ ∘ κ by ext; simp] at z
  have := congrFun (actionMatrix_mulVec_signedCocycleCoordinates U en ch k z) j
  rw [Matrix.smul_apply, my_apply, Matrix.mul_apply]
  simp only [my_apply (κ := κ')]
  exact this
theorem actionMatrix_one_eq_smul_one (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : my O x i e 1 ψ = (ψ (x i) - 1) ^ 2 • (1 : Matrix _ _ _) := by
  ext j k
  have : ∀ j a, kc O x i (ψ ∘ (1 : MulAut Q)) j ((1 : MulAut Q).symm (x a)) = kv i j (ψ ∘ x - 1) a := U.v h i
  simp only [my_apply, signedCocycleCoordinates, Function.comp_apply, this, kv_swap_eq_ite_sub_ite, koszulVector_apply_self_eq_zero ((en.2 _).1 ⟨k, rfl⟩).2, if_neg ((en.2 _).1 ⟨j, rfl⟩).1, en.1.eq_iff, Matrix.smul_apply, Matrix.one_apply]
  split_ifs with a
  · subst a
    simp only [Pi.sub_apply, Function.comp_apply, Pi.one_apply, smul_eq_mul]
    linear_combination (ψ (x i) - 1) ^ 2 * symplecticSign_mul_self (R := ℂ_[p]) (e j)
  · simp
theorem coboundary_sub_smul_of_actionMatrix_scalar (ch : SubgroupLayerCondition O) (k : Continuous κ) (l : Continuous κ.symm) (f : ψ ∘ κ = ψ) (n : ψ (x i) ≠ 1) {a : ℂ_[p]} (s : my O x i e κ ψ = a • (1 : Matrix _ _ _)) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) :
    CharacterCochainCondition O ψ (c ∘ κ.symm - (a / (ψ (x i) - 1) ^ 2) • c) := by
  have n' := sub_ne_zero.2 n
  have z := dp_comp ch l h
  rw [show ψ ∘ κ.symm = ψ by ext u; simpa using (congrFun f (κ.symm u)).symm] at z
  have K := actionMatrix_mulVec_signedCocycleCoordinates U en ch k (f.symm ▸ h)
  rw [s, f, show ψ (κ (x i)) = ψ (x i) from congrFun f _, Matrix.smul_mulVec, Matrix.one_mulVec] at K
  have y : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (c ∘ κ.symm - (a / (ψ (x i) - 1) ^ 2) • c) := by convert dp_lin 1 (a / (ψ (x i) - 1) ^ 2) z h using 1; ext; simp
  have o : ∀ j, signedCocycleCoordinates x i e ψ (c ∘ κ.symm - (a / (ψ (x i) - 1) ^ 2) • c) j = 0 := fun j => by
    have := congrFun K j
    simp only [signedCocycleCoordinates, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this ⊢
    refine mul_left_cancel₀ (pow_ne_zero 2 n') ?_
    have b := mul_div_cancel₀ a (pow_ne_zero 2 n')
    generalize a / _ = g at b ⊢
    subst b
    linear_combination -this
  generalize c ∘ κ.symm - (a / (ψ (x i) - 1) ^ 2) • c = g at y o
  refine ⟨g (x i) / (ψ (x i) - 1), fun u m => ?_⟩
  have := cocycle_eq_sum_coordinates_mul_koszulCocycle U en y m
  simp only [o, zero_mul, Finset.sum_const_zero] at this
  field_simp
  linear_combination (mul_eq_zero.1 this).resolve_left n'
omit en
theorem my_conj_mul (ch : SubgroupLayerCondition O) (k : Continuous κ) (l : Continuous κ.symm) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {q : Q} (m : q ∈ O) (f : ψ ∘ MulAut.conj q = ψ) : my O x i e (MulAut.conj q * κ) ψ = ψ q⁻¹ • my O x i e κ ψ := by
  ext j a
  have z := dp_comp ch l (U.k (dp_comp ch k h) i (e a))
  rw [show (ψ ∘ κ) ∘ κ.symm = ψ by ext; simp] at z
  rw [Matrix.smul_apply, my_apply, my_apply, show ψ ∘ (MulAut.conj q * κ : MulAut Q) = ψ ∘ κ from congrArg (· ∘ κ) f]
  change signedCocycleCoordinates x i e ψ ((kc O x i (ψ ∘ κ) (e a) ∘ κ.symm) ∘ (MulAut.conj q).symm) j = _
  generalize _ ∘ κ.symm = d at z
  have g : ∀ u ∈ O, d (q⁻¹ * u * q) = ψ q⁻¹ * (d u + d q * (ψ u - 1)) := fun u a => by
    rw [(z.2.2.2 _ (mul_mem (inv_mem m) a) _ m).2, (z.2.2.2 _ (inv_mem m) _ a).2, (z.2.2.2 _ (inv_mem m) _ a).1, (dp_inv z m).2]; ring
  simp only [signedCocycleCoordinates, Function.comp, MulAut.conj_symm_apply, g _ (U.m _), smul_eq_mul]
  ring
theorem actionMatrix_ringHom_comp_character (ch : SubgroupLayerCondition O) (k : Continuous κ) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {σ : ℂ_[p] →+* ℂ_[p]} (s : Continuous σ) (b j) : my O x i e κ (fun u => σ (ψ u)) b j = σ (my O x i e κ ψ b j) := by
  have z := dp_comp ch k h
  have := U.ex (U.k (dp_gal s z) i (e j)) (dp_gal s (U.k z i (e j))) fun a => by
    obtain ⟨a, rfl⟩ : ∃ k, Sum.swap k = a := ⟨a.swap, Sum.swap_swap a⟩
    simp only [U.v z, U.v (dp_gal s z), kv_swap_eq_ite_sub_ite]; split_ifs <;> simp
  have f : ∀ a, kc O x i ((fun u => σ (ψ u)) ∘ κ) (e j) (κ.symm (x a)) = σ (kc O x i (ψ ∘ κ) (e j) (κ.symm (x a))) :=
    fun a => this ((ch κ k _).1 (by simpa using U.m a))
  simp only [my_apply, signedCocycleCoordinates, Function.comp_apply, f, map_sub, map_mul, map_one, map_intCast]
theorem bo_of_mul_apply_eq (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (i) (n : ψ (x i) ≠ 1) (f : ∀ j, (ψ (x i) - 1) * c (x j) = (ψ (x j) - 1) * c (x i)) : CharacterCochainCondition O ψ c := by
  have n' := sub_ne_zero.2 n
  refine ⟨c (x i) / (ψ (x i) - 1), fun u m => ?_⟩
  have := U.ex h (dp_lin (c (x i) / (ψ (x i) - 1)) 0 (dp_bd h) h) (fun j => by
    simp only [Pi.sub_apply, Pi.one_apply, zero_mul, sub_zero]; field_simp; linear_combination f j) m
  simpa using this
end
end ProPGrothendieck.HyperbolicCurves
