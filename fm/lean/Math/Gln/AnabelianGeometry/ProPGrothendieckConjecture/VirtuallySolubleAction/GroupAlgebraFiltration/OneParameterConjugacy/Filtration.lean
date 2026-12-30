import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.OneParameterConjugacy.Deviation

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Finset Module
open scoped TensorProduct Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [Ring B] [Algebra ℚ_[p] B] {N : Submodule ℚ_[p] B}
def powerFiltration (N : Submodule ℚ_[p] B) (j : ℕ) : Submodule ℚ_[p] B := N ^ j * ⊤
theorem mem_powerFiltration_zero (y : B) : y ∈ powerFiltration N 0 := by simp [powerFiltration]
theorem mem_powerFiltration_one_of_mem {y : B} (m : y ∈ N) : y ∈ powerFiltration N 1 := by simpa [powerFiltration] using Submodule.mul_mem_mul m (Submodule.mem_top (x := (1 : B)))
theorem powerFiltration_antitone {i j : ℕ} (h : i ≤ j) : powerFiltration N j ≤ powerFiltration N i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [powerFiltration, pow_add, mul_assoc]; exact mul_le_mul_right le_top _
theorem map_mem_powerFiltration (g : B →ₐ[ℚ_[p]] B) (h : ∀ y ∈ N, g y ∈ N) {j} {y} (m : y ∈ powerFiltration N j) : g y ∈ powerFiltration N j := by
  have : (powerFiltration N j).map g.toLinearMap ≤ powerFiltration N j := by
    rw [powerFiltration, Submodule.map_mul, Submodule.map_pow]
    exact mul_le_mul' (pow_le_pow_left' (Submodule.map_le_iff_le_comap.2 h) j) le_top
  exact this ⟨y, m, rfl⟩
variable (nn : N * N ≤ N) (tp : 1 ⊔ N = ⊤)
include nn tp
theorem top_mul_le_and_mul_top_le : ⊤ * N ≤ N ∧ N * ⊤ ≤ N := by rw [← tp, Submodule.sup_mul, Submodule.mul_sup, one_mul, mul_one]; exact ⟨sup_le le_rfl nn, sup_le le_rfl nn⟩
theorem mem_of_mem_powerFiltration_one {y : B} (m : y ∈ powerFiltration N 1) : y ∈ N := (top_mul_le_and_mul_top_le nn tp).2 (by simpa [powerFiltration] using m)
theorem mul_mem_powerFiltration (k : ℕ) {i j : ℕ} {y z : B} (m : y ∈ powerFiltration N i) (n : z ∈ powerFiltration N j) (h : k ≤ i + j := by omega) : y * z ∈ powerFiltration N k := by
  have : ⊤ * powerFiltration N j ≤ powerFiltration N j := by
    cases j with
    | zero => exact fun y _ => mem_powerFiltration_zero y
    | succ j => rw [powerFiltration, pow_succ', mul_assoc, ← mul_assoc]; exact mul_le_mul_left (top_mul_le_and_mul_top_le nn tp).1 _
  refine powerFiltration_antitone h ((show powerFiltration N i * powerFiltration N j ≤ _ from ?_) (Submodule.mul_mem_mul m n))
  rw [powerFiltration, mul_assoc, show powerFiltration N (i + j) = N ^ i * powerFiltration N j by rw [powerFiltration, pow_add, mul_assoc]; rfl]
  exact mul_le_mul_right this _
theorem commutator_mem_powerFiltration_two {y : B} (m : y - 1 ∈ N) (a : B) : a * y - y * a ∈ powerFiltration N 2 := by
  obtain ⟨_, ⟨s, rfl⟩, a, n, rfl⟩ := Submodule.mem_sup.1 (tp.ge (Submodule.mem_top (x := a)))
  convert sub_mem (mul_mem_powerFiltration nn tp 2 (mem_powerFiltration_one_of_mem n) (mem_powerFiltration_one_of_mem m)) (mul_mem_powerFiltration nn tp 2 (mem_powerFiltration_one_of_mem m) (mem_powerFiltration_one_of_mem n)) using 1
  simp [add_mul, mul_add, mul_sub, sub_mul]
variable [Algebra ℤ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B] {X : ℤ_[p] → B} (x0 : X 0 = 1) (xa : ∀ s t, X (s + t) = X s * X t) (xn : ∀ t, X t - 1 ∈ N) (xc : ∀ g : Dual ℚ_[p] B, Continuous fun t => g (X t))
include x0 xa xn xc
theorem map_sub_sub_smul_mem_powerFiltration_succ (g : B →ₐ[ℚ_[p]] B) {b : ℤ_[p]} {w : B} {j : ℕ} (j1 : 1 ≤ j) (m : w ∈ powerFiltration N j) (e : g (X 1) = X b + w) (t : ℤ_[p]) : g (X t) - X (t * b) - t • w ∈ powerFiltration N (j + 1) := by
  refine mem_of_forall_nat_mem_of_continuous_dual (f := fun t => g (X t) - X (t * b) - t • w) (fun l => ?_) (fun s => ?_) t
  · simp only [map_sub, show ∀ t : ℤ_[p], l (t • w) = (t : ℚ_[p]) • l w from fun t => by rw [← map_smul]; exact congrArg l (IsScalarTower.algebraMap_smul ℚ_[p] t w).symm]
    exact ((xc (l ∘ₗ g.toLinearMap)).sub ((xc l).comp (continuous_mul_const b))).sub (continuous_subtype_val.smul continuous_const)
  rw [Nat.cast_smul_eq_nsmul]
  induction s with
  | zero => simp [x0]
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul, xa, xa, map_mul, e]
    convert add_mem (add_mem (mul_mem_powerFiltration nn tp (j + 1) ih (mem_powerFiltration_zero (X b + w))) (mul_mem_powerFiltration nn tp (j + 1) (mem_powerFiltration_one_of_mem (xn (s * b))) m)) (nsmul_mem (mul_mem_powerFiltration nn tp (j + 1) m (add_mem (mem_powerFiltration_one_of_mem (xn b)) (powerFiltration_antitone j1 m))) s) using 1
    rw [succ_nsmul]; simp only [nsmul_eq_mul]; noncomm_ring
omit xn [Algebra ℤ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B] nn in
theorem commutator_mem_map_mulRight_sub_mulLeft (b : ℤ_[p]ˣ) (a : B) (t : ℤ_[p]) : a * X t - X t * a ∈ N.map (LinearMap.mulRight ℚ_[p] (X b) - LinearMap.mulLeft ℚ_[p] (X b)) := by
  have k : ∀ a : B, a * X b - X b * a ∈ N.map (LinearMap.mulRight ℚ_[p] (X b) - LinearMap.mulLeft ℚ_[p] (X b)) := fun a => by
    obtain ⟨_, ⟨s, rfl⟩, a, m, rfl⟩ := Submodule.mem_sup.1 (tp.ge (Submodule.mem_top (x := a)))
    exact ⟨a, m, by simp [add_mul, mul_add]⟩
  rw [← b.inv_mul_cancel_right t]
  refine mem_of_forall_nat_mem_of_continuous_dual (f := fun t => a * X (t * b.1) - X (t * b.1) * a) (fun l => ?_) (fun s => ?_) _
  · simp only [map_sub]
    exact ((xc (l ∘ₗ LinearMap.mulLeft _ a)).sub (xc (l ∘ₗ LinearMap.mulRight _ a))).comp (continuous_mul_const _)
  induction s generalizing a with
  | zero => simp [x0]
  | succ s ih =>
    have c : X (s * b) * X b = X b * X (s * b) := by rw [← xa, ← xa, add_comm]
    rw [Nat.cast_succ, add_mul, one_mul, xa]
    convert add_mem (k (a * X (s * b))) (ih (X b * a)) using 1
    simp only [← mul_assoc, c]; rw [mul_assoc a, mul_assoc a, c]; abel
variable (o : Odd p) {κ : B →ₐ[ℚ_[p]] B} (kn : ∀ y ∈ N, κ y ∈ N) {ℓ : Dual ℚ_[p] B} (l1 : ℓ 1 = 0) (l2 : ∀ y ∈ powerFiltration N 2, ℓ y = 0) (lx : ℓ (X 1) ≠ 0)
  (lf : ∀ Φ Ψ : End ℚ_[p] B, (∀ Y ∈ ({Φ, Ψ} : Set _), ∀ j, ∀ y ∈ powerFiltration N j, Y y - κ y ∈ powerFiltration N (j + 1)) → ∀ Λ : Submodule ℤ_[p] B, Λ.FG → ∃ Λ' ≥ Λ, Λ'.FG ∧ ∀ Y ∈ ({Φ, Ψ} : Set _), ∀ y ∈ Λ', scaledDeviationFromOne Y y ∈ Λ')
  {C : ℕ} {η : ℕ → ℤ_[p]} {v z : ℕ → B} (bz : isBoundedSequence p z) (tc : ∀ n, (κ ^ p ^ (n + C)) (X 1) = X (η n) + p ^ n • (v n * X 1 - X 1 * v n) + p ^ (2 * n) • z n)
include o l1 l2 lx lf bz tc kn
theorem exists_sub_smul_mem_powerFiltration_two : ∃ s : ℚ_[p], κ (X 1) - 1 - s • (X 1 - 1) ∈ powerFiltration N 2 := by
  obtain ⟨Λ₀, a1, a2⟩ := bz.map (((p : ℚ_[p]) ^ C)⁻¹ • 1)
  obtain ⟨Λ, b1, b2, b3⟩ := lf κ.toLinearMap κ.toLinearMap (by simp) (Λ₀ ⊔ .span _ {X 1 - 1, κ (X 1 - 1)}) (a1.sup (Submodule.fg_span (Set.toFinite _)))
  replace b3 := b3 _ (.inl rfl)
  let μ := (TensorProduct.mk ℚ_[p] B B).restrictScalars₁₂ ℤ_[p] ℤ_[p]
  let V := (powerFiltration N 2).map₂ (TensorProduct.mk ℚ_[p] B B) ⊤ ⊔ Submodule.map₂ (TensorProduct.mk ℚ_[p] B B) ⊤ (powerFiltration N 2)
  have v1 : ∀ y ∈ powerFiltration N 2, ∀ z, y ⊗ₜ z ∈ V ∧ z ⊗ₜ y ∈ V := fun y m z => ⟨Submodule.mem_sup_left (Submodule.apply_mem_map₂ _ m trivial), Submodule.mem_sup_right (Submodule.apply_mem_map₂ _ trivial m)⟩
  have v2 : ∀ {P : Type} [AddCommGroup P] [Module ℚ_[p] P] (W : Submodule ℚ_[p] P) (f : B ⊗[ℚ_[p]] B →ₗ[ℚ_[p]] P), (∀ y ∈ powerFiltration N 2, ∀ z, f (y ⊗ₜ z) ∈ W ∧ f (z ⊗ₜ y) ∈ W) → ∀ y ∈ V, f y ∈ W := fun W f h =>
    sup_le (c := W.comap f) (Submodule.map₂_le.2 fun y m z _ => (h y m z).1) (Submodule.map₂_le.2 fun z _ y m => (h y m z).2)
  have q1 : ∀ y ∈ Λ, ∀ z ∈ Λ, y ⊗ₜ[ℚ_[p]] z ∈ Λ.map₂ μ Λ := fun y m z n => Submodule.apply_mem_map₂ μ m n
  have st : ∀ f : End ℚ_[p] (B ⊗[ℚ_[p]] B), (∀ y ∈ Λ, ∀ z ∈ Λ, f (y ⊗ₜ z) ∈ Λ.map₂ μ Λ) → ∀ y ∈ Λ.map₂ μ Λ, f y ∈ Λ.map₂ μ Λ := fun f h => show Λ.map₂ μ Λ ≤ (Λ.map₂ μ Λ).comap (f.restrictScalars ℤ_[p]) from Submodule.map₂_le.2 h
  have m1 := b1 (Submodule.mem_sup_right (Submodule.subset_span (.inl rfl)))
  have m2 := b1 (Submodule.mem_sup_right (Submodule.subset_span (.inr rfl)))
  have c : Commute (κ.toLinearMap.rTensor B) (κ.toLinearMap.lTensor B) := by ext; simp
  have := mem_of_geom_sum_apply_sub_mem (V := V) o (b2.map₂ μ b2) (a := κ.toLinearMap.rTensor B) (b := κ.toLinearMap.lTensor B)
    (st _ fun y m z n => by simpa [scaledDeviationFromOne, μ, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul'] using q1 _ (b3 y m) z n)
    (st _ fun y m z n => by simpa [scaledDeviationFromOne, μ, TensorProduct.tmul_sub] using q1 y m _ (b3 z n))
    (v2 _ _ fun y m z => ⟨(v1 _ (map_mem_powerFiltration κ kn m) z).1, (v1 y m _).2⟩) (v2 _ _ fun y m z => ⟨(v1 y m _).1, (v1 _ (map_mem_powerFiltration κ kn m) z).2⟩) c (sub_mem (q1 _ m2 _ m1) (q1 _ m1 _ m2)) fun n => by
      have m3 := b1 (Submodule.mem_sup_left (a2 n))
      refine ⟨_, sub_mem (q1 _ m3 _ m1) (q1 _ m1 _ m3), n + C, ?_⟩
      rw [show κ (X 1 - 1) ⊗ₜ[ℚ_[p]] (X 1 - 1) - (X 1 - 1) ⊗ₜ κ (X 1 - 1) = (κ.toLinearMap.rTensor B - κ.toLinearMap.lTensor B) ((X 1 - 1) ⊗ₜ (X 1 - 1)) by simp, ← End.mul_apply, c.geom_sum₂_mul,
        LinearMap.rTensor_pow, LinearMap.lTensor_pow]
      obtain ⟨e, h1, h2⟩ : ∃ e ∈ powerFiltration N 2, (κ.toLinearMap ^ p ^ (n + C)) (X 1 - 1) = e + (η n : ℚ_[p]) • (X 1 - 1) + p ^ (2 * n) • z n := by
        refine ⟨_, add_mem (map_sub_sub_smul_mem_powerFiltration_succ nn tp x0 xa xn xc (.id _ _) (b := 0) le_rfl (mem_powerFiltration_one_of_mem (xn 1)) (by simp [x0]) (η n)) (nsmul_mem (commutator_mem_powerFiltration_two nn tp (xn 1) (v n)) (p ^ n)), ?_⟩
        rw [← AlgHom.toEnd_apply, ← map_pow, AlgHom.toEnd_apply, AlgHom.toLinearMap_apply, map_sub, tc, map_one, mul_zero, x0, ← IsScalarTower.algebraMap_smul ℚ_[p] (η n)]
        simp only [AlgHom.id_apply]; rw [show algebraMap ℤ_[p] ℚ_[p] (η n) = η n from rfl]; abel
      convert sub_mem (v1 e h1 (X 1 - 1)).1 (v1 e h1 (X 1 - 1)).2 using 1
      have := padic_natCast_prime_ne_zero₂ (p := p)
      simp only [LinearMap.sub_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h2, TensorProduct.add_tmul, TensorProduct.tmul_add, ← Nat.cast_smul_eq_nsmul ℚ_[p], LinearMap.smul_apply, End.one_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      generalize X 1 - 1 = y
      match_scalars <;> field_simp <;> ring
  have := v2 (powerFiltration N 2) ((TensorProduct.rid _ B).toLinearMap ∘ₗ ℓ.lTensor B) (fun y m z => by simp [l2 y m, Submodule.smul_mem _ _ m]) _ this
  refine ⟨ℓ (κ (X 1 - 1)) / ℓ (X 1 - 1), ?_⟩
  have q : ℓ (X 1 - 1) ≠ 0 := by rwa [map_sub, l1, sub_zero]
  rw [← Submodule.smul_mem_iff _ q, smul_sub, smul_smul, mul_div_cancel₀ _ q, ← map_one κ, ← map_sub, map_one]
  simpa only [map_sub (_ ∘ₗ _), LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul] using this
theorem exists_conjugator_mod_powerFiltration_succ (nil : ∀ y ∈ N, IsNilpotent y) (xd : ∃ Λ : Submodule ℤ_[p] B, Λ.FG ∧ ∀ d : ℤ_[p], ∃ z ∈ Λ, X d - 1 = d • z) {b : ℤ_[p]ˣ} {β : ℤ_[p]} (hb : b.1 = 1 + p * β) {j : ℕ} (j2 : 2 ≤ j) {u : B} (un : u - 1 ∈ N)
    (h : u * κ (X 1) - X b * u ∈ powerFiltration N j) : ∃ u, u - 1 ∈ N ∧ u * κ (X 1) - X b * u ∈ powerFiltration N (j + 1) := by
  obtain ⟨U, rfl⟩ : IsUnit u := by simpa using (nil _ un).isUnit_add_one
  have fm := @mul_mem_powerFiltration p _ B _ _ N nn tp
  let κ' : B →ₐ[ℚ_[p]] B := (MulSemiringAction.toAlgHom ℚ_[p] B (ConjAct.toConjAct U)).comp κ
  have k0 : ∀ y, κ' y = U * κ y * U⁻¹.1 := fun _ => rfl
  have k1 : ∀ y, κ' y * U = U * κ y := fun y => by simp [k0]
  clear_value κ'
  have k2 : ∀ i, ∀ y ∈ powerFiltration N i, κ' y - κ y ∈ powerFiltration N (i + 1) := fun i y m => by
    convert fm (i + 1) (sub_mem (fm (i + 1) (mem_powerFiltration_one_of_mem un) (map_mem_powerFiltration κ kn m)) (fm (i + 1) (map_mem_powerFiltration κ kn m) (mem_powerFiltration_one_of_mem un))) (mem_powerFiltration_zero U⁻¹.1) using 1
    simp [k0, sub_mul, mul_sub]
  have kn' : ∀ y ∈ N, κ' y ∈ N := fun y m => by simpa using add_mem (mem_of_mem_powerFiltration_one nn tp (powerFiltration_antitone one_le_two (k2 1 y (mem_powerFiltration_one_of_mem m)))) (kn y m)
  obtain ⟨w, e⟩ : ∃ w, κ' (X 1) = X b + w := ⟨_, (add_sub_cancel _ _).symm⟩
  have wj : w ∈ powerFiltration N j := by
    convert fm j h (mem_powerFiltration_zero U⁻¹.1) using 1
    rw [sub_mul, ← k0, e]; simp
  have li := map_sub_sub_smul_mem_powerFiltration_succ nn tp x0 xa xn xc κ' (by omega) wj e
  let V := N.map (LinearMap.mulRight ℚ_[p] (X b) - LinearMap.mulLeft ℚ_[p] (X b)) ⊔ powerFiltration N (j + 1)
  have cv : ∀ a t, a * X t - X t * a ∈ V := fun a t => Submodule.mem_sup_left (commutator_mem_map_mulRight_sub_mulLeft tp x0 xa xc b a t)
  have fv : ∀ y ∈ powerFiltration N (j + 1), y ∈ V := fun _ => Submodule.mem_sup_right
  have zs : ∀ (t : ℤ_[p]) (y : B), t • y = (t : ℚ_[p]) • y := fun t y => (IsScalarTower.algebraMap_smul ℚ_[p] t y).symm
  have lv : ∀ y ∈ V, ℓ y = 0 := sup_le (c := LinearMap.ker ℓ) (by rintro _ ⟨a, -, rfl⟩; exact l2 _ (commutator_mem_powerFiltration_two nn tp (xn b) a)) fun y m => l2 y (powerFiltration_antitone (by omega) m)
  have lt : ∀ t, ℓ (X t) = t * ℓ (X 1) := fun t => by
    have := l2 _ (map_sub_sub_smul_mem_powerFiltration_succ nn tp x0 xa xn xc (.id _ _) (b := 0) le_rfl (mem_powerFiltration_one_of_mem (xn 1)) (by simp [x0]) t)
    simpa [zs, x0, l1, sub_eq_zero] using this
  let β' : End ℚ_[p] B := (b.1 : ℚ_[p]) • 1
  have sm : ∀ m : ℕ, (∑ i ∈ range m, β' ^ i * κ'.toLinearMap ^ (m - 1 - i)) w ∈ powerFiltration N j ∧ (κ' ^ m) (X 1) - X (b.1 ^ m) - (∑ i ∈ range m, β' ^ i * κ'.toLinearMap ^ (m - 1 - i)) w ∈ powerFiltration N (j + 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_sub_cancel, Commute.geom_sum₂_succ_eq ((Commute.one_left _).smul_left _), LinearMap.add_apply, End.mul_apply, show (β' ^ m) w = b.1 ^ m • w by simp [β', smul_pow, zs]]
      refine ⟨add_mem (zs _ _ ▸ Submodule.smul_mem _ _ wj) (map_mem_powerFiltration κ' kn' ih.1), ?_⟩
      convert add_mem (map_mem_powerFiltration κ' kn' ih.2) (li (b.1 ^ m)) using 1
      rw [pow_succ', pow_succ, AlgHom.mul_apply, map_sub, map_sub, AlgHom.toLinearMap_apply]; abel
  let Φ : End ℚ_[p] B := LinearMap.mulLeft _ U.1 ∘ₗ κ.toLinearMap
  have um : ∀ (m : ℕ) y, (Φ ^ m) 1 * (κ ^ m) y = (κ' ^ m) y * (Φ ^ m) 1 := fun m y => by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [pow_succ', AlgHom.mul_apply, End.mul_apply]
      show U * κ _ * _ = _ * (U * κ _)
      rw [mul_assoc, ← map_mul, ih, map_mul, ← mul_assoc, ← k1, mul_assoc]
  have tl : ∀ (g : B →ₐ[ℚ_[p]] B) (m : ℕ) y, (g.toLinearMap ^ m) y = (g ^ m) y := fun g m y => by rw [← AlgHom.toEnd_apply, ← map_pow]; rfl
  have f1 : (Submodule.span ℤ_[p] {(1 : B), X 1}).FG := Submodule.fg_span (Set.toFinite _)
  obtain ⟨A, a1, a2, a3⟩ := lf Φ κ.toLinearMap (by
    rintro _ (rfl | rfl) i y m
    · simpa [Φ, sub_mul] using fm (i + 1) (mem_powerFiltration_one_of_mem un) (map_mem_powerFiltration κ kn m)
    · simp) _ f1
  obtain ⟨A', a1', a2', a3'⟩ := lf κ'.toLinearMap κ'.toLinearMap (by simpa using k2) _ f1
  choose α α1 α2 using fun n => pow_prime_pow_apply_eq_add_smul o (a3 _ (.inl rfl)) (a1 (Submodule.subset_span (.inl rfl))) (n + C)
  choose y y1 y2 using fun n => pow_prime_pow_apply_eq_add_smul o (a3 _ (.inr rfl)) (a1 (Submodule.subset_span (.inr rfl))) (n + C)
  choose y' y1' y2' using fun n => pow_prime_pow_apply_eq_add_smul o (a3' _ (.inl rfl)) (a1' (Submodule.subset_span (.inr rfl))) (n + C)
  obtain ⟨D, d1, d2⟩ := xd
  choose ω ω1 ω2 using d2
  have bX : ∀ t : ℕ → ℤ_[p], isBoundedSequence p fun n => X (t n) := fun t => ⟨D ⊔ .span _ {1}, d1.sup (Submodule.fg_span_singleton _), fun n => by
    beta_reduce
    rw [← sub_add_cancel (X (t n)) 1, ω2]; exact Submodule.add_mem_sup (D.smul_mem _ (ω1 _)) (Submodule.mem_span_singleton_self _)⟩
  have bζ := bz.sub (((isBoundedSequence.mul ⟨A', a2', y1'⟩ ⟨A, a2, α1⟩).sub (isBoundedSequence.mul ⟨A, a2, α1⟩ ⟨A, a2, y1⟩)).map ((p : ℚ_[p]) ^ (2 * C) • 1))
  generalize hζ : (fun n => z n - _) = ζ at bζ
  obtain ⟨Λ₀, g1, g2⟩ := (bζ.sub ((bζ.map (Algebra.linearMap _ B ∘ₗ ((ℓ (X 1))⁻¹ • ℓ : Dual ℚ_[p] B))).mul ((bX fun n => b.1 ^ p ^ (n + C)).mul ⟨D, d1, fun n => ω1 (η n - b.1 ^ p ^ (n + C))⟩))).map (((p : ℚ_[p]) ^ C)⁻¹ • 1)
  obtain ⟨Λ, b1, b2, b3⟩ := lf κ'.toLinearMap κ'.toLinearMap (by simpa using k2) _ (g1.sup (Submodule.fg_span_singleton w))
  have p0 := padic_natCast_prime_ne_zero₂ (p := p)
  suffices wV : w ∈ V by
    obtain ⟨_, ⟨a, an, rfl⟩, f, fj, ew⟩ := Submodule.mem_sup.1 wV
    have aj : a * X b - X b * a ∈ powerFiltration N j := by simpa [← ew] using sub_mem wj (powerFiltration_antitone j.le_succ fj)
    refine ⟨(1 - a) * U, ?_, ?_⟩
    · simpa [sub_mul, sub_right_comm] using sub_mem un ((top_mul_le_and_mul_top_le nn tp).2 (Submodule.mul_mem_mul an (Submodule.mem_top (x := U.1))))
    · convert fm (j + 1) (sub_mem fj (fm (j + 1) (mem_powerFiltration_one_of_mem an) wj)) (mem_powerFiltration_zero U.1) using 1
      rw [mul_assoc, ← k1, e, ← ew]; simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]; noncomm_ring
  refine (mem_of_geom_sum_apply_sub_mem (V := V) o b2 (a := β') (fun y m => by
      rw [show scaledDeviationFromOne β' y = β • y by simp [scaledDeviationFromOne, β', hb, zs, add_smul, mul_smul, p0]]; exact Λ.smul_mem _ m) (b3 _ (.inl rfl)) (fun y m => V.smul_mem _ m)
    (sup_le (c := V.comap κ'.toLinearMap) (by
      rintro _ ⟨a, m, rfl⟩
      have := li b
      have q := mem_powerFiltration_one_of_mem (kn' a m)
      show κ' (a * X b - X b * a) ∈ V
      convert add_mem (cv (κ' a) (b * b)) (fv _ (add_mem (sub_mem (fm (j + 1) q this) (fm (j + 1) this q)) (Submodule.smul_mem _ (b.1 : ℚ_[p]) (sub_mem (fm (j + 1) q wj) (fm (j + 1) wj q))))) using 1
      simp only [map_sub, map_mul, zs, mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel) fun y m => fv _ (map_mem_powerFiltration κ' kn' m))
    ((Commute.one_left _).smul_left _) (b1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))) fun n => ⟨_, b1 (Submodule.mem_sup_left (g2 n)), n + C, ?_⟩)
  have u1 := um (p ^ (n + C)) (X 1)
  have t1 := tc n
  obtain ⟨s1, s2⟩ := sm (p ^ (n + C))
  generalize (∑ i ∈ range (p ^ (n + C)), β' ^ i * κ'.toLinearMap ^ (p ^ (n + C) - 1 - i)) w = S at s1 s2 ⊢
  rw [← tl, ← tl, α2, y2, y2'] at u1
  rw [← tl, y2] at t1
  rw [← tl, y2'] at s2
  have key : S - (X (η n) - X (b.1 ^ p ^ (n + C))) - (p : ℚ_[p]) ^ (2 * n) • ζ n ∈ V := by
    convert sub_mem (add_mem (nsmul_mem (cv (v n) 1) (p ^ n)) (V.smul_mem ((p : ℚ_[p]) ^ (n + C)) (cv (α n) 1))) (fv _ s2) using 1
    simp only [← hζ, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, LinearMap.smul_apply, End.one_apply, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow] at u1 t1 ⊢
    linear_combination (norm := module) t1 - u1
  have k3 := lv _ key
  rw [map_sub, map_sub, map_sub, l2 S (powerFiltration_antitone j2 s1), lt, lt (b.1 ^ _), map_smul, smul_eq_mul] at k3
  rw [← add_sub_cancel (b.1 ^ p ^ (n + C)) (η n), xa, ← mul_sub_one, ω2, zs] at key
  convert key using 1
  rw [show ((η n - b.1 ^ p ^ (n + C) : ℤ_[p]) : ℚ_[p]) = -(p ^ (2 * n) * ((ℓ (X 1))⁻¹ * ℓ (ζ n))) by push_cast at k3 ⊢; field_simp; linear_combination -k3]
  simp only [LinearMap.smul_apply, End.one_apply, LinearMap.comp_apply, Algebra.linearMap_apply, ← Algebra.smul_def, smul_eq_mul, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
  match_scalars <;> field_simp <;> ring
end ProPGrothendieck.VirtuallySolubleAction
end

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Finset Module Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped TensorProduct Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem span_sub_one_mul_self_le {R A Q : Type} [CommRing R] [Ring A] [Algebra R A] [Monoid Q] (ι : Q →* A) : Submodule.span R (Set.range (ι · - 1)) * Submodule.span R (Set.range (ι · - 1)) ≤ Submodule.span R (Set.range (ι · - 1)) := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  rw [SetLike.mem_coe]
  convert sub_mem (sub_mem (Submodule.subset_span (R := R) (s := Set.range (ι · - 1)) ⟨a * b, rfl⟩) (Submodule.subset_span ⟨a, rfl⟩)) (Submodule.subset_span ⟨b, rfl⟩) using 1
  simp only [map_mul]; noncomm_ring
theorem exists_intertwiner_sub_one_mem {B Q : Type} [Ring B] [Algebra ℚ_[p] B] [Algebra ℤ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B] [Group Q] (o : Odd p) (ι : Q →* B) {L : Submodule ℤ_[p] B} {N : Submodule ℚ_[p] B} (hL : L = .span _ (Set.range (ι · - 1)))
    (hN : N = .span _ (Set.range (ι · - 1))) (fg : L.FG) (tp : 1 ⊔ N = ⊤) {c : ℕ} (hc : N ^ c = ⊥) (X : Multiplicative ℤ_[p] →* Q) (xc : ∀ g : Dual ℚ_[p] B, Continuous fun t => g (ι (X (ofAdd t)))) (κ : B →ₐ[ℚ_[p]] B) {k : Q → Q}
    (hk : ∀ y, κ (ι y) = ι (k y)) (kp : ∀ y, ∃ l ∈ L, ι (k y) - ι y - p • l ∈ L * L) {ℓ : Dual ℚ_[p] B} (l1 : ℓ 1 = 0) (l2 : ∀ y ∈ N * N, ℓ y = 0) (lx : ℓ (ι (X (ofAdd 1))) ≠ 0) {b : ℤ_[p]ˣ} {β : ℤ_[p]} (hb : b.1 = 1 + p * β)
    (lb : ℓ (κ (ι (X (ofAdd 1)))) = b.1 * ℓ (ι (X (ofAdd 1)))) {C : ℕ} {η : ℕ → ℤ_[p]} {v z : ℕ → B} (bz : isBoundedSequence p z)
    (tc : ∀ n, (κ ^ p ^ (n + C)) (ι (X (ofAdd 1))) = ι (X (ofAdd (η n))) + p ^ n • (v n * ι (X (ofAdd 1)) - ι (X (ofAdd 1)) * v n) + p ^ (2 * n) • z n) : ∃ u, u - 1 ∈ N ∧ u * κ (ι (X (ofAdd 1))) = ι (X (ofAdd b.1)) * u := by
  have nn : N * N ≤ N := hN ▸ span_sub_one_mul_self_le ι
  have fm := @mul_mem_powerFiltration p _ B _ _ N nn tp
  have iN : ∀ y, ι y - 1 ∈ N := fun y => hN ▸ Submodule.subset_span ⟨y, rfl⟩
  have kn : ∀ y ∈ N, κ y ∈ N := hN.le.trans (Submodule.span_le (p := N.comap κ.toLinearMap).2 (by rintro _ ⟨y, rfl⟩; simpa [hk] using iN (k y)))
  have f2 : powerFiltration N 2 ≤ N * N := by rw [powerFiltration, sq, mul_assoc]; exact mul_le_mul_right (top_mul_le_and_mul_top_le nn tp).2 _
  replace l2 : ∀ y ∈ powerFiltration N 2, ℓ y = 0 := fun y m => l2 y (f2 m)
  have lF : ∀ j, ∀ y ∈ L ^ j, y ∈ powerFiltration N j := fun j y m => by
    rw [hL, Submodule.span_pow] at m
    have := Submodule.span_subset_span _ ℚ_[p] _ m
    rw [← Submodule.span_pow, ← hN] at this
    simpa [powerFiltration] using Submodule.mul_mem_mul this (Submodule.mem_top (x := (1 : B)))
  have l1' : ∀ y ∈ L, y ∈ powerFiltration N 1 := by simpa using lF 1
  have fc : powerFiltration N c = ⊥ := by simp [powerFiltration, hc]
  have sp : ∀ j, powerFiltration N j ≤ Submodule.span _ (L ^ j : Submodule ℤ_[p] B) ⊔ powerFiltration N (j + 1) := fun j => by
    rw [powerFiltration, ← tp, Submodule.mul_sup, mul_one, ← pow_succ]
    refine sup_le_sup ?_ fun y m => by simpa [powerFiltration] using Submodule.mul_mem_mul m (Submodule.mem_top (x := (1 : B)))
    rw [hN, hL, Submodule.span_pow, Submodule.span_pow]
    exact Submodule.span_mono Submodule.subset_span
  have zs : ∀ (t : ℤ_[p]) (y : B), t • y = (t : ℚ_[p]) • y := fun t y => (IsScalarTower.algebraMap_smul ℚ_[p] t y).symm
  have k1 : ∀ y ∈ L, ∃ l ∈ L, κ y - y - p • l ∈ powerFiltration N 2 := fun y m => by
    rw [hL] at m
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨y, rfl⟩ := m; exact (kp y).imp fun l a => ⟨a.1, by simpa [hk] using lF 2 _ ((sq L).ge a.2)⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y y' _ _ a b => obtain ⟨⟨l, a, a'⟩, l', b, b'⟩ := And.intro a b; exact ⟨_, add_mem a b, by convert add_mem a' b' using 1; rw [map_add, smul_add]; abel⟩
    | smul s y _ a => obtain ⟨l, a, a'⟩ := a; exact ⟨_, L.smul_mem s a, by convert Submodule.smul_mem _ (s : ℚ_[p]) a' using 1; rw [zs, zs, map_smul]; module⟩
  have kj : ∀ j, ∀ y ∈ L ^ j, ∃ l ∈ L ^ j, κ y - y - p • l ∈ powerFiltration N (j + 1) := fun j y m => by
    induction m using Submodule.pow_induction_on_left' with
    | algebraMap r => exact ⟨0, zero_mem _, by simp [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] B]⟩
    | add y y' _ _ _ a b => obtain ⟨⟨l, a, a'⟩, l', b, b'⟩ := And.intro a b; exact ⟨_, add_mem a b, by convert add_mem a' b' using 1; rw [map_add, smul_add]; abel⟩
    | mem_mul m hm i y hy a =>
      obtain ⟨⟨l, a, a'⟩, l', b, b'⟩ := And.intro a (k1 m hm)
      refine ⟨l' * y + m * l + p • (l' * l), pow_succ' L i ▸ add_mem (add_mem (Submodule.mul_mem_mul b hy) (Submodule.mul_mem_mul hm a)) (nsmul_mem (Submodule.mul_mem_mul b a) p), ?_⟩
      convert add_mem (fm (i + 1 + 1) b' (add_mem (lF _ _ hy) (nsmul_mem (lF _ _ a) p))) (fm (i + 1 + 1) (map_mem_powerFiltration κ kn (l1' m hm)) a') using 1
      simp only [map_mul, nsmul_eq_mul, mul_add, mul_sub, sub_mul, ← mul_assoc, ← (Nat.cast_commute p _).eq]; abel
  have p0 := padic_natCast_prime_ne_zero₂ (p := p)
  have lf := fun (Φ Ψ : End ℚ_[p] B) (h : ∀ Y ∈ ({Φ, Ψ} : Set _), ∀ j, ∀ y ∈ powerFiltration N j, Y y - κ y ∈ powerFiltration N (j + 1)) (Λ : Submodule ℤ_[p] B) (f : Λ.FG) => (exists_fg_stable_superlattice (scaledDeviationFromOne '' {Φ, Ψ}) (powerFiltration N) (L ^ ·) fg.pow (by simp [powerFiltration]) fc sp
    (fun j => ⟨(L ^ j).map ((scaledDeviationFromOne Φ).restrictScalars _) ⊔ (L ^ j).map ((scaledDeviationFromOne Ψ).restrictScalars _), ((fg.pow j).map _).sup ((fg.pow j).map _), by
      rintro _ ⟨_, rfl | rfl, rfl⟩ y m
      exacts [Submodule.mem_sup_left ⟨y, m, rfl⟩, Submodule.mem_sup_right ⟨y, m, rfl⟩]⟩) (fun j => Set.forall_mem_image.2 fun Y n y m => (kj j y m).imp fun l a => ⟨a.1, by
      convert Submodule.smul_mem _ (p : ℚ_[p])⁻¹ (add_mem (h Y n j y (lF j y m)) a.2) using 1
      simp only [scaledDeviationFromOne, LinearMap.smul_apply, LinearMap.sub_apply, End.one_apply, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
      match_scalars <;> field_simp <;> ring⟩) f).imp fun Λ' a => (⟨a.1, a.2.1, Set.forall_mem_image.1 a.2.2⟩ : Λ' ≥ Λ ∧ Λ'.FG ∧ ∀ Y ∈ ({Φ, Ψ} : Set _), ∀ y ∈ Λ', scaledDeviationFromOne Y y ∈ Λ')
  have iL : ∀ y, ι y - 1 ∈ L := fun y => hL ▸ Submodule.subset_span ⟨y, rfl⟩
  have yl : ∀ y a, scaledDeviationFromOne (LinearMap.mulLeft ℚ_[p] (ι y)) a = (p : ℚ_[p])⁻¹ • ((ι y - 1) * a) := fun y a => by simp [scaledDeviationFromOne, sub_mul]
  obtain ⟨D, d1, d2, d3⟩ := exists_fg_stable_superlattice (Set.range fun y => scaledDeviationFromOne (LinearMap.mulLeft ℚ_[p] (ι y))) (powerFiltration N) (L ^ ·) fg.pow (by simp [powerFiltration]) fc sp
    (fun j => ⟨(L * L ^ j).map (((p : ℚ_[p])⁻¹ • 1 : End ℚ_[p] B).restrictScalars _), (fg.mul (fg.pow j)).map _, Set.forall_mem_range.2 fun y a m => ⟨_, Submodule.mul_mem_mul (iL y) m, (yl y a).symm⟩⟩)
    (fun j => Set.forall_mem_range.2 fun y a m => ⟨0, zero_mem _, by rw [yl, sub_zero]; exact Submodule.smul_mem _ _ (fm _ (mem_powerFiltration_one_of_mem (iN y)) (lF j a m))⟩) (Submodule.fg_span_singleton 1)
  have xd : ∀ d : ℤ_[p], ∃ z ∈ D, ι (X (ofAdd d)) - 1 = d • z := fun d => by
    obtain rfl | d0 := eq_or_ne d 0
    · exact ⟨0, zero_mem _, by simp⟩
    obtain ⟨z, m, e⟩ := pow_prime_pow_apply_eq_add_smul o (d3 _ ⟨X (ofAdd (PadicInt.unitCoeff d0).1), rfl⟩) (d1 (Submodule.mem_span_singleton_self 1)) d.valuation
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_comm, ← PadicInt.unitCoeff_spec d0] at e
    refine ⟨_, D.smul_mem (PadicInt.unitCoeff d0)⁻¹.1 m, ?_⟩
    rw [e, add_sub_cancel_left, smul_smul, show d * (PadicInt.unitCoeff d0)⁻¹.1 = p ^ d.valuation from (Units.mul_inv_eq_iff_eq_mul _).2 ((PadicInt.unitCoeff_spec d0).trans (mul_comm _ _)), zs]; simp
  have x0 : ι (X (ofAdd 0)) = 1 := by simp
  have xa : ∀ s t, ι (X (ofAdd (s + t))) = ι (X (ofAdd s)) * ι (X (ofAdd t)) := fun s t => by simp
  have : ∀ i, ∃ u, u - 1 ∈ N ∧ u * κ (ι (X (ofAdd 1))) - ι (X (ofAdd b.1)) * u ∈ powerFiltration N (i + 2) := fun i => by
    induction i with
    | zero =>
      obtain ⟨s, e⟩ := exists_sub_smul_mem_powerFiltration_two nn tp (X := fun t => ι (X (ofAdd t))) x0 xa (fun _ => iN _) xc o kn l1 l2 lx lf bz tc
      have := l2 _ e
      simp only [map_sub, map_smul, l1, lb, sub_zero, smul_eq_mul, ← sub_mul, mul_eq_zero, lx, or_false, sub_eq_zero] at this
      refine ⟨1, by simp, ?_⟩
      convert sub_mem e (map_sub_sub_smul_mem_powerFiltration_succ nn tp (X := fun t => ι (X (ofAdd t))) x0 xa (fun _ => iN _) xc (.id _ _) (b := 0) le_rfl (mem_powerFiltration_one_of_mem (iN (X (ofAdd 1)))) (by simp) b.1) using 1
      simp [zs, this]
    | succ i ih =>
      obtain ⟨u, a, e⟩ := ih
      exact exists_conjugator_mod_powerFiltration_succ nn tp (X := fun t => ι (X (ofAdd t))) x0 xa (fun _ => iN _) xc o kn l1 l2 lx lf bz tc (fun y m => ⟨c, hc.le (Submodule.pow_mem_pow _ m c)⟩) ⟨D, d2, xd⟩ hb (by omega) a e
  exact (this c).imp fun u a => ⟨a.1, sub_eq_zero.1 (fc.le (powerFiltration_antitone (by omega) a.2))⟩
end ProPGrothendieck.VirtuallySolubleAction
