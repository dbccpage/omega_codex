import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint
section alg
variable {A : Type} [CommRing A]

lemma mem_jac {x : A} : x ∈ Ring.jacobson A ↔ ∀ y, IsUnit (x * y + 1) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]

lemma J_le (J : Ideal A) (hJ : J * J = ⊥) : J ≤ Ring.jacobson A := fun x hx =>
  nilradical_le_jacobson A ⟨2, by rw [pow_two]; exact (Ideal.mem_bot).1 (hJ ▸ Ideal.mul_mem_mul hx hx)⟩

lemma isUnit_lift (J : Ideal A) (hJ : J ≤ Ring.jacobson A) {u : A} (h : IsUnit (Ideal.Quotient.mk J u)) :
    IsUnit u := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq] at hv
  have := mem_jac.1 (hJ hv) 1
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

lemma mk_mem_jac (J : Ideal A) (hJ : J ≤ Ring.jacobson A) {x : A} :
    Ideal.Quotient.mk J x ∈ Ring.jacobson (A ⧸ J) ↔ x ∈ Ring.jacobson A := by
  rw [mem_jac, mem_jac]
  refine ⟨fun h y => isUnit_lift J hJ (by simpa using h (Ideal.Quotient.mk J y)), fun h y => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simpa using (h y).map (Ideal.Quotient.mk J)

variable {J : Ideal A}
lemma smul_jac (hm : Ring.jacobson A * J = ⊥) {a : A} (ha : a ∈ Ring.jacobson A) (y : J) : a • y = 0 :=
  Subtype.ext ((Ideal.mem_bot).1 (hm ▸ Ideal.mul_mem_mul ha y.2))

lemma smul_congr (hm : Ring.jacobson A * J = ⊥) {a b : A} (h : a - b ∈ Ring.jacobson A) (y : J) :
    a • y = b • y := by
  rw [← sub_eq_zero, ← sub_smul, smul_jac hm h]

lemma p_smul (hm : Ring.jacobson A * J = ⊥) {p : ℕ} (hp : (p : A) ∈ Ring.jacobson A) (y : J) : p • y = 0 := by
  rw [← Nat.cast_smul_eq_nsmul A]; exact smul_jac hm hp y

lemma op_add (hJ : J * J = ⊥) {n : ℕ} (x y : Matrix (Fin n) (Fin n) J) : op J (x + y) = op J x * op J y := by
  simp only [op, mul_add, add_mul, one_mul, mul_one]
  have : (x.map fun a => (a : A)) * (y.map fun a => (a : A)) = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => (Ideal.mem_bot).1 (hJ ▸ Ideal.mul_mem_mul (x i k).2 (y k j).2)
  rw [this]; ext i j; simp [Matrix.add_apply]; abel

lemma op_zero {n : ℕ} : op J (0 : Matrix (Fin n) (Fin n) J) = 1 := by ext i j; simp [op]

def opU (J : Ideal A) (hJ : J * J = ⊥) {n : ℕ} (x : Matrix (Fin n) (Fin n) J) : GL (Fin n) A :=
  ⟨op J x, op J (-x), by rw [← op_add hJ, add_neg_cancel, op_zero], by rw [← op_add hJ, neg_add_cancel, op_zero]⟩

lemma oneAddUnit_val (hJ : J * J = ⊥) {n : ℕ} (x : Matrix (Fin n) (Fin n) J) : (opU J hJ x).val = op J x := rfl

lemma oneAddUnit_add (hJ : J * J = ⊥) {n : ℕ} (x y : Matrix (Fin n) (Fin n) J) :
    opU J hJ (x + y) = opU J hJ x * opU J hJ y := Units.ext (op_add hJ x y)

lemma oneAddUnit_zero (hJ : J * J = ⊥) {n : ℕ} : opU J hJ (0 : Matrix (Fin n) (Fin n) J) = 1 := Units.ext op_zero

lemma oneAddUnit_nsmul (hJ : J * J = ⊥) {n : ℕ} (x : Matrix (Fin n) (Fin n) J) (k : ℕ) :
    opU J hJ (k • x) = opU J hJ x ^ k := by
  induction k with
  | zero => simp [oneAddUnit_zero]
  | succ k ih => rw [succ_nsmul, oneAddUnit_add, ih, pow_succ]

lemma op_inj {n : ℕ} {x y : Matrix (Fin n) (Fin n) J} (h : op J x = op J y) : x = y := by
  ext i j; have := congrFun (congrFun h i) j
  simp only [op, Matrix.add_apply, Matrix.map_apply, add_right_inj] at this
  exact this

lemma mk_op {n : ℕ} (x : Matrix (Fin n) (Fin n) J) :
    (op J x).map (Ideal.Quotient.mk J) = 1 := by
  ext i j; simp only [op, Matrix.map_apply, Matrix.add_apply, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (x i j).2, add_zero]
  rw [← Matrix.map_apply (f := Ideal.Quotient.mk J), Matrix.map_one _ (map_zero _) (map_one _)]


lemma invTranspose_mul₆ {n : ℕ} (X Y : GL (Fin n) A) : inverseTranspose₆ (X * Y) = inverseTranspose₆ X * inverseTranspose₆ Y := Units.ext (by
  simp [inverseTranspose₆, Matrix.transpose_mul])

lemma th_mul (u : ℤˣ) {n : ℕ} (X Y : GL (Fin n) A) : th u (X * Y) = th u X * th u Y := by
  unfold th; split_ifs
  · rfl
  · exact invTranspose_mul₆ X Y

lemma th_one' (u : ℤˣ) {n : ℕ} : th u (1 : GL (Fin n) A) = 1 := by
  unfold th; split_ifs
  · rfl
  · exact Units.ext (by simp [inverseTranspose₆])

lemma th_inv (u : ℤˣ) {n : ℕ} (X : GL (Fin n) A) : th u X⁻¹ = (th u X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← th_mul, inv_mul_cancel, th_one']

lemma th_map {B : Type} [CommRing B] (f : A →+* B) (u : ℤˣ) {n : ℕ} (X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  unfold th; split_ifs
  · rfl
  · exact Units.ext (by ext i j; simp [inverseTranspose₆, Matrix.GeneralLinearGroup.map])

lemma push_mul {B : Type} [CommRing B] (f : A →+* B) {n : ℕ} (X Y : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (X * Y) = Matrix.GeneralLinearGroup.map f X * Matrix.GeneralLinearGroup.map f Y :=
  map_mul _ _ _

lemma mul_mem_ideal {n : ℕ} (I : Ideal A) (X Y Z : Matrix (Fin n) (Fin n) A) (h : ∀ i j, Y i j ∈ I) (i j : Fin n) :
    (X * Y * Z) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (h k l))

end alg

lemma apply_eq_or_eq_neg_of_sq_rat {x : Qb} (hx : ∃ q : ℚ, x ^ 2 = (q : Qb)) (g : G) : g x = x ∨ g x = -x := by
  obtain ⟨q, hq⟩ := hx
  have : (g x - x) * (g x + x) = 0 := by
    have e : g (x ^ 2) = x ^ 2 := by rw [hq]; simp
    rw [map_pow] at e; linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

lemma chi_mul {x : Qb} (hx : ∃ q : ℚ, x ^ 2 = (q : Qb)) (h0 : x ≠ 0) (g h : G) :
    chi x (g * h) = chi x g * chi x h := by
  have hne : -x ≠ x := fun e => h0 (by linear_combination -e / 2)
  rcases apply_eq_or_eq_neg_of_sq_rat hx g with a | a <;> rcases apply_eq_or_eq_neg_of_sq_rat hx h with b | b <;>
    simp [chi, AlgEquiv.mul_apply, a, b, hne, map_neg]

lemma fix_mul_iff {x : Qb} (hx : ∃ q : ℚ, x ^ 2 = (q : Qb)) (h0 : x ≠ 0) (g h : G) :
    (g * h) x = x ↔ (g x = x ↔ h x = x) := by
  have hne : -x ≠ x := fun e => h0 (by linear_combination -e / 2)
  have hne' : x ≠ -x := fun e => hne e.symm
  rcases apply_eq_or_eq_neg_of_sq_rat hx g with a | a <;> rcases apply_eq_or_eq_neg_of_sq_rat hx h with b | b <;>
    simp [AlgEquiv.mul_apply, a, b, hne, hne', map_neg]

def eps (n : ℕ) (u : ℤˣ) (i : Fin n) : ℤ := if i.val ≤ n / 2 then 1 else (u : ℤ)

section act
variable {A : Type} [CommRing A] {J : Ideal A} {n : ℕ}
def act (δ s : Qb) (g : G) (x : Matrix (Fin n) (Fin n) J) : Matrix (Fin n) (Fin n) J := fun i j =>
  (eps n (chi s g) i * eps n (chi s g) j) • (if g δ = δ then x i j else -x j i)

lemma eps_mul (u v : ℤˣ) (i : Fin n) : eps n (u * v) i = eps n u i * eps n v i := by
  unfold eps; split_ifs <;> simp

lemma eps_sq (u : ℤˣ) (i : Fin n) : eps n u i * eps n u i = 1 := by
  unfold eps; split_ifs
  · simp
  · rcases Int.units_eq_one_or u with h | h <;> simp [h]

lemma act_add (δ s : Qb) (g : G) (x y : Matrix (Fin n) (Fin n) J) :
    act δ s g (x + y) = act δ s g x + act δ s g y := by
  ext1 i j; simp only [act, Matrix.add_apply]; split_ifs
  · simp [smul_add]
  · simp [smul_add]; abel

lemma act_mul {δ s : Qb} (hδ : ∃ q : ℚ, δ ^ 2 = (q : Qb)) (hδ0 : δ ≠ 0) (hs : ∃ q : ℚ, s ^ 2 = (q : Qb))
    (hs0 : s ≠ 0) (g h : G) (x : Matrix (Fin n) (Fin n) J) :
    act (J := J) δ s (g * h) x = act δ s g (act δ s h x) := by
  ext1 i j
  simp only [act, chi_mul hs hs0, eps_mul]
  by_cases a : g δ = δ <;> by_cases b : h δ = δ
  · rw [if_pos ((fix_mul_iff hδ hδ0 g h).2 (iff_of_true a b)), if_pos a, if_pos b]
    simp only [smul_neg, neg_neg, smul_smul, ← neg_smul]; congr 1; ring
  · rw [if_neg (fun e => b (((fix_mul_iff hδ hδ0 g h).1 e).1 a)), if_pos a, if_neg b]
    simp only [smul_neg, neg_neg, smul_smul, ← neg_smul]; congr 1; ring
  · rw [if_neg (fun e => a (((fix_mul_iff hδ hδ0 g h).1 e).2 b)), if_neg a, if_pos b]
    simp only [smul_neg, neg_neg, smul_smul, ← neg_smul]; congr 1; ring
  · rw [if_pos ((fix_mul_iff hδ hδ0 g h).2 (iff_of_false a b)), if_neg a, if_neg b]
    simp only [smul_neg, neg_neg, smul_smul, ← neg_smul]; congr 1; ring

lemma act_triv {δ s : Qb} {g : G} (h1 : g δ = δ) (h2 : g s = s) (x : Matrix (Fin n) (Fin n) J) :
    act δ s g x = x := by
  ext1 i j; simp [act, chi, h1, h2, eps]

lemma act_zero (δ s : Qb) (g : G) : act (J := J) (n := n) δ s g 0 = 0 := by
  ext1 i j; simp [act]

lemma signMatrix_eq_diagonal (u : ℤˣ) : sg n A u = Matrix.diagonal fun i => ((eps n u i : ℤ) : A) := by
  unfold sg eps; congr 1; ext i; split_ifs <;> simp

lemma signMatrix_mul_self₂ (u : ℤˣ) : sg n A u * sg n A u = 1 := by
  rw [signMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
  rw [← Int.cast_mul, eps_sq, Int.cast_one]

lemma inv_cong {I : Ideal A} {X : GL (Fin n) A} {S : Matrix (Fin n) (Fin n) A} (hS : S * S = 1)
    (h : Cong I X.val S) : Cong I (X⁻¹).val S := by
  intro i j
  have hX : X.val.map (Ideal.Quotient.mk I) = S.map (Ideal.Quotient.mk I) := by
    ext a b; exact Ideal.Quotient.eq.2 (h a b)
  have e1 : X.val.map (Ideal.Quotient.mk I) * (X⁻¹).val.map (Ideal.Quotient.mk I) = 1 := by
    rw [← Matrix.map_mul, X.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have e2 : S.map (Ideal.Quotient.mk I) * S.map (Ideal.Quotient.mk I) = 1 := by
    rw [← Matrix.map_mul, hS, Matrix.map_one _ (map_zero _) (map_one _)]
  have : (X⁻¹).val.map (Ideal.Quotient.mk I) = S.map (Ideal.Quotient.mk I) := by
    calc _ = (S.map (Ideal.Quotient.mk I) * S.map (Ideal.Quotient.mk I)) * (X⁻¹).val.map (Ideal.Quotient.mk I) := by
            rw [e2, one_mul]
      _ = S.map (Ideal.Quotient.mk I) * (X.val.map (Ideal.Quotient.mk I) * (X⁻¹).val.map (Ideal.Quotient.mk I)) := by
            rw [Matrix.mul_assoc, hX]
      _ = _ := by rw [e1, Matrix.mul_one]
  exact Ideal.Quotient.eq.1 (congrFun (congrFun this i) j)

lemma adjointAction_eq_act_of_cong (hm : Ring.jacobson A * J = ⊥) {δ s : Qb} {σ : Rep n A} {g : G}
    (hc : Cong (Ring.jacobson A) (σ g).val (sg n A (chi s g))) (x : Matrix (Fin n) (Fin n) J) :
    adM δ σ g x = act δ s g x := by
  have hi := inv_cong (signMatrix_mul_self₂ _) hc
  ext1 i j
  simp only [adM, act]
  have key : ∀ k l, ((σ g).val i k * (σ g)⁻¹.val l j) • (if g δ = δ then x k l else -x l k) =
      (sg n A (chi s g) i k * sg n A (chi s g) l j) • (if g δ = δ then x k l else -x l k) := fun k l =>
    smul_congr hm (by
      have : (σ g).val i k * (σ g)⁻¹.val l j - sg n A (chi s g) i k * sg n A (chi s g) l j =
        (σ g).val i k * ((σ g)⁻¹.val l j - sg n A (chi s g) l j) + ((σ g).val i k - sg n A (chi s g) i k) *
          sg n A (chi s g) l j := by ring
      rw [this]; exact add_mem (Ideal.mul_mem_left _ _ (hi l j)) (Ideal.mul_mem_right _ _ (hc i k))) _
  simp only [key, signMatrix_eq_diagonal, Matrix.diagonal_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
  simp only [if_true, ← Int.cast_mul, Int.cast_smul_eq_zsmul]

lemma twist_oneAddUnit_val (hJ : J * J = ⊥) (δ : Qb) (g : G) (y : Matrix (Fin n) (Fin n) J) :
    (th (chi δ g) (opU J hJ y)).val = 1 + (if g δ = δ then y else -yᵀ).map fun a => (a : A) := by
  by_cases h : g δ = δ
  · simp only [chi, th, if_pos h]; rfl
  · have : chi δ g ≠ 1 := by simp [chi, h]
    simp only [th, if_neg this, if_neg h]
    ext i j
    simp only [inverseTranspose₆, opU, op, Matrix.transpose_apply, Matrix.add_apply, Matrix.map_apply, Matrix.neg_apply,
      Matrix.one_apply, Units.inv_mk, Units.val_mk]
    simp [eq_comm]

lemma mul_twist_oneAddUnit_eq_adjointAction_mul (hJ : J * J = ⊥) (δ : Qb) (σ : Rep n A) (g : G) (y : Matrix (Fin n) (Fin n) J) :
    (σ g).val * (th (chi δ g) (opU J hJ y)).val = op J (adM δ σ g y) * (σ g).val := by
  rw [twist_oneAddUnit_val, ← Units.mul_inv_eq_iff_eq_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, (σ g).mul_inv]
  simp only [op]; congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, adM, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Matrix.transpose_apply] <;> ring

lemma lift_GL {n : ℕ} (J : Ideal A) (hJ : J ≤ Ring.jacobson A) (X : GL (Fin n) (A ⧸ J)) :
    ∃ Y : GL (Fin n) A, Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Y = X := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) A, M.map (Ideal.Quotient.mk J) = X.val :=
    ⟨fun i j => (Ideal.Quotient.mk_surjective (X.val i j)).choose, by
      ext i j; exact (Ideal.Quotient.mk_surjective (X.val i j)).choose_spec⟩
  have hd : IsUnit M.det := isUnit_lift J hJ (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]; exact (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit)
  refine ⟨((Matrix.isUnit_iff_isUnit_det M).2 hd).unit, Units.ext ?_⟩
  simp [Matrix.GeneralLinearGroup.map, hM]

lemma th_sub_one {I : Ideal A} (ε : ℤˣ) (X : GL (Fin n) A) (h : ∀ i j, (X.val - 1) i j ∈ I) (i j : Fin n) :
    ((th ε X).val - 1) i j ∈ I := by
  unfold th; split_ifs
  · exact h i j
  · have : (inverseTranspose₆ X).val - 1 = (-((X⁻¹).val * (X.val - 1) * 1))ᵀ := by
      simp [inverseTranspose₆, Matrix.mul_sub, Matrix.transpose_sub]
    rw [this, Matrix.transpose_apply, Matrix.neg_apply]
    exact neg_mem (mul_mem_ideal I _ _ _ h j i)

lemma conj_sub_one {I : Ideal A} (R X : GL (Fin n) A) (h : ∀ i j, (X.val - 1) i j ∈ I) (i j : Fin n) :
    ((R * X * R⁻¹).val - 1) i j ∈ I := by
  have : (R * X * R⁻¹).val - 1 = R.val * (X.val - 1) * (R⁻¹).val := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [this]; exact mul_mem_ideal I _ _ _ h i j

lemma locLift {δ : Qb} {H H₀ : Subgroup G} {u : G} (ε : ℤˣ) (R : GL (Fin n) A) (τ : Rep n A)
    (hτ : ∀ a ∈ H₀, ∀ b ∈ H₀, τ (a * b) = τ a * τ b) (hc : Cont H₀ (Ring.jacobson A) τ)
    (hH : ∀ h ∈ H, u⁻¹ * h * u ∈ H₀) (hfix : ∀ h ∈ H, h δ = δ) :
    LocHom δ H (fun h => R * th ε (τ (u⁻¹ * h * u)) * R⁻¹) := by
  refine ⟨fun a ha b hb => ?_, fun N => ?_⟩
  · have : chi δ a = 1 := by simp [chi, hfix a ha]
    rw [this, show th 1 (R * th ε (τ (u⁻¹ * b * u)) * R⁻¹) = R * th ε (τ (u⁻¹ * b * u)) * R⁻¹ from if_pos rfl]
    dsimp only
    rw [show u⁻¹ * (a * b) * u = (u⁻¹ * a * u) * (u⁻¹ * b * u) by group, hτ _ (hH a ha) _ (hH b hb), th_mul]
    group
  · obtain ⟨U, hU, hU'⟩ := hc N
    have hcont : Continuous fun g : G => u⁻¹ * g * u := (continuous_const.mul continuous_id).mul continuous_const
    have : (fun g : G => u⁻¹ * g * u) ⁻¹' U ∈ nhds (1 : G) := by
      apply hcont.continuousAt.preimage_mem_nhds; simpa using hU
    refine ⟨_, this, fun g hg hgH i j => conj_sub_one R _ (th_sub_one ε _ (hU' _ hg (hH g hgH))) i j⟩

lemma push_conj {B : Type} [CommRing B] (f : A →+* B) (ε : ℤˣ) (R X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (R * th ε X * R⁻¹) =
      Matrix.GeneralLinearGroup.map f R * th ε (Matrix.GeneralLinearGroup.map f X) *
        (Matrix.GeneralLinearGroup.map f R)⁻¹ := by
  rw [map_mul, map_mul, map_inv, th_map]
end act
end ArtinGaloisProofs.QuadraticCharacterAdjoint
