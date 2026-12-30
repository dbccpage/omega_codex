import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Products
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Descent


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Matrix NormedSpace ProPGrothendieck.SenTheoryCharts
open scoped Kronecker Topology

section
variable {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {H : Type} [Group H] [TopologicalSpace H] [MulSemiringAction H ℂ_[p]] {χ : H →* ℤ_[p]ˣ} (o : TateSenOneVariable χ ℂ_[p])
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def IsSenOperator₂AtEveryPrime (χ : H →* ℤ_[p]ˣ) (ρ : H →* Matrix ι ι ℚ_[p]) (Θ : Matrix ι ι ℂ_[p]) : Prop := ∃ P : GL ι ℂ_[p], ∀ᶠ s : H in nhds 1, ∀ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ →
  exp (zC p l) = zC p (χ s) → bc (ρ s) * P.1.map (s • ·) = exp (zC p l • Θ) * P

private def IsLocalExponentialFormAtEveryPrime (χ : H →* ℤ_[p]ˣ) (ρ : H →* Matrix ι ι ℚ_[p]) (P A : Matrix ι ι ℂ_[p]) : Prop := ∀ᶠ s in 𝓝 1, ∀ l, IsCharacterLogarithmAtEveryPrime χ s l → bc (ρ s) * P.map (s • ·) = P * exp ((l : ℚ_[p]) • A)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
include o in
private theorem bcf (s : H) (T : Matrix κ ι ℚ_[p]) : (bc T).map (s • ·) = bc T := Matrix.ext fun i j => by
  show s • algebraMap ℚ_[p] ℂ_[p] (T i j) = algebraMap ℚ_[p] ℂ_[p] (T i j)
  rw [Algebra.algebraMap_eq_smul_one, act_smul o.iso, smul_one]

include o in
private theorem baseChange_rep_cocycle (ρ : H →* Matrix ι ι ℚ_[p]) (s t : H) : bc (ρ (s * t)) = bc (ρ s) * (bc (ρ t)).map (s • ·) := by rw [bcf o, map_mul]; exact Matrix.map_mul

section
variable {C : Type} [NormedCommRing C] [IsUltrametricDist C] [MulSemiringAction H C]

omit [IsUltrametricDist C] [DecidableEq ι] [DecidableEq κ] in
private theorem kk (a b : Matrix ι ι C) (c d : Matrix κ κ C) {x y} (h : a * b = x) (k : c * d = y) : x ⊗ₖ y = a ⊗ₖ c * b ⊗ₖ d := h ▸ k ▸ mul_kronecker_mul _ _ _ _

private theorem tw {R : Type} [Ring R] {T T' P Q A B : R} (a : T * P = P * A) (b : T' * Q = Q * B) (c : Commute A Q) (d : Commute P T') : (T + T') * (P * Q) = P * Q * (A + B) := by
  rw [add_mul, mul_add, ← mul_assoc, a, mul_assoc, c.eq, ← mul_assoc T', ← d.eq, mul_assoc P T', b, mul_assoc, mul_assoc]

private def kl : Mx ι C →+* Mx (ι × κ) C where
  toFun x := kroneckerMap (· * ·) x (1 : Matrix κ κ C)
  map_one' := one_kronecker_one
  map_mul' a b := kk a b 1 1 rfl (mul_one _)
  map_zero' := zero_kronecker _
  map_add' _ _ := add_kronecker _ _ _

private def kr : Mx κ C →+* Mx (ι × κ) C where
  toFun x := kroneckerMap (· * ·) (1 : Matrix ι ι C) x
  map_one' := one_kronecker_one
  map_mul' a b := kk 1 1 a b (mul_one _) rfl
  map_zero' := kronecker_zero _
  map_add' _ _ := kronecker_add _ _ _

private theorem kronecker_left_mul_right (x : Mx ι C) (y : Mx κ C) : kl x * kr y = kroneckerMap (· * ·) x y ∧ Commute (kl x) (kr y) := by
  have a : kl x * kr y = kroneckerMap (· * ·) x y := (kk x 1 1 y (Matrix.mul_one _) (Matrix.one_mul _)).symm
  exact ⟨a, a.trans (kk 1 x y 1 (Matrix.one_mul _) (Matrix.mul_one _))⟩

omit [Fintype ι] [TopologicalSpace H] [IsUltrametricDist C] [MulSemiringAction H ℂ_[p]] in
private theorem one_fix (s : H) (i j : ι) : s • (1 : Matrix ι ι C) i j = (1 : Matrix ι ι C) i j := by rw [one_apply]; split_ifs <;> simp

omit [MulSemiringAction H ℂ_[p]] [TopologicalSpace H] in
private theorem e1 : ∀ (s : H) (x : Mx ι C), kl (s • x) = s • kl (κ := κ) x := fun s x => Matrix.ext fun i j => ((smul_mul' s (x i.1 j.1) ((1 : Matrix κ κ C) i.2 j.2)).trans (congrArg (s • x i.1 j.1 * ·) (one_fix s i.2 j.2))).symm

omit [MulSemiringAction H ℂ_[p]] [TopologicalSpace H] in
private theorem e2 : ∀ (s : H) (x : Mx κ C), kr (s • x) = s • kr (ι := ι) x := fun s x => Matrix.ext fun i j => ((smul_mul' s ((1 : Matrix ι ι C) i.1 j.1) (x i.2 j.2)).trans (congrArg (· * s • x i.2 j.2) (one_fix s i.1 j.1))).symm

private theorem k1 (o : ‖(1 : C)‖ ≤ 1) : Continuous (kl : Mx ι C →+* Mx (ι × κ) C) := AddMonoidHomClass.continuous_of_bound _ 1 fun x => (Mx.le_iff _ (by positivity)).2 fun i j =>
    (norm_mul_le (x i.1 j.1) ((1 : Mx κ C) i.2 j.2)).trans ((mul_le_mul (Mx.ent x _ _) ((Mx.ent _ _ _).trans (Mx.one_le o)) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

private theorem k2 (o : ‖(1 : C)‖ ≤ 1) : Continuous (kr : Mx κ C →+* Mx (ι × κ) C) := AddMonoidHomClass.continuous_of_bound _ 1 fun x => (Mx.le_iff _ (by positivity)).2 fun i j =>
    (norm_mul_le ((1 : Mx ι C) i.1 j.1) (x i.2 j.2)).trans (mul_le_mul ((Mx.ent _ _ _).trans (Mx.one_le o)) (Mx.ent x _ _) (norm_nonneg _) zero_le_one)

omit [MulSemiringAction H ℂ_[p]] in
include hp in
private theorem tgAtEveryPrime (cc : Continuous fun s => (χ s : ℤ_[p])) {E E' F : Type} [NormedRing E] [MulSemiringAction H E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [NormedRing E']
    [MulSemiringAction H E'] [NormedAlgebra ℚ_[p] E'] [IsUltrametricDist E'] [CompleteSpace E'] [NormedRing F] [MulSemiringAction H F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [CompleteSpace F]
    (o1 : ‖(1 : E)‖ ≤ 1) (o2 : ‖(1 : E')‖ ≤ 1) (o3 : ‖(1 : F)‖ ≤ 1) (f : E →+* F) (f' : E' →+* F) (k1 : Continuous f) (k2 : Continuous f') (e1 : ∀ (s : H) x, f (s • x) = s • f x)
    (e2 : ∀ (s : H) x, f' (s • x) = s • f' x) (c : ∀ x y, Commute (f x) (f' y)) {u : H → E} {v : H → E'} {P : Eˣ} {Q : E'ˣ} {A Θ : E} {B Θ' : E'} (g : OdGAtEveryPrime χ u P A) (g' : OdGAtEveryPrime χ v Q B)
    (a : Θ * P = P * A) (b : Θ' * Q = Q * B) {w : H → F} (hw : ∀ s, w s = f (u s) * f' (v s)) : ∃ (R : Fˣ) (D : F), (f Θ + f' Θ') * R.1 = R.1 * D ∧ OdGAtEveryPrime χ w R.1 D := by
  obtain rfl : w = _ := funext hw
  exact ⟨Units.map f.toMonoidHom P * Units.map f'.toMonoidHom Q, f A + f' B, tw (P := f P) (Q := f' Q) (by rw [← map_mul, a, map_mul]) (by rw [← map_mul, b, map_mul]) (c _ _) (c _ _),
    senOperator_mul_atEveryPrime hp cc o3 (P := f P) (Q := f' Q) (senOperator_map_atEveryPrime hp cc o1 f k1 e1 g) (senOperator_map_atEveryPrime hp cc o2 f' k2 e2 g') (fun s => by rw [← e1]; exact (c _ _).symm) (c _ _) (c _ _)⟩

omit [MulSemiringAction H ℂ_[p]] in
include hp in
private theorem exists_exponentialForm_kronecker_sum_atEveryPrime [NormedAlgebra ℚ_[p] C] [CompleteSpace C] (o : TateSenOneVariable χ C) (u : H → Mx ι C) (v : H → Mx κ C) (P : (Mx ι C)ˣ) (Q : (Mx κ C)ˣ) (A Θ : Mx ι C) (B Θ' : Mx κ C)
    (g : OdGAtEveryPrime χ u P A) (g' : OdGAtEveryPrime χ v Q B) (a : Θ * P = P * A) (b : Θ' * Q = Q * B) (w : H → Mx (ι × κ) C) (hw : ∀ s, w s = kroneckerMap (· * ·) (u s) (v s)) :
    ∃ (R : (Mx (ι × κ) C)ˣ) (D : Mx (ι × κ) C), (kl Θ + kr Θ' : Mx (ι × κ) C) * R.1 = R.1 * D ∧ OdGAtEveryPrime χ w R.1 D :=
  tgAtEveryPrime hp o.cc (Mx.one_le o.one) (Mx.one_le o.one) (Mx.one_le o.one) kl kr (k1 o.one) (k2 o.one) e1 e2 (fun x y => (kronecker_left_mul_right x y).2) g g' a b fun s => (hw s).trans (kronecker_left_mul_right (u s) (v s)).1.symm

end

omit [DecidableEq ι] in
private theorem ker_span {C : Type} [Field C] (K : Subfield C) (B : Matrix ι ι C) (hB : ∀ i j, B i j ∈ K) (y : ι → C) (h : B *ᵥ y = 0) : y ∈ Submodule.span C {x | (∀ i, x i ∈ K) ∧ B *ᵥ x = 0} := by
  classical
  let e := Module.Basis.ofVectorSpace K C
  have : y = ∑ j ∈ Finset.univ.biUnion fun i => (e.repr (y i)).support, e j • fun i => (e.repr (y i) j : C) := funext fun i => by
    rw [Finset.sum_apply]
    conv_lhs => rw [← e.linearCombination_repr (y i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (e.repr (y i)).support) (Finset.mem_univ i)) _ (by simp)]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => (e.repr (y i) j).2, funext fun i => ?_⟩)
  have k : ∑ a, (⟨B i a, hB i a⟩ : K) • y a = 0 := congrFun h i
  have := congrArg (fun z => ((e.repr z j : K) : C)) k
  simpa [map_sum, mulVec, dotProduct] using this
include hp

private theorem isSenOperator_iff_isLocalExponentialForm_atEveryPrime {ρ : H →* Matrix ι ι ℚ_[p]} {Θ : Matrix ι ι ℂ_[p]} : IsSenOperator₂AtEveryPrime χ ρ Θ ↔ ∃ (P : GL ι ℂ_[p]) (A : Matrix ι ι ℂ_[p]), Θ * P = P * A ∧ IsLocalExponentialFormAtEveryPrime χ ρ P A := by
  have e : ∀ (l : ℤ_[p]) (P : GL ι ℂ_[p]) (A : Matrix ι ι ℂ_[p]), Θ * P = P * A → exp (zC p l • Θ) * P = P * exp ((l : ℚ_[p]) • A) := fun l P A h => by
    rw [show zC p l • Θ = (l : ℚ_[p]) • Θ from Matrix.ext fun i j => (Algebra.smul_def (l : ℚ_[p]) (Θ i j)).symm]
    exact (exp_smul_mul_unit_eq_unit_mul_exp_smul (E := Mx ι ℂ_[p]) P (x := Θ) (y := A) h (l : ℚ_[p]) :)
  constructor
  · rintro ⟨P, h⟩
    have a : Θ * P = P * (P⁻¹.1 * Θ * P) := by rw [mul_assoc, Units.mul_inv_cancel_left]
    exact ⟨P, _, a, h.mono fun s hs l hl => (hs l hl.1 ((exp_zC_eq_zC_iff_atEveryPrime ex_holds₂_atEveryPrime hp hl.1).2 hl.2)).trans (e l P _ a)⟩
  · rintro ⟨P, A, a, h⟩
    exact ⟨P, h.mono fun s hs l l1 l2 => (hs l ⟨l1, (exp_zC_eq_zC_iff_atEveryPrime ex_holds₂_atEveryPrime hp l1).1 l2⟩).trans (e l P A a).symm⟩
variable [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
include o

private theorem rectAtEveryPrime {A : Matrix κ κ ℂ_[p]} {B : Matrix ι ι ℂ_[p]} {b : Matrix κ ι ℂ_[p]} (q : ∀ᶠ s : H in 𝓝 1, A.map (s • ·) = A ∧ B.map (s • ·) = B ∧
    ∀ l, IsCharacterLogarithmAtEveryPrime χ s l → exp ((l : ℚ_[p]) • A) * b.map (s • ·) = b * exp ((l : ℚ_[p]) • B)) : A * b = b * B := by
  let P := Mx κ ℂ_[p] × Mx ι ℂ_[p]
  have : IsUltrametricDist P := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => max_le
    ((IsUltrametricDist.norm_add_le_max a.1 b.1).trans (max_le_max (norm_fst_le a) (norm_fst_le b))) ((IsUltrametricDist.norm_add_le_max a.2 b.2).trans (max_le_max (norm_snd_le a) (norm_snd_le b)))
  have n : ‖(1 : P)‖ ≤ 1 := max_le (Mx.one_le (by simp)) (Mx.one_le (by simp))
  let z : P := (A, B)
  let c : Mx (κ ⊕ ι) ℂ_[p] := fromBlocks 0 b 0 0
  have cb : Continuous (blockDiagonalRingHom₂ : P →+* _) := AddMonoidHomClass.continuous_of_bound _ 1 fun x => by simpa using norm_blockDiagonal_le x
  refine (blockDiagonal_mul_eq_mul_blockDiagonal_iff _ _ _ _ _ _ c c rfl rfl).1 (mul_eq_mul_of_exp_intertwine_atEveryPrime hp (Od_matrix o) (A := blockDiagonalRingHom₂ z) (B := blockDiagonalRingHom₂ z) ?_)
  filter_upwards [q, lo_small_atEveryPrime hp o.cc z (δ := ((p : ℝ)⁻¹ ^ 2)) (inv_prime_pow_two_pos)] with s a w
  have f : s • blockDiagonalRingHom₂ z = blockDiagonalRingHom₂ z := Matrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j
    exacts [congrFun (congrFun a.1 i) j, smul_zero s, smul_zero s, congrFun (congrFun a.2.1 i) j]
  refine ⟨f, f, fun l hl => ?_⟩
  have y := (ey_holds₂_atEveryPrime p P hp n _ (w.2 l hl)).2
  rw [show exp ((l : ℚ_[p]) • blockDiagonalRingHom₂ z) = blockDiagonalRingHom₂ (exp ((l : ℚ_[p]) • z)) from ((y _ blockDiagonalRingHom₂ cb).trans (congrArg exp (map_padic_smul_of_continuous (E := P) blockDiagonalRingHom₂ cb (l : ℚ_[p]) z :))).symm, show exp ((l : ℚ_[p]) • z) = (_, _) from Prod.ext (y _ (RingHom.fst _ _) continuous_fst) (y _ (RingHom.snd _ _) continuous_snd)]
  exact (blockDiagonal_mul_eq_mul_blockDiagonal_iff _ _ _ _ (b.map (s • ·)) _ _ _ (Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> first | rfl | exact smul_zero s) rfl).2 (a.2.2 l hl)

private theorem eventually_exponent_fixed_atEveryPrime {ρ : H →* Matrix ι ι ℚ_[p]} {P : GL ι ℂ_[p]} {A} (g : IsLocalExponentialFormAtEveryPrime χ ρ P A) : ∀ᶠ s : H in 𝓝 1, A.map (s • ·) = A :=
  senOperator_eventually_fixed_atEveryPrime hp (Od_matrix (n := ι) o) (u := fun s => bc (ρ s)) (baseChange_rep_cocycle o ρ) (P := P) g

private theorem natAtEveryPrime {ρ : H →* Matrix ι ι ℚ_[p]} {ρ' : H →* Matrix κ κ ℚ_[p]} {Θ Θ'} (h : IsSenOperator₂AtEveryPrime χ ρ Θ) (h' : IsSenOperator₂AtEveryPrime χ ρ' Θ') (T : Matrix κ ι ℚ_[p]) (i : ∀ᶠ e in 𝓝 1, T * ρ e = ρ' e * T) : bc T * Θ = Θ' * bc T := by
  obtain ⟨P, A, a, g⟩ := (isSenOperator_iff_isLocalExponentialForm_atEveryPrime hp).1 h
  obtain ⟨Q, B, b, g'⟩ := (isSenOperator_iff_isLocalExponentialForm_atEveryPrime hp).1 h'
  have qq : Q.1 * (Q⁻¹.1 * bc T * P.1) = bc T * P.1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc, Q.mul_inv, Matrix.one_mul]
  have cn : ∀ x y : Matrix κ ι ℂ_[p], Q.1 * x = Q.1 * y → x = y := fun x y e => by simpa only [← Matrix.mul_assoc, Q.inv_mul, Matrix.one_mul] using congrArg (Q⁻¹.1 * ·) e
  have := rectAtEveryPrime hp o (A := B) (B := A) (b := Q⁻¹.1 * bc T * P.1) (by
    filter_upwards [eventually_exponent_fixed_atEveryPrime hp o g, eventually_exponent_fixed_atEveryPrime hp o g', g, g', i] with s a b c d e
    refine ⟨b, a, fun l hl => cn _ _ ?_⟩
    have m : ∀ {α β γ : Type} [Fintype β] (x : Matrix α β ℂ_[p]) (y : Matrix β γ ℂ_[p]), (x * y).map (s • ·) = x.map (s • ·) * y.map (s • ·) := fun x y =>
      Matrix.map_mul (f := MulSemiringAction.toRingHom H ℂ_[p] s)
    have e' : bc T * bc (ρ s) = bc (ρ' s) * bc T := Matrix.map_mul.symm.trans ((congrArg bc e).trans Matrix.map_mul)
    rw [← Matrix.mul_assoc, ← d l hl, Matrix.mul_assoc, ← m, qq, m, bcf o, ← Matrix.mul_assoc, ← e', Matrix.mul_assoc, c l hl, ← Matrix.mul_assoc, ← Matrix.mul_assoc Q.1, qq])
  have := congrArg (fun x => Q.1 * x * P⁻¹.1) this
  beta_reduce at this
  rw [← Matrix.mul_assoc Q.1, ← b, Matrix.mul_assoc Θ', qq, ← Matrix.mul_assoc Q.1, qq, Matrix.mul_assoc (bc T), ← a] at this
  simpa only [Matrix.mul_assoc, P.mul_inv, Matrix.mul_one] using this.symm

private theorem epsAtEveryPrime {ρ : H →* Matrix ι ι ℚ_[p]} {T} (h : IsSenOperator₂AtEveryPrime χ ρ T) : Classical.epsilon (IsSenOperator₂AtEveryPrime χ ρ) = T := by
  simpa [bc] using natAtEveryPrime hp o (Classical.epsilon_spec ⟨T, h⟩) h 1 (.of_forall fun e => by simp)

private theorem exiAtEveryPrime {ρ : H →* Matrix ι ι ℚ_[p]} (c : Continuous ρ) : IsSenOperator₂AtEveryPrime χ ρ (Classical.epsilon (IsSenOperator₂AtEveryPrime χ ρ)) := by
  obtain ⟨P, A, g⟩ := exists_senOperator_atEveryPrime hp (Od_matrix (n := ι) o) (u := fun s => bc (ρ s)) (baseChange_rep_cocycle o ρ) (show bc (ρ 1) = 1 by simp [bc]) (c.matrix_map (continuous_algebraMap _ _))
  exact Classical.epsilon_spec ⟨_, (isSenOperator_iff_isLocalExponentialForm_atEveryPrime hp).2 ⟨P, A, Units.inv_mul_cancel_right (P.1 * A) P, g⟩⟩

omit o in
private theorem norm_padicComplex_cast_le_inv_prime_sq_atEveryPrime (l : ℤ_[p]) (h : ‖l‖ < (p : ℝ)⁻¹) : ‖zC p l‖ ≤ ((p : ℝ)⁻¹ ^ 2) := (fun _ => (norm_zC₂ l).trans_le (norm_padicInt_coe_le_inv_prime_sq_atEveryPrime h)) hp

omit o in
private theorem scAtEveryPrime (ι : Type) [Fintype ι] [DecidableEq ι] (x : ℂ_[p]) (h : ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2)) : scalar ι (exp x) = exp (scalar ι x) :=
  (ey_holds₂_atEveryPrime p ℂ_[p] hp (by simp) x h).2 _ (scalar ι) (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id))

private theorem c1AtEveryPrime (ρ : H →* Matrix Unit Unit ℚ_[p]) (h : ∀ e, ρ e () () = ((χ e : ℤ_[p]) : ℚ_[p])) : Classical.epsilon (IsSenOperator₂AtEveryPrime χ ρ) () () = 1 := by
  have : IsSenOperator₂AtEveryPrime χ ρ 1 := ⟨1, .of_forall fun s l l1 l2 => by
    rw [show zC p l • (1 : Matrix Unit Unit ℂ_[p]) = scalar Unit (zC p l) by ext; simp, ← scAtEveryPrime hp _ _ (norm_padicComplex_cast_le_inv_prime_sq_atEveryPrime hp l l1), l2]
    ext ⟨⟩ ⟨⟩
    simp [bc, mul_apply, h]; rfl⟩
  rw [epsAtEveryPrime hp o this, one_apply_eq]

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
private theorem c2AtEveryPrime {ρ : H →* Matrix ι ι ℚ_[p]} {ρ' : H →* Matrix κ κ ℚ_[p]} {Θ Θ'} (c : IsSenOperator₂AtEveryPrime χ ρ Θ) (c' : IsSenOperator₂AtEveryPrime χ ρ' Θ') (r : H →* Matrix (ι × κ) (ι × κ) ℚ_[p]) (hr : ∀ e, r e = ρ e ⊗ₖ ρ' e) : IsSenOperator₂AtEveryPrime χ r (Θ ⊗ₖ (1 : Matrix κ κ ℂ_[p]) + (1 : Matrix ι ι ℂ_[p]) ⊗ₖ Θ') := by
  obtain ⟨P, A, a, g⟩ := (isSenOperator_iff_isLocalExponentialForm_atEveryPrime hp).1 c
  obtain ⟨Q, B, b, g'⟩ := (isSenOperator_iff_isLocalExponentialForm_atEveryPrime hp).1 c'
  obtain ⟨R, D, h1, h2⟩ := exists_exponentialForm_kronecker_sum_atEveryPrime hp o (fun s => bc (ρ s)) (fun s => bc (ρ' s)) P Q A Θ B Θ' g g' a b (fun s => bc (r s)) fun s => Matrix.ext fun i j =>
    (congrArg (fun x => algebraMap ℚ_[p] ℂ_[p] (x i j)) (hr s)).trans (map_mul (algebraMap ℚ_[p] ℂ_[p]) _ _)
  exact (isSenOperator_iff_isLocalExponentialForm_atEveryPrime hp).2 ⟨R, D, h1, h2⟩

private theorem c3AtEveryPrime {ρ : H →* Matrix ι ι ℚ_[p]} {Θ} (c : IsSenOperator₂AtEveryPrime χ ρ Θ) : ∃ U : OpenSubgroup H, ∀ (k : ℤ) v, Θ *ᵥ v = (k : ℂ_[p]) • v →
    v ∈ Submodule.span ℂ_[p] {u | ∀ s ∈ U, bc (ρ s) *ᵥ (fun i => s • u i) = zC p (χ s) ^ k • u} := by
  obtain ⟨P, A, a, g⟩ := (isSenOperator_iff_isLocalExponentialForm_atEveryPrime hp).1 c
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_of_eventually_nhds_one ((g.and (eventually_exponent_fixed_atEveryPrime hp o g)).and (lo_small_atEveryPrime hp o.cc (E := Mx ι ℂ_[p]) A (δ := ((p : ℝ)⁻¹ ^ 2)) (inv_prime_pow_two_pos)))
  refine ⟨U.toOpenSubgroup, fun k v hv => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = P.1 *ᵥ y := ⟨P⁻¹.1 *ᵥ v, by rw [mulVec_mulVec, P.mul_inv, one_mulVec]⟩
  have hy : (A - (k : ℂ_[p]) • 1) *ᵥ y = 0 := by
    have := congrArg (P⁻¹.1 *ᵥ ·) hv
    beta_reduce at this
    rw [mulVec_mulVec y, a, mulVec_smul, mulVec_mulVec, mulVec_mulVec, Units.inv_mul_cancel_left, P.inv_mul] at this
    rw [sub_mulVec, smul_mulVec, this, sub_self]
  let K := FixedPoints.subfield U.toSubgroup ℂ_[p]
  have := ker_span K (A - (k : ℂ_[p]) • 1) (fun i j => K.sub_mem (x := A i j) (fun s => congrFun (congrFun (hU s.val s.2).1.2 i) j) (K.mul_mem (y := (1 : Matrix ι ι ℂ_[p]) i j) (intCast_mem _ k) fun s => one_fix s.val i j)) y hy
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span P.1.mulVecLin this)
  rintro _ ⟨x, ⟨x1, x2⟩, rfl⟩ s hs
  obtain ⟨⟨u1, -⟩, ⟨l, hl⟩, u2⟩ := hU s hs
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at x2
  have e1 : (fun i => s • P.1.mulVecLin x i) = P.1.map (s • ·) *ᵥ x := funext fun i => (Finset.smul_sum).trans (Finset.sum_congr rfl fun j _ => (smul_mul' s _ _).trans (congrArg (s • P.1 i j * ·) (x1 j ⟨s, hs⟩)))
  have n := norm_mul_intCast_le_inv_prime_sq_atEveryPrime k (norm_padicComplex_cast_le_inv_prime_sq_atEveryPrime hp l hl.1)
  let b : Matrix ι ι ℂ_[p] := of fun i _ => x i
  have e2 := norm_mul_exp_sub_exp_mul_atEveryPrime hp (E := Mx ι ℂ_[p]) (x := scalar ι (zC p l * k)) b ((Mx.le_iff _ (by positivity)).2 fun i j => by
    show ‖diagonal (fun _ => zC p l * k) i j‖ ≤ _
    rw [diagonal_apply]; split_ifs
    exacts [n, by simp]) (u2 l hl)
  have e3 : b * scalar ι (zC p l * k) - (l : ℚ_[p]) • A * b = 0 := Matrix.ext fun i j => by
    rw [smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, scalar_apply, mul_diagonal, show (A * b) i j = (k : ℂ_[p]) * x i from congrFun x2 i, Algebra.smul_def]
    show x i * (zC p l * k) - zC p l * _ = 0
    ring
  have e4 : b * exp (scalar ι (zC p l * k)) - exp ((l : ℚ_[p]) • A) * b = 0 := (norm_eq_zero (E := Mx ι ℂ_[p])).1 (e2.trans ((norm_eq_zero (E := Mx ι ℂ_[p])).2 e3))
  rw [← scAtEveryPrime hp _ _ n, exp_mul_intCast_eq_zpow_atEveryPrime ex_holds₂_atEveryPrime hp (norm_padicComplex_cast_le_inv_prime_sq_atEveryPrime hp l hl.1), (exp_zC_eq_zC_iff_atEveryPrime ex_holds₂_atEveryPrime hp hl.1).2 hl.2, sub_eq_zero] at e4
  rw [e1, mulVec_mulVec, u1 l hl, ← mulVec_mulVec, ← map_smul]
  refine congrArg (P.1 *ᵥ ·) (funext fun i => ?_)
  have := congrFun (congrFun e4 i) i
  rw [scalar_apply, mul_diagonal, mul_comm] at this
  exact this.symm

private theorem genAtEveryPrime : ∃ Θ : Fam p H, IsNaturalTensorDerivation χ 1 Θ ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]), Continuous ρ → (∀ T, IsSenOperator₂AtEveryPrime χ ρ T ↔ T = Θ ι ρ) ∧
    ∃ U : OpenSubgroup H, ∀ (k : ℤ) v, Θ ι ρ *ᵥ v = (k : ℂ_[p]) • v → v ∈ Submodule.span ℂ_[p] {u | ∀ s ∈ U, bc (ρ s) *ᵥ (fun i => s • u i) = zC p (χ s) ^ k • u} :=
  ⟨fun _ _ _ ρ => Classical.epsilon (IsSenOperator₂AtEveryPrime χ ρ), ⟨c1AtEveryPrime hp o, fun _ _ _ _ _ _ _ _ c c' => ⟨natAtEveryPrime hp o (exiAtEveryPrime hp o c) (exiAtEveryPrime hp o c'), fun r hr => epsAtEveryPrime hp o (c2AtEveryPrime hp o (exiAtEveryPrime hp o c) (exiAtEveryPrime hp o c') r hr)⟩⟩,
    fun _ _ _ _ c => ⟨fun _ => ⟨fun h => (epsAtEveryPrime hp o h).symm, fun h => h ▸ exiAtEveryPrime hp o c⟩, c3AtEveryPrime hp o (exiAtEveryPrime hp o c)⟩⟩

end

theorem se_holds₂_atEveryPrime : SenTheoryOnInertiaAtEveryPrime := fun _ _ H hp o =>
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  genAtEveryPrime hp (Od_inertiaCyclotomicChar_of_isOpen_atEveryPrime hp H o)

end ProPGrothendieck.SurfaceGroupOuterActions
