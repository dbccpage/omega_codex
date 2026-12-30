import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Tensors
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
open Filter Matrix Polynomial PadicInt ProP.Family
open ProP.Count (Mat)
open ProP.Count.Periods (tensor)

variable {R R' I J E V : Type} [CommRing R] [CommRing R'] {g l δ t k : ℕ} [Fact l.Prime]

theorem map_tensor (f : R →+* R') (A : Fin t → Fin δ → Matrix I J R) (u) :
    f (tensor A u) = tensor (fun b a => (A b a).map f) u := by
  simp [tensor]

theorem tensor_smul (c : Fin δ → R) (A : Fin t → Fin δ → Matrix I J R) :
    tensor (fun b a => c a • A b a) = (∏ a, c a) • tensor A := by
  ext
  simp [tensor, Finset.prod_mul_distrib, Finset.mul_sum]

variable (R) in
def denominator (D : ℕ) : R := (vandermonde fun i : Fin (D + 1) => (i : R)).det

theorem denominator_ne_zero [IsDomain R] [CharZero R] (D : ℕ) : denominator R D ≠ 0 :=
  det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp Fin.val_injective)

theorem smul_eval_one_mem {D : ℕ} {p : I → R[X]} (hp : ∀ i, (p i).natDegree ≤ D) {U : Submodule R (I → R)}
    {y : R} (h : ∀ z, (fun i => (p i).eval (y * z)) ∈ U) :
    (denominator R D * y ^ D) • (fun i => (p i).eval 1) ∈ U := by
  have expand (i z) : (p i).eval z = ∑ k : Fin (D + 1), (p i).coeff k * z ^ k.val := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hp i)), Finset.sum_range]
  let W := vandermonde fun i : Fin (D + 1) => (i : R)
  let c : Matrix (Fin (D + 1)) I R := of fun k i => y ^ k.val * (p i).coeff k
  have value (z) : (W * c) z ∈ U := by
    convert h z using 2 with i
    rw [expand, mul_apply]
    exact Finset.sum_congr rfl fun k _ => by simp only [W, c, vandermonde_apply, of_apply]; ring
  have coefficient (k) : (W.adjugate * (W * c)) k ∈ U := by
    rw [mul_apply_eq_vecMul, vecMul_eq_sum]
    exact sum_mem fun z _ => U.smul_mem _ (value z)
  rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at coefficient
  convert U.sum_mem (t := .univ) fun k _ => U.smul_mem (y ^ (D - Fin.val k)) (coefficient k) using 1
  ext i
  simp only [Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul, expand, Finset.mul_sum, c, of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_sub_mul_pow y k.is_le, denominator]
  ring

theorem natDegree_mul_apply_le [Fintype J] {A : Matrix I J R[X]} {B : Matrix J V R[X]} {a b : ℕ}
    (hA : ∀ i j, (A i j).natDegree ≤ a) (hB : ∀ i j, (B i j).natDegree ≤ b) (i j) :
    ((A * B) i j).natDegree ≤ a + b :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_mul_le_of_le (hA _ _) (hB _ _)

theorem natDegree_tensor_le {A : Fin t → Fin δ → Matrix I J R[X]} (h : ∀ b a i j, (A b a i j).natDegree ≤ k) (s) :
    (tensor A s).natDegree ≤ k * δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum fun a _ => h b a _ _).trans (by simp [mul_comm])

theorem exists_curve {H : Submonoid (E → Mat (g + g) R)} {y : R}
    (hH : ∀ (v : E → Fin (g + g) → R) (a : E → R), (fun e => symplecticTransvection (v e) (y * a e)) ∈ H)
    (v : E → Fin k → Fin (g + g) → R) (a : E → Fin k → R) :
    ∃ p : E → Mat (g + g) R[X], (∀ e i j, (p e i j).natDegree ≤ k) ∧
      (∀ z, (fun e => (p e).map (evalRingHom (y * z))) ∈ H) ∧
      ∀ e, (p e).map (evalRingHom 1) = (List.ofFn fun x => symplecticTransvection (v e x) (a e x)).prod := by
  induction k with
  | zero => exact ⟨1, by simp [one_apply, apply_ite], fun _ => by simpa [Pi.one_def] using H.one_mem, by simp⟩
  | succ k ih =>
    obtain ⟨p, degree, mem, value⟩ := ih (v · ·.succ) (a · ·.succ)
    let q (e) : Mat (g + g) R[X] := of fun i j =>
      C (a e 0 * (vecMulVec (v e 0) (v e 0) * riemannForm R g) i j) * X + C ((1 : Mat _ R) i j)
    have line (e z) : (q e).map (evalRingHom z) = symplecticTransvection (v e 0) (z * a e 0) := by
      ext
      simp [q, symplecticTransvection]
      ring
    refine ⟨fun e => q e * p e, fun e => add_comm 1 k ▸ natDegree_mul_apply_le (fun _ _ => natDegree_linear_le)
      (degree e), fun z => ?_, fun e => ?_⟩
    · simp only [Matrix.map_mul, line, mul_assoc]
      exact H.mul_mem (hH _ _) (mem z)
    · rw [Matrix.map_mul, line, value, one_mul, List.ofFn_succ, List.prod_cons]

def width (g : ℕ) : ℕ := (transvectionsGenerate g).choose

theorem smul_tensor_mem [IsLocalRing R] {H : Submonoid (E → Mat (g + g) R)} {y : R}
    (hH : ∀ (v : E → Fin (g + g) → R) (a : E → R), (fun e => symplecticTransvection (v e) (y * a e)) ∈ H)
    {e : Fin δ → E} {A B : Fin t → Fin δ → Mat (g + g) R} {U : Submodule R _}
    (hU : ∀ h ∈ H, tensor (fun b a => fromRows (h (e a) * A b a) (B b a)) ∈ U) {u : E → Mat (g + g) R}
    (hu : ∀ x, HasMultiplier (u x) 1) : (denominator R (width g * δ) * y ^ (width g * δ)) •
      tensor (fun b a => fromRows (u (e a) * A b a) (B b a)) ∈ U := by
  choose v a product using fun x => (transvectionsGenerate g).choose_spec R _ (hu x)
  obtain ⟨p, degree, mem, value⟩ := exists_curve hH v a
  let q (b a) : Matrix _ (Fin (g + g)) R[X] := fromRows (p (e a) * (A b a).map C) ((B b a).map C)
  have values (z) : (fun s => (tensor q s).eval z) =
      tensor fun b a => fromRows ((p (e a)).map (evalRingHom z) * A b a) (B b a) := by
    have constant (N : Mat (g + g) R) : (N.map C).map (evalRingHom z) = N := by ext; simp
    refine funext fun s => (map_tensor (evalRingHom z) q s).trans ?_
    simp only [q, fromRows_map, Matrix.map_mul, constant]
  have entry (b a i j) : (q b a i j).natDegree ≤ width g := by
    obtain i | i := i
    · exact natDegree_mul_apply_le (B := (A b a).map C) (degree (e a)) (fun _ _ => (natDegree_C _).le) i j
    · simp [q]
  have := smul_eval_one_mem (natDegree_tensor_le entry) fun z => (values (y * z)).symm ▸ hU _ (mem z)
  simpa only [values, value, ← product] using this

theorem mem_of_forall_toZModPow [Finite I] {U : Submodule ℤ_[l] (I → ℤ_[l])} {v : I → ℤ_[l]}
    (h : ∀ N, ∃ w ∈ U, ∀ i, toZModPow N (w i) = toZModPow N (v i)) : v ∈ U := by
  have := Fintype.ofFinite I
  refine (U.isCompact_of_fg (IsNoetherian.noetherian U)).isClosed.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_pow_neg_lt l hε
  obtain ⟨w, mem, near⟩ := h N
  refine ⟨w, mem, (dist_pi_lt_iff hε).2 fun i => lt_of_le_of_lt ?_ hN⟩
  rw [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.sub_mem_ker_iff, near]

variable {Γ : Type} [Group Γ] (γ : Γ →* V → GL (Fin (g + g)) ℤ_[l]) (ρ : Γ →* E → Mat (g + g) ℤ_[l])

def limits : Submonoid (E → Mat (g + g) ℤ_[l]) where
  carrier := {h | ∀ N, ∃ σ, (∀ i, (γ σ i).val.map (toZModPow N) = 1) ∧
    ∀ e, (ρ σ e).map (toZModPow N) = (h e).map (toZModPow N)}
  one_mem' _ := ⟨1, by simp⟩
  mul_mem' h h' N := by
    obtain ⟨σ, k₁, k₂⟩ := h N
    obtain ⟨σ', k₃, k₄⟩ := h' N
    exact ⟨σ * σ', by simp [k₁, k₂, k₃, k₄]⟩

theorem smul_tensor_mem_of_limits {y : ℤ_[l]} (independent : ∀ (v : E → Fin (g + g) → ℤ_[l]) (a : E → ℤ_[l]),
      (fun e => symplecticTransvection (v e) (y * a e)) ∈ limits γ ρ)
    (source target : E → V) (L : E → Mat (g + g) ℤ_[l]) {e : Fin δ → E} {φ : Fin t → Fin δ → Mat (g + g) ℤ_[l]}
    {U : Submodule ℤ_[l] _} (hU : ∀ σ, tensor (fun b a =>
      fromRows (ρ σ (e a) * L (e a)) (γ σ (target (e a))).val * φ b a * (γ σ (source (e a))).val⁻¹) ∈ U)
    (σ : Γ) (commute : ∀ i b a, Commute (γ σ i).val (φ b a))
    (weil : ∀ x, HasMultiplier (ρ σ x * L x * (γ σ (source x)).val⁻¹) 1) {u : E → Mat (g + g) ℤ_[l]}
    (hu : ∀ x, HasMultiplier (u x) 1) : (denominator ℤ_[l] (width g * δ) * y ^ (width g * δ)) • tensor (fun b a =>
      fromRows (u (e a) * φ b a) ((γ σ (target (e a))).val * φ b a * (γ σ (source (e a))).val⁻¹)) ∈ U := by
  let v (x) := ρ σ x * L x * (γ σ (source x)).val⁻¹
  have := smul_tensor_mem independent (e := e) (U := U) (A := fun b a => v (e a) * φ b a)
    (B := fun b a => (γ σ (target (e a))).val * φ b a * (γ σ (source (e a))).val⁻¹) (u := fun x => u x * (v x)⁻¹)
    (fun h hh => mem_of_forall_toZModPow fun N => ?_) fun x => by simpa using (hu x).mul ((weil x).inv (mul_one 1))
  · have unit (x) : IsUnit (v x).det := (isUnit_iff_isUnit_det _).1 ((weil x).isUnit isUnit_one)
    simpa only [Matrix.mul_assoc (u _), nonsing_inv_mul_cancel_left _ _ (unit _)] using this
  obtain ⟨σ', trivial, near⟩ := hh N
  have inverse (i) : (γ σ' i)⁻¹.val.map (toZModPow N) = 1 := by
    have := congrArg (toZModPow N).mapMatrix (γ σ' i).mul_inv
    rwa [map_mul, map_one, RingHom.mapMatrix_apply, trivial, one_mul] at this
  refine ⟨_, hU (σ' * σ), fun s => ?_⟩
  simp only [v, ← coe_units_inv, Matrix.mul_assoc, (commute _ _ _).units_inv_left.eq]
  simp only [map_tensor, fromRows_mul, fromRows_map, map_mul, Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul,
    Matrix.map_mul, trivial, inverse, near, one_mul, mul_one, Matrix.mul_assoc]

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
