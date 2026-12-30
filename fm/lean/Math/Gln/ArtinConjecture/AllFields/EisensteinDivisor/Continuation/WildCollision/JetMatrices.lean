import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Parameters
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open Matrix IsLocalRing FlagBlowupChart
variable {Λ U ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype ι] [Fintype κ] {S : Eis Λ U} {h : ℕ} {y : Fin h → Λ} {Z : Set U} {σ : U}
  {C C' : Matrix (Fin 2) (Fin 2) Λ}
local notation "z" => residue Λ

variable (S) in
def Free (x : ι → Λ) : Prop := ∀ c : ι → ResidueField Λ, (∀ a, ∑ i, c i * z (S.der a (x i)) = 0) → ∀ i, c i = 0

theorem der_mem {x : ι → Λ} (m : ∀ i, z (x i) = 0) {a} (d : ∀ i, z (S.der a (x i)) = 0) {f} (hf : f ∈ ideal x) : z (S.der a f) = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  simp [m, d]

theorem Free.of_mem {x : ι → Λ} {x' : κ → Λ} (H : Free S x) (hp : (S.p : ResidueField Λ) = 0) (m : ∀ i, z (x' i) = 0)
    (card : Fintype.card κ = Fintype.card ι) (le : ∀ K : Ideal Λ, (S.p : Λ) ∈ K → (∀ i, x' i ∈ K) → ∀ i, x i ∈ K) : Free S x' := by
  let d (x : Λ) (a : U) := z (S.der a x)
  have e {ι : Type} [Fintype ι] (x : ι → Λ) : Free S x ↔ LinearIndependent (ResidueField Λ) (d ∘ x) := by
    simp [Free, Fintype.linearIndependent_iff, funext_iff, d]
  rw [e, linearIndependent_iff_card_le_finrank_span] at H ⊢
  have := FiniteDimensional.span_of_finite (ResidueField Λ) (Set.finite_range (d ∘ x'))
  refine (card.trans_le H).trans (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)))
  obtain ⟨a, f, hf, e⟩ := Ideal.mem_span_insert.1
    (le (.span (insert (S.p : Λ) (Set.range x'))) (Ideal.subset_span (.inl rfl)) (fun i => Ideal.subset_span (.inr ⟨i, rfl⟩)) i)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨z ∘ c, funext fun _ => by simp [d, e, m, hp]⟩

theorem der_sq (a) {f} (hf : f ∈ maximalIdeal Λ ^ 2) : z (S.der a f) = 0 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) fun x y hx hy => by simp only [map_add, hx, hy, add_zero]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, (residue_eq_zero_iff _).2 hx, (residue_eq_zero_iff _).2 hy, zero_mul, add_zero]

attribute [-simp] residue_eq_zero_iff

variable (S y Z σ) in
structure Shape : Prop where
  smooth : IsCoord ![(S.p : Λ)]
  mem : ∀ i, z (y i) = 0
  free : Free S y
  tan : ∀ τ ∈ Z, ∀ i, z (S.der τ (y i)) = 0
  sigma : ∃ (c : Λˣ) (e : Λ), S.L' = c * S.dL σ + S.p * e
  two : z (S.der σ (S.dL σ)) = 0
  indep : ∃ (a : U) (τ : Fin 3 → U), (∀ i, τ i ∈ Z) ∧ (of fun i l => z (S.der (τ i) (![S.dL σ, S.dL a, S.der σ (S.dL σ)] l))).det ≠ 0

variable (S C C') in
structure Two : Prop where
  det₂ : Associated C.det S.L
  det₁ : Associated (C + S.q • C').det S.L₁
  mem : ∀ i j, z (C i j) = 0

theorem Two.exists_L (T : Two S C C') : ∃ v : Λˣ, S.L = (C 0 0 * C 1 1 - C 0 1 * C 1 0) * v := T.det₂.imp fun _ e => by rw [← e, det_fin_two]
theorem Two.map_L_eq_zero_and_map_dL_eq_zero (T : Two S C C') : z S.L = 0 ∧ ∀ a, z (S.dL a) = 0 := by
  obtain ⟨v, e⟩ := T.exists_L; simp [Eis.dL, e, T.mem]

namespace Shape
variable (H : Shape S y Z σ)
include H

theorem p_eq : (S.p : ResidueField Λ) = 0 := map_natCast z _ ▸ (residue_eq_zero_iff _).2 (H.smooth.2.1 0)

theorem not_dvd : ¬ (S.p : Λ) ∣ S.L := fun ⟨c, e⟩ =>
  let ⟨a, τ, _, d⟩ := H.indep; d (det_eq_zero_of_column_eq_zero 0 fun i => by simp [Eis.dL, e, H.p_eq])

theorem prime : Prime (S.p : Λ) :=
  (Ideal.span_singleton_prime fun e => H.smooth.2.2 1 (by simp [e]) 0 isUnit_one).1 (by simpa [ideal] using H.smooth.isFrame.prime)

variable (T : Two S C C')
include T

theorem L'_mem : z S.L' = 0 := by obtain ⟨c, _, e⟩ := H.sigma; simp [e, T.map_L_eq_zero_and_map_dL_eq_zero, H.p_eq]

theorem exists_mul (F : Free S ![C 0 0, C 1 0, C 0 1, C 1 1, S.der σ (S.dL σ)]) : ∃ u : Λˣ, ∀ (R : Type) [CommRing R] (g : Λ →+* R),
    (S.p : R) = 0 → (∀ i j, g (C i j) = 0) → (∀ i j, g (C' i j) = g u * g (S.der σ (C i j))) ∧ (g C'.det = 0 ↔ g (S.der σ (S.dL σ)) = 0) := by
  obtain ⟨reg, pm, sm⟩ := H.smooth
  have : IsDomain Λ := RegularLocalRings.isDomain Λ
  have co : IsCoord ![C 0 0, C 1 0, C 0 1, C 1 1, (S.p : Λ)] := by
    refine ⟨reg, by simp only [← residue_eq_zero_iff]; simp [Fin.forall_fin_succ, T.mem, H.p_eq], fun c m => ?_⟩
    have k := F ![z (c 0), z (c 1), z (c 2), z (c 3), 0] fun a => by simpa [Fin.sum_univ_five, T.mem, H.p_eq] using der_sq (S := S) a m
    have k (i : Fin 4) : c i.castSucc ∈ maximalIdeal Λ := (residue_eq_zero_iff _).1 (by have := k i.castSucc; fin_cases i <;> exact this)
    refine Fin.lastCases (sm (fun _ => c 4) ?_ 0) k
    rw [Fin.sum_univ_castSucc, Ideal.add_mem_iff_right] at m
    · simpa using m
    · exact sum_mem fun i _ => pow_two (maximalIdeal Λ) ▸ Ideal.mul_mem_mul (k i) ((residue_eq_zero_iff _).1 (by fin_cases i <;> exact T.mem _ _))
  obtain ⟨v, e⟩ := T.exists_L
  obtain ⟨u, e₁⟩ := T.det₁.symm
  obtain ⟨c, f, e'⟩ := H.sigma
  obtain ⟨k, hq⟩ := S.pow
  simp only [det_fin_two, Eis.L₁, Matrix.add_apply, Matrix.smul_apply] at e₁
  have a : (u - v⁻¹.1) * S.L = S.q * (C 0 0 * C' 1 1 + C 1 1 * C' 0 0 - C 0 1 * C' 1 0 - C 1 0 * C' 0 1 + S.q * C'.det - u * S.L') := by
    rw [det_fin_two]; linear_combination e₁ - v⁻¹.1 * e - (C 0 0 * C 1 1 - C 0 1 * C 1 0) * v.inv_mul
  rw [hq, Nat.cast_pow] at a
  obtain ⟨w, hw⟩ := H.prime.pow_dvd_of_dvd_mul_right _ H.not_dvd ⟨_, a⟩
  rw [hw, mul_assoc] at a
  replace a := mul_left_cancel₀ (pow_ne_zero _ H.prime.ne_zero) a
  simp only [e', Eis.dL, e, Derivation.leibniz, map_sub, smul_eq_mul] at a
  let X (i j : Fin 2) := C' i j - u * c * v * S.der σ (C i j)
  let w' := w * v + u * c * S.der σ v
  have rel := frame_rel co.isFrame ![X 1 1 - w' * C 1 1, w' * C 0 1 - X 0 1, -X 1 0, X 0 0, S.p ^ k * C'.det - u * f] (by
    simp [Fin.sum_univ_five, X, w']; linear_combination -a)
  refine ⟨u * c * v, fun R _ g hp m => ?_⟩
  have r (i) := map_zero_of_mem g (by simp [Fin.forall_fin_succ, m, hp]) (rel i)
  have r : ∀ i j, g (X i j) = 0 := by simp [Fin.forall_fin_succ, m] at r ⊢; tauto
  have r (i) (j) : g (C' i j) = g (u * c * v).1 * g (S.der σ (C i j)) := by simpa [X, sub_eq_zero] using r i j
  generalize u * c * v = t at r
  have two : IsUnit (2 : Λ) := (residue_ne_zero_iff_isUnit _).1 fun e => by
    have := ((Nat.coprime_primes S.prime Nat.prime_two).2 S.odd).cast (R := ResidueField Λ)
    rw [map_ofNat] at e; simp [H.p_eq, e] at this
  have : g (2 * v) * g C'.det = g (t ^ 2) * g (S.der σ (S.dL σ)) := by simp [det_fin_two, r, Eis.dL, e, m, map_ofNat]; ring
  exact ⟨r, by rw [← ((two.mul v.isUnit).map g).mul_right_eq_zero, this, ((t.isUnit.pow 2).map g).mul_right_eq_zero]⟩

variable (col : ∀ i, C i 0 ∈ ideal y)
include col

omit T in
theorem tan_col {τ} (m : τ ∈ Z) (i) : z (S.der τ (C i 0)) = 0 := der_mem H.mem (H.tan τ m) (col i)

theorem minors : ∃ (a : U) (τ : Fin 3 → U), (∀ i, τ i ∈ Z) ∧ (of fun i l => z (S.der (![σ, a] i) (C l 0))).det ≠ 0 ∧
    (of fun i l => z (S.der (τ i) (![C 0 1, C 1 1, S.der σ (S.dL σ)] l))).det ≠ 0 := by
  obtain ⟨a, τ, m, d⟩ := H.indep
  obtain ⟨v, e⟩ := T.exists_L
  refine ⟨a, τ, m, mul_ne_zero_iff.1 (right_ne_zero_of_mul (a := z v ^ 2) (Eq.trans_ne ?_ d))⟩
  generalize S.der σ (S.dL σ) = Q
  simp [det_fin_two, det_fin_three, Eis.dL, e, T.mem, H.tan_col col (m _)]; ring

theorem three {a b c} (e : ∀ τ ∈ Z, a * z (S.der τ (C 0 1)) + b * z (S.der τ (C 1 1)) + c * z (S.der τ (S.der σ (S.dL σ))) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨_, τ, m, -, d⟩ := H.minors T col
  simpa using eq_zero_of_mulVec_eq_zero (v := ![a, b, c]) d (funext fun i => by
    simpa [mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using e _ (m i))

theorem five : Free S ![C 0 0, C 1 0, C 0 1, C 1 1, S.der σ (S.dL σ)] := fun c e => by
  have k := H.three T col (a := c 2) (b := c 3) (c := c 4) fun τ m => by simpa [Fin.sum_univ_five, H.tan_col col m] using e τ
  obtain ⟨a, _, -, d, -⟩ := H.minors T col
  have := eq_zero_of_mulVec_eq_zero (v := ![c 0, c 1]) d (funext fun i => by
    simpa [mulVec, dotProduct, Fin.sum_univ_five, mul_comm, k] using e (![σ, a] i))
  simpa [Fin.forall_fin_succ, k] using this

theorem exists_unit : ∃ i, z (C' i 0) ≠ 0 := by
  obtain ⟨u, e⟩ := H.exists_mul T (H.five T col)
  obtain ⟨a, _, -, d, -⟩ := H.minors T col
  by_contra! c
  exact d (det_eq_zero_of_row_eq_zero 0 fun i => (u.isUnit.map z).mul_right_eq_zero.1 (((e _ z H.p_eq T.mem).1 i 0).symm.trans (c i)))

theorem coord : IsCoord (Sum.elim y ![(S.p : Λ), C 0 1, C 1 1, C'.det]) := by
  obtain ⟨u, hu⟩ := H.exists_mul T (H.five T col)
  have ω := (hu _ z H.p_eq T.mem).2.2 H.two
  have F : Free S (Sum.elim y ![C 0 1, C 1 1, S.der σ (S.dL σ)]) := fun c e => by
    have k := H.three T col (a := c (.inr 0)) (b := c (.inr 1)) (c := c (.inr 2)) fun τ m => by simpa [Fin.sum_univ_three, H.tan τ m] using e τ
    simpa [Fin.forall_fin_succ, k] using H.free (c ∘ .inl) fun a => by simpa [Fin.sum_univ_three, k] using e a
  have mem : ∀ i, z (Sum.elim y ![C 0 1, C 1 1, C'.det] i) = 0 := by simp [Fin.forall_fin_succ, H.mem, T.mem, ω]
  replace F := F.of_mem H.p_eq mem rfl fun K hp m => by
    simp [Fin.forall_fin_succ] at m ⊢
    refine ⟨m.1, m.2.1, m.2.2.1, ?_⟩
    have := hu _ (Ideal.Quotient.mk K) (Ideal.Quotient.eq_zero_iff_mem.2 hp)
    simp only [Ideal.Quotient.eq_zero_iff_mem] at this
    exact (this (by simp [Fin.forall_fin_two, m, ideal_le.2 m.1 (col _)])).2.1 m.2.2.2
  generalize ![C 0 1, C 1 1, C'.det] = x at F mem
  have mx (i) : z (x i) = 0 := mem (.inr i)
  obtain ⟨reg, pm, sm⟩ := H.smooth
  refine ⟨reg, by simp only [← residue_eq_zero_iff]; exact Sum.rec H.mem (Fin.cases (by simpa using H.p_eq) mx), fun c m => ?_⟩
  replace m : c (.inr 0) * S.p + ∑ i, c (i.map id Fin.succ) * Sum.elim y x i ∈ maximalIdeal Λ ^ 2 := by
    rwa [Fintype.sum_sum_type, Fin.sum_univ_succ, add_left_comm, ← Fintype.sum_sumElim, Fintype.sum_congr _ (fun i => c (i.map id Fin.succ) * Sum.elim y x i)
      (by rintro (i | i) <;> rfl)] at m
  have k := F (fun i => z (c (i.map id Fin.succ))) fun a => by simpa [H.mem, mx, H.p_eq] using der_sq (S := S) a m
  simp only [residue_eq_zero_iff] at k mem
  rw [Ideal.add_mem_iff_left _ (sum_mem fun i _ => pow_two (maximalIdeal Λ) ▸ Ideal.mul_mem_mul (k i) (mem i))] at m
  exact Sum.rec (fun i => k (.inl i)) (Fin.cases (sm (fun _ => c (.inr 0)) (by simpa using m) 0) fun i => k (.inr i))

theorem exists_gen : ∃ a, ideal S.dL ≤ S.J ⊔ Ideal.span (S.dL '' insert a Z) := by
  obtain ⟨a, τ, m, d, d'⟩ := H.minors T col
  obtain ⟨v, e⟩ := T.exists_L
  obtain ⟨i, j, d'⟩ : ∃ i j, z (S.der (τ i) (C 0 1)) * z (S.der (τ j) (C 1 1)) - z (S.der (τ j) (C 0 1)) * z (S.der (τ i) (C 1 1)) ≠ 0 := by
    generalize S.der σ (S.dL σ) = Q at d'
    by_contra! c
    apply d'; simp [det_fin_three]
    linear_combination z (S.der (τ 2) Q) * c 0 1 + z (S.der (τ 0) Q) * c 1 2 + z (S.der (τ 1) Q) * c 2 0
  use a
  set K := S.J ⊔ Ideal.span (S.dL '' insert a Z)
  let r (b : U) : Fin 4 → Λ := ![v * S.der b (C 0 0), -v * S.der b (C 1 0), -S.der b (C 0 1 * v), S.der b (C 1 1 * v)]
  let x := Ideal.Quotient.mk K ∘ ![C 1 1, C 0 1, C 1 0, C 0 0]
  have hr (b) : S.dL b ∈ K ↔ Ideal.Quotient.mk K ∘ r b ⬝ᵥ x = 0 := by
    rw [← RingHom.map_dotProduct, Ideal.Quotient.eq_zero_iff_mem]
    refine iff_of_eq (congrArg (· ∈ K) ?_)
    simp [Eis.dL, e, r]; ring
  let M := of fun l => r (![σ, a, τ i, τ j] l)
  have u : IsUnit M := by
    rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit]
    refine Eq.trans_ne ?_ (mul_ne_zero (pow_ne_zero 4 (v.isUnit.map z).ne_zero) (mul_ne_zero d d'))
    rw [det_succ_column_zero]
    simp [Fin.sum_univ_four, det_fin_three, det_fin_two, Fin.succAbove, M, r, T.mem, H.tan_col col (m _)]; ring
  have k {b} (h : b ∈ insert a Z) : S.dL b ∈ K := Ideal.mem_sup_right (Ideal.subset_span ⟨b, h, rfl⟩)
  have kσ : S.dL σ ∈ K := by
    obtain ⟨c, f, e'⟩ := H.sigma
    obtain ⟨hp, -, hL⟩ := ConeAux.J_le.1 (le_sup_left : S.J ≤ K)
    rwa [e', K.add_mem_iff_left (K.mul_mem_right _ hp), K.unit_mul_mem_iff_mem c.isUnit] at hL
  have : x = 0 := mulVec_injective_of_isUnit (u.map (Ideal.Quotient.mk K).mapMatrix) (by
    rw [mulVec_zero]
    refine funext fun l => (hr (![σ, a, τ i, τ j] l)).1 ?_
    fin_cases l; exacts [kσ, k (.inl rfl), k (.inr (m i)), k (.inr (m j))])
  exact ideal_le.2 fun b => (hr b).2 (by rw [this, dotProduct_zero])

end Shape
end ArtinAllFields.EisensteinContinuation₃.WildCollision
