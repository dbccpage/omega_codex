import Gln.AnabelianGeometry.CoveringTowers.Traces.Average
import Gln.AnabelianGeometry.CoveringTowers.Traces.Stabilizer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Traces

theorem exists_mul_eq_of_idempotent {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι K} (hP : P * P = P) :
    ∃ (m : ℕ) (A : Matrix ι (Fin m) K) (B : Matrix (Fin m) ι K), A * B = P ∧ B * A = 1 := by
  let b := Module.finBasis K (LinearMap.range P.toLin')
  refine ⟨_, (LinearMap.range P.toLin').subtype.toMatrix b (Pi.basisFun K ι),
    P.toLin'.rangeRestrict.toMatrix (Pi.basisFun K ι) b, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp]
    exact LinearMap.toMatrix'_toLin' P
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    refine LinearMap.ext fun ⟨_, v, hv⟩ => Subtype.ext ?_
    simp [← hv, hP]

variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] {N N' U U₀ : Subgroup E} {t : E → PadicAlgCl p}
  {χ : U →* PadicAlgCl p}

theorem eigenspaceTrace_eq_average (t : E → PadicAlgCl p) (N : Subgroup E) (χ : U →* PadicAlgCl p)
    (e : E) : eigenspaceTrace t N χ e =
      average (PadicAlgCl p) (N.subgroupOf U) fun u => χ u⁻¹ * t (u * e) := rfl

structure IsClassFunction (N : Subgroup E) (t : E → PadicAlgCl p) : Prop where
  periodic : Periodic N t
  comm : ∀ a b, t (a * b) = t (b * a)

namespace IsClassFunction

variable (ht : IsClassFunction N t)
include ht

theorem conj (a e : E) : t (a * e * a⁻¹) = t e := by rw [ht.comm, inv_mul_cancel_left]

theorem periodic_mul (U : Subgroup E) (e : E) : Periodic (N.subgroupOf U) fun u => t (u * e) :=
  fun n hn x => by simpa [mul_assoc] using ht.periodic n hn (x * e)

variable [N.Normal] (hχ : N.subgroupOf U ≤ χ.ker)
include hχ

theorem periodic_summand (e : E) : Periodic (N.subgroupOf U) fun u => χ u⁻¹ * t (u * e) :=
  (periodic_of_le_ker hχ).inv.mul (ht.periodic_mul U e)

variable [(N.subgroupOf U).FiniteIndex]

theorem eigenspaceTrace_mul_left (x : U) (e : E) :
    eigenspaceTrace t N χ (x * e) = χ x * eigenspaceTrace t N χ e := by
  rw [eigenspaceTrace_eq_average, ← average_mul_right (ht.periodic_summand hχ _) x⁻¹,
    eigenspaceTrace_eq_average, mul_average]
  simp [mul_assoc]

theorem eigenspaceTrace_mul_right (x : U) (e : E) :
    eigenspaceTrace t N χ (e * x) = χ x * eigenspaceTrace t N χ e := by
  rw [eigenspaceTrace_eq_average, ← average_mul_left (ht.periodic_summand hχ _) x⁻¹,
    eigenspaceTrace_eq_average, mul_average]
  congr 1 with u
  rw [← ht.conj (x : E)⁻¹ (u * e)]
  simp [mul_assoc, mul_left_comm (χ x)]

theorem eigenspaceTrace_conj [(N.subgroupOf U₀).FiniteIndex] {χ₀ : U₀ →* PadicAlgCl p}
    (hχ₀ : N.subgroupOf U₀ ≤ χ₀.ker) (a : E) (ha : ∀ x, x ∈ U ↔ a * x * a⁻¹ ∈ U₀)
    (h : ∀ x : U, χ₀ ⟨a * x * a⁻¹, (ha x).1 x.2⟩ = χ x) (e : E) :
    eigenspaceTrace t N χ₀ (a * e * a⁻¹) = eigenspaceTrace t N χ e := by
  let φ : U →* U₀ := .mk' (fun x => ⟨a * x * a⁻¹, (ha x).1 x.2⟩) fun _ _ => Subtype.ext (by simp)
  have hφ : Function.Surjective φ := fun x =>
    ⟨⟨a⁻¹ * x * a, by simp [ha, mul_assoc]⟩, Subtype.ext (by simp [φ, mul_assoc])⟩
  have key (u : U) : χ₀ (φ u)⁻¹ * t (φ u * (a * e * a⁻¹)) = χ u⁻¹ * t (u * e) := by
    rw [← map_inv φ, ← ht.conj a (u * e)]
    exact congrArg₂ _ (h _) (by simp [φ])
  rw [eigenspaceTrace_eq_average,
    ← average_comp (N := N.subgroupOf U) φ hφ _ (ht.periodic_summand hχ₀ _)]
  · simp only [key, eigenspaceTrace_eq_average]
  · simpa only [key] using ht.periodic_summand hχ e

theorem eigenspaceTrace_invariants [N'.Normal] [(N'.subgroupOf U).FiniteIndex]
    [(N.subgroupOf N').FiniteIndex] (h : N ≤ N') (hU : N' ≤ U) (hχ' : N'.subgroupOf U ≤ χ.ker)
    (ht' : IsClassFunction N' (eigenspaceTrace t N (1 : N' →* PadicAlgCl p))) (e : E) :
    eigenspaceTrace (eigenspaceTrace t N (1 : N' →* PadicAlgCl p)) N' χ e = eigenspaceTrace t N χ e := by
  have hf := ht'.periodic_summand hχ' e
  rw [eigenspaceTrace_eq_average,
    ← average_comp (N := N.subgroupOf U) (.id U) Function.surjective_id (fun n hn => hf n (h hn)) hf]
  simp only [MonoidHom.id_apply, eigenspaceTrace_eq_average t N 1, mul_average]
  rw [average_comm, ← average_const (K := PadicAlgCl p) (N := N.subgroupOf N') (eigenspaceTrace t N χ e)]
  congr 1 with n
  have hn : χ ⟨n, hU n.2⟩ = 1 := hχ' (x := ⟨n, hU n.2⟩) n.2
  rw [eigenspaceTrace_eq_average, ← average_mul_left (ht.periodic_summand hχ e) ⟨n, hU n.2⟩]
  simp [hn, mul_assoc]

theorem eigenspaceTrace_one (hU : N ≤ U) (hχ₁ : χ ≠ 1) {c : PadicAlgCl p}
    (h : ∀ x ∈ U, x ∉ N → t x = c) : N.relIndex U * eigenspaceTrace t N χ 1 = t 1 - c := by
  have : (N.subgroupOf N).FiniteIndex := by rw [Subgroup.subgroupOf_self]; infer_instance
  have key := average_comp_inclusion (K := PadicAlgCl p) le_rfl hU
    (f := fun u => χ u⁻¹ * (t (u * 1) - c))
    ((periodic_of_le_ker hχ).inv.mul fun n hn x => congrArg (· - c) (ht.periodic_mul U 1 n hn x))
    fun x hx => by simp [h x x.2 hx]
  have h₁ (x : N) : χ (Subgroup.inclusion hU x)⁻¹ * (t (Subgroup.inclusion hU x * 1) - c) = t 1 - c := by
    rw [hχ (inv_mem (x := Subgroup.inclusion hU x) x.2), one_mul]
    exact congrArg (· - c) (ht.periodic x x.2 1)
  simp only [h₁, average_const] at key
  rw [key]
  simp only [mul_sub, average_sub, ← average_mul, average_character hχ, ite_eq_right hχ₁, zero_mul, sub_zero]
  rfl

omit hχ [(N.subgroupOf U).FiniteIndex] in
theorem eigenspaceTrace_comp_inclusion [(N.subgroupOf U₀).FiniteIndex] (hU : N ≤ U) (h : U ≤ U₀)
    {χ : U₀ →* PadicAlgCl p} (hχ : N.subgroupOf U₀ ≤ χ.ker) {ι : Type*} {s : Finset ι}
    {ψ : ι → U₀ →* PadicAlgCl p} (hs : s.card = U.relIndex U₀)
    (hψ : ∀ i, U.subgroupOf U₀ ≤ (ψ i).ker) (h₀ : ∀ x : U₀, x.1 ∉ U → ∑ i ∈ s, ψ i x = 0) (e : E) :
    eigenspaceTrace t N (χ.comp (Subgroup.inclusion h)) e = ∑ i ∈ s, eigenspaceTrace t N (χ * ψ i) e := by
  have hi := mul_ne_zero_iff.1 ((Subgroup.relIndex_mul_relIndex N U U₀ hU h).trans_ne
    (Subgroup.FiniteIndex.index_ne_zero (H := N.subgroupOf U₀)))
  have : (N.subgroupOf U).FiniteIndex := ⟨hi.1⟩
  have key := average_comp_inclusion (K := PadicAlgCl p) hU h
    (f := fun u => (∑ i ∈ s, ψ i u⁻¹) * (χ u⁻¹ * t (u * e)))
    (.mul (fun n hn x => Finset.sum_congr rfl fun i _ => by simp [show ψ i n = 1 from hψ i (hU hn)])
      (ht.periodic_summand hχ e)) fun x hx => by rw [h₀ x⁻¹ (by simpa using hx), zero_mul]
  have h₁ (i : ι) (x : U) : ψ i (Subgroup.inclusion h x)⁻¹ = 1 :=
    hψ i (inv_mem (x := Subgroup.inclusion h x) x.2)
  simp only [h₁, Finset.sum_const, hs, nsmul_one, ← mul_average] at key
  refine (mul_left_cancel₀ (Nat.cast_ne_zero.2 hi.2) key).trans ?_
  simp only [Finset.sum_mul, average_sum, eigenspaceTrace_eq_average, MonoidHom.mul_apply, mul_assoc,
    mul_left_comm (χ _)]

end IsClassFunction

variable [TopologicalSpace E] [(N.subgroupOf U).FiniteIndex]

theorem continuous_eigenspaceTrace [IsTopologicalGroup E] (ht : Continuous t) :
    Continuous (eigenspaceTrace t N χ) := by
  have := Fintype.ofFinite (U ⧸ N.subgroupOf U)
  unfold eigenspaceTrace
  simp only [finsum_eq_sum_of_fintype]
  fun_prop

theorem exists_eigenspace [N.Normal] (hχ : N.subgroupOf U ≤ χ.ker) {n : ℕ}
    (r : E →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)) (hr : ∀ x ∈ N, r x = 1) :
    ∃ (m : ℕ) (s : characterStabilizer χ →ₜ* Matrix (Fin m) (Fin m) (PadicAlgCl p)),
      (∀ x : U, s ⟨x, le_characterStabilizer χ x.2⟩ = χ x • 1) ∧
        ∀ e : characterStabilizer χ, eigenspaceTrace (fun e => (r e).trace) N χ e = (s e).trace := by
  obtain ⟨P, hP⟩ : ∃ P, P = average (PadicAlgCl p) (N.subgroupOf U) fun u => χ u⁻¹ • r u := ⟨_, rfl⟩
  have h₁ (x : U) : r x * P = χ x • P := by
    have hf : Periodic (N.subgroupOf U) fun u => χ u⁻¹ • r u := fun a ha u => by
      simp [hr a ha, show χ a = 1 from hχ ha]
    conv_lhs => rw [hP, ← average_mul_left hf x⁻¹, mul_average]
    rw [hP, smul_average]
    congr 1 with u : 1
    rw [mul_smul_comm, ← map_mul r]
    simp [smul_smul, mul_comm (χ x)]
  have h₂ (e : characterStabilizer χ) : P * (r e * P) = r e * P := by
    obtain ⟨he, heχ⟩ := mem_characterStabilizer_iff.1 (inv_mem e.2)
    have (u : U) : χ u⁻¹ • r u * (r e * P) = r e * P := by
      have := congrArg (r e * ·) (h₁ ⟨_, (he u).1 u.2⟩)
      simp only [heχ] at this
      simp only [← mul_assoc, ← map_mul r, mul_inv_cancel, one_mul, inv_inv] at this
      rw [smul_mul_assoc, ← mul_assoc, ← map_mul, this, mul_smul_comm, smul_smul, ← map_mul,
        inv_mul_cancel, map_one, one_smul]
    nth_rw 1 [hP]
    simp only [average_mul, this, average_const]
  obtain ⟨m, A, B, hAB, hBA⟩ := exists_mul_eq_of_idempotent (P := P) (by simpa using h₂ 1)
  refine ⟨m, ⟨⟨⟨fun e => B * r e * A, by simp [hBA]⟩, fun e e' => ?_⟩,
    (continuous_const.matrix_mul (r.continuous.comp continuous_subtype_val)).matrix_mul continuous_const⟩,
    fun x => ?_, fun e => ?_⟩
  · simpa [← hAB, Matrix.mul_assoc, hBA] using (congrArg (B * r e * · * A) (h₂ e')).symm
  · change B * r x * A = _
    simpa [← hAB, Matrix.mul_assoc, hBA] using congrArg (B * · * A) (h₁ x)
  · change _ = (B * r e * A).trace
    rw [Matrix.trace_mul_cycle, hAB, hP, average_mul, ← Matrix.traceLinearMap_apply _ (PadicAlgCl p),
      map_average, eigenspaceTrace_eq_average]
    simp

end Traces

end MainClauses.AnabelianReciprocity.Tower
