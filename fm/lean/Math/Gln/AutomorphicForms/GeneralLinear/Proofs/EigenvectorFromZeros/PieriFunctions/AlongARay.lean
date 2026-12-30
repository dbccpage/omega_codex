import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.PieriFunctions.Pairing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriAlongRay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {m : ℕ}

def PieriRayOperator (α : ℂ) (i : ℕ) (c : (Fin m → ℤ) → ℂ) : (Fin m → ℤ) → ℂ := fun t => ElementaryShiftOnSequences (i + 1) c t + α⁻¹ * ElementaryShiftOnSequences i c t

def Inv (α : ℂ) (p : (Fin m → ℤ) → ℂ) (c : (Fin m → ℤ) → ℂ) (s : (Fin (m + 1) → ℤ) → ℂ) (z : ℂ) : Prop :=
  (∃ J B, IsEventuallyGeometricInFirst α J B c s) ∧ HasFiniteSupportOnWeights c ∧ ∑' t, c t * p t = z

variable {α : ℂ} {a : Multiset ℂ} {p : (Fin m → ℤ) → ℂ}

theorem inv_step (ht : St_tail) (hα : α ≠ 0) (hP : Pieri a p) (i : ℕ) {c s z} (h : Inv α p c s z) :
    Inv α p (PieriRayOperator α i c) (ElementaryShiftOnSequences (i + 1) s) ((α⁻¹ ::ₘ a).esymm (i + 1) * z) := by
  obtain ⟨⟨J, B, r⟩, f, e⟩ := h
  have d : HasAntitoneSupport c := fun t h => (r.2 t h).1
  refine ⟨⟨_, _, ht m i α J B c s hα r⟩, ((hasFiniteSupportOnWeights_esymmOperator f (i + 1)).union (hasFiniteSupportOnWeights_esymmOperator f i)).subset fun t ht => ?_, ?_⟩
  · by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact ht (by simp [PieriRayOperator, hc.1, hc.2])
  · simp only [PieriRayOperator, add_mul, mul_assoc]
    rw [Summable.tsum_add (summable_mul_of_hasFiniteSupportOnWeights (hasFiniteSupportOnWeights_esymmOperator f _) p) ((summable_mul_of_hasFiniteSupportOnWeights (hasFiniteSupportOnWeights_esymmOperator f _) p).mul_left _), tsum_mul_left, pairing_esymmOperator_pieri hP f d, pairing_esymmOperator_pieri hP f d, e,
      esymm_cons]
    ring

theorem inv_iter (ht : St_tail) (hα : α ≠ 0) (hP : Pieri a p) (i : ℕ) {c s z} (h : Inv α p c s z) (r : ℕ) :
    Inv α p ((PieriRayOperator α i)^[r] c) ((ElementaryShiftOnSequences (i + 1))^[r] s) ((α⁻¹ ::ₘ a).esymm (i + 1) ^ r * z) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact inv_step ht hα hP i ih

theorem inv_fold (ht : St_tail) (hα : α ≠ 0) (hP : Pieri a p) {c s z} (h : Inv α p c s z) (n : Fin (m + 1) → ℕ) (L : List (Fin (m + 1))) :
    Inv α p (L.foldr (fun i G => (PieriRayOperator α i.val)^[n i] G) c) (L.foldr (fun i G => (ElementaryShiftOnSequences (i.val + 1))^[n i] G) s)
      ((L.map fun i => (α⁻¹ ::ₘ a).esymm (i.val + 1) ^ n i).prod * z) := by
  induction L with
  | nil => simpa using h
  | cons i L ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc]
    exact inv_iter ht hα hP i.val ih (n i)

theorem inv_base (α : ℂ) (h0 : p 0 = 1) : Inv α p d0 (firstCoordPowerSequence α) 1 := by
  refine ⟨⟨0, 0, fun l hl => ?_, fun t ht => ?_⟩, (Set.finite_singleton 0).subset fun t ht => ?_, ?_⟩
  · by_cases h : tl l = 0
    · have hz : ∀ j : Fin m, l j.succ = 0 := fun j => congrFun h j
      have c1 : 0 ≤ l ∧ ∀ i : Fin (m + 1), i.val ≠ 0 → l i = 0 :=
        ⟨fun i => by induction i using Fin.cases with
          | zero => exact hl
          | succ j => exact (hz j).ge, fun i => by induction i using Fin.cases with
          | zero => simp
          | succ j => exact fun _ => hz j⟩
      rw [firstCoordPowerSequence, if_pos c1, d0, if_pos h, Fin.sum_univ_succ]
      simp [hz]
    · rw [firstCoordPowerSequence, if_neg fun c => h (funext fun j => c.2 j.succ (by simp)), d0, if_neg h, mul_zero]
  · have : t = 0 := by by_contra h; exact ht (if_neg h)
    subst this
    exact ⟨fun _ _ _ => le_rfl, fun i => ⟨le_rfl, le_rfl⟩⟩
  · by_contra h; exact ht (if_neg h)
  · rw [tsum_eq_single 0 fun t ht => by simp [d0, ht]]
    simp [d0, h0]

theorem main : GodementJacquet.PieriRecursionHasSolution → St_tail → HeckePolynomialOnRaySequence := by
  intro hp ht m α P hα hP
  let β : Fin (m + 1) → ℂ := fun j => α⁻¹ * (j.val + 1)
  have ai : α⁻¹ ≠ 0 := inv_ne_zero hα
  have βi : Function.Injective β := fun i j e => Fin.ext (by simpa using mul_left_cancel₀ ai e)
  have β0 : ∀ j, β j ≠ 0 := fun j => mul_ne_zero ai (by exact_mod_cast Nat.succ_ne_zero j.val)
  let a : Multiset ℂ := Finset.univ.val.map fun j : Fin m => β j.succ
  have ea : Finset.univ.val.map β = α⁻¹ ::ₘ a := by
    simp [Fin.univ_succ, Multiset.map_map, a, β, Function.comp_def]
  obtain ⟨p, pP, p0⟩ := hp m a (by simp [a]) (Finset.prod_ne_zero_iff.2 fun j _ => β0 j.succ)
  have I := fun n : Fin (m + 1) →₀ ℕ => inv_fold ht hα pP (inv_base α p0) n (List.finRange (m + 1))
  set cn : (Fin (m + 1) →₀ ℕ) → (Fin m → ℤ) → ℂ := fun n => (List.finRange (m + 1)).foldr (fun i G => (PieriRayOperator α i.val)^[n i] G) d0 with hcn
  choose J B hR using fun n => (I n).1
  obtain ⟨J0, hJ⟩ := (P.support.image J).exists_le
  let C : (Fin m → ℤ) → ℂ := fun t => ∑ n ∈ P.support, P.coeff n * cn n t
  have hC : ∑' t, C t * p t ≠ 0 := by
    have : ∑' t, C t * p t = MvPolynomial.eval (fun i : Fin (m + 1) => (Finset.univ.val.map β).esymm (i.val + 1)) P := by
      simp only [C, Finset.sum_mul, mul_assoc]
      rw [Summable.tsum_finsetSum fun n _ => (summable_mul_of_hasFiniteSupportOnWeights (I n).2.1 p).mul_left _, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [tsum_mul_left, (I n).2.2, mul_one, ea, Fin.prod_univ_def]
    rw [this]; exact hP β βi
  obtain ⟨t0, h0⟩ : ∃ t0, C t0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hC (by simp [h])
  refine ⟨Fin.cons J0 t0, α ^ J0 * C t0, mul_ne_zero (zpow_ne_zero _ hα) h0, fun n => ?_⟩
  have e1 : ∀ N ∈ P.support, (List.finRange (m + 1)).foldr (fun i G => (ElementaryShiftOnSequences (i.val + 1))^[N i] G) (firstCoordPowerSequence α)
      (fun i => (Fin.cons J0 t0 : Fin (m + 1) → ℤ) i + if i = 0 then (n : ℤ) else 0) = α ^ (J0 + n) * cn N t0 := fun N hN => by
    rw [(hR N).1 _ (by simpa using (hJ _ (Finset.mem_image_of_mem J hN)).trans (by omega))]
    congr 1
    have : (tl fun i => (Fin.cons J0 t0 : Fin (m + 1) → ℤ) i + if i = 0 then (n : ℤ) else 0) = t0 := funext fun j => by simp [tl]
    rw [this]
  rw [pe, Finset.sum_congr rfl fun N hN => by rw [e1 N hN]]
  simp only [C, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [zpow_add₀ hα, zpow_natCast]; ring

end GeneralLinearForms.Proofs₂.PieriAlongRay
