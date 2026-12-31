import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.BihomogeneousExpansion

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O MvPolynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem cartier_eq_zero_iff_bihomogeneous_rows {p : ℕ} (hk : IsAlgClosed k) (hp : CharP k p) (hpr : p.Prime)
    (Cr : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p Cr)
    {n : ℕ} (w : Fin n → KaehlerDifferential k F) (e f r r' : ℕ) (a : Fin r → F) (b : Fin r' → F) :
    ∃ (L : ℕ) (Q : Fin L → Fin n → MvPolynomial (Fin r ⊕ Fin r') k),
      (∀ l m, (Q l m).IsWeightedHomogeneous (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) e ∧
        (Q l m).IsWeightedHomogeneous (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1)) f) ∧
      ∀ (s : Fin r → k) (s' : Fin r' → k) (x : Fin n → k),
        Cr ((LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f) • ∑ m, x m • w m) = 0 ↔
          ∀ l, ∑ m, MvPolynomial.eval (Sum.elim s s') (Q l m) * x m = 0 := by
  classical
  have := hk
  have := hp
  have := Fact.mk hpr
  have : PerfectRing k p := PerfectField.toPerfectRing p
  set Φ := j0PolD_P a b e f with hΦ
  set S := Φ.support
  let root : k → k := (frobeniusEquiv k p).symm
  have hroot : ∀ x y, root (x * y) = root x * root y := fun x y => map_mul _ x y
  have hsemi : ∀ (y : k) z, Cr (algebraMap k F y • z) = root y • Cr z := j0PolD_semi hC
  let ωv : S → Fin n → KaehlerDifferential k F := fun α m => Cr (Φ.coeff α • w m)
  let W : Submodule k (KaehlerDifferential k F) :=
    Submodule.span k (Set.range (fun αm : S × Fin n => ωv αm.1 αm.2))
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hmem : ∀ α m, ωv α m ∈ W := fun α m => Submodule.subset_span ⟨(α, m), rfl⟩
  let B := Module.finBasis k W
  let β : Fin (Module.finrank k W) → S → Fin n → k := fun l α m => B.repr ⟨ωv α m, hmem α m⟩ l
  refine ⟨Module.finrank k W, fun l m => ∑ α : S, monomial (α : Fin r ⊕ Fin r' →₀ ℕ) (β l α m ^ p),
    fun l m => ⟨?_, ?_⟩, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun α _ => isWeightedHomogeneous_monomial _ _ _ ?_
    exact j0PolD_hom1 a b e f (mem_support_iff.1 α.2)
  · refine IsWeightedHomogeneous.sum _ _ _ fun α _ => isWeightedHomogeneous_monomial _ _ _ ?_
    exact j0PolD_hom2 a b e f (mem_support_iff.1 α.2)
  intro s s' x
  set q : (Fin r ⊕ Fin r' →₀ ℕ) → k := fun α => ∏ i, (Sum.elim s s' i) ^ α i with hq
  have hexp := j0PolD_expand (k := k) a b e f s s'
  rw [hexp, j0PolD_key S Cr root hroot hsemi (fun α => Φ.coeff α) q x w]
  set Y : W := ∑ m, ∑ α : S, (root (x m) * root (q α)) • (⟨ωv α m, hmem α m⟩ : W) with hY
  have hYc : (Y : KaehlerDifferential k F) =
      ∑ m, root (x m) • ∑ α ∈ S, root (q α) • Cr (Φ.coeff α • w m) := by
    rw [hY, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Submodule.coe_sum, ← Finset.sum_coe_sort S, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Submodule.coe_smul, mul_smul]
  rw [← hYc, Submodule.coe_eq_zero, ← B.repr.map_eq_zero_iff, Finsupp.ext_iff]
  refine forall_congr' fun l => ?_
  have hrep : B.repr Y l = ∑ m, ∑ α : S, root (x m) * root (q α) * β l α m := by
    rw [hY, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hrep, Finsupp.coe_zero, Pi.zero_apply, ← pow_eq_zero_iff hpr.ne_zero, sum_pow_char]
  have hQe : ∀ m, MvPolynomial.eval (Sum.elim s s')
      (∑ α : S, monomial (α : Fin r ⊕ Fin r' →₀ ℕ) (β l α m ^ p)) = ∑ α : S, β l α m ^ p * q α := by
    intro m
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hrp : ∀ y, root y ^ p = y := fun y => frobeniusEquiv_symm_pow_p k p y
  beta_reduce
  simp_rw [hQe, sum_pow_char, mul_pow, hrp, Finset.sum_mul]
  constructor <;> intro h <;> rw [← h] <;>
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => by ring

end G
end PadicSections
