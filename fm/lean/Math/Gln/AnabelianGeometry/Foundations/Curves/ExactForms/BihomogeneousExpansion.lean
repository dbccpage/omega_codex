import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O MvPolynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def j0PolD_P {r r' : ℕ} (a : Fin r → F) (b : Fin r' → F) (e f : ℕ) :
    MvPolynomial (Fin r ⊕ Fin r') F :=
  (∑ i, C (a i) * X (Sum.inl i)) ^ e * (∑ j, C (b j) * X (Sum.inr j)) ^ f

theorem j0PolD_expand {r r' : ℕ} (a : Fin r → F) (b : Fin r' → F) (e f : ℕ)
    (s : Fin r → k) (s' : Fin r' → k) :
    LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f = ∑ α ∈ (j0PolD_P a b e f).support,
      (j0PolD_P a b e f).coeff α * algebraMap k F (∏ i, (Sum.elim s s' i) ^ α i) := by
  have h1 : eval (fun i => algebraMap k F (Sum.elim s s' i)) (j0PolD_P a b e f) =
      LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f := by
    simp [j0PolD_P, LinearSystemMember, mul_comm]
  rw [← h1, eval_eq']
  simp [map_prod, map_pow]

theorem j0PolD_hom1 {r r' : ℕ} (a : Fin r → F) (b : Fin r' → F) (e f : ℕ) :
    (j0PolD_P a b e f).IsWeightedHomogeneous (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) e := by
  have hA : (∑ i, C (a i) * X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r') F).IsWeightedHomogeneous
      (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) 1 :=
    IsWeightedHomogeneous.sum _ _ _ (fun i _ => (isWeightedHomogeneous_X F _ (Sum.inl i)).C_mul _)
  have hB : (∑ j, C (b j) * X (Sum.inr j) : MvPolynomial (Fin r ⊕ Fin r') F).IsWeightedHomogeneous
      (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) 0 :=
    IsWeightedHomogeneous.sum _ _ _ (fun j _ => (isWeightedHomogeneous_X F _ (Sum.inr j)).C_mul _)
  simpa [j0PolD_P] using (hA.pow e).mul (hB.pow f)

theorem j0PolD_hom2 {r r' : ℕ} (a : Fin r → F) (b : Fin r' → F) (e f : ℕ) :
    (j0PolD_P a b e f).IsWeightedHomogeneous (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1)) f := by
  have hA : (∑ i, C (a i) * X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r') F).IsWeightedHomogeneous
      (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1)) 0 :=
    IsWeightedHomogeneous.sum _ _ _ (fun i _ => (isWeightedHomogeneous_X F _ (Sum.inl i)).C_mul _)
  have hB : (∑ j, C (b j) * X (Sum.inr j) : MvPolynomial (Fin r ⊕ Fin r') F).IsWeightedHomogeneous
      (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1)) 1 :=
    IsWeightedHomogeneous.sum _ _ _ (fun j _ => (isWeightedHomogeneous_X F _ (Sum.inr j)).C_mul _)
  simpa [j0PolD_P] using (hA.pow e).mul (hB.pow f)

theorem j0PolD_semi {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {Cr : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p Cr)
    (y : k) (z : KaehlerDifferential k F) :
    Cr (algebraMap k F y • z) = (frobeniusEquiv k p).symm y • Cr z := by
  have : algebraMap k F y = (algebraMap k F ((frobeniusEquiv k p).symm y)) ^ p := by
    rw [← map_pow, frobeniusEquiv_symm_pow_p]
  rw [this, hC.semi, algebraMap_smul]

theorem j0PolD_key {ι : Type} (S : Finset ι) {n : ℕ}
    (Cr : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (root : k → k) (hroot : ∀ x y, root (x * y) = root x * root y)
    (hsemi : ∀ (y : k) z, Cr (algebraMap k F y • z) = root y • Cr z)
    (M : ι → F) (q : ι → k) (c : Fin n → k) (ω : Fin n → KaehlerDifferential k F) :
    Cr ((∑ α ∈ S, M α * algebraMap k F (q α)) • ∑ j, c j • ω j) =
      ∑ j, root (c j) • ∑ α ∈ S, root (q α) • Cr (M α • ω j) := by
  have h : (∑ α ∈ S, M α * algebraMap k F (q α)) • ∑ j, c j • ω j =
      ∑ j, ∑ α ∈ S, algebraMap k F (q α * c j) • (M α • ω j) := by
    rw [Finset.sum_smul]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun α _ => ?_))
    rw [← algebraMap_smul F (c j) (ω j), smul_smul, smul_smul, map_mul]
    congr 1
    ring
  rw [h, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [hsemi, hroot, smul_smul, mul_comm]

end G
end PadicSections

end
