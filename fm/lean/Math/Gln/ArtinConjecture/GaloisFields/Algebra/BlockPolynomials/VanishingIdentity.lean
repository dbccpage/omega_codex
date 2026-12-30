import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.AlgebraicLemmas
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockPolynomialIdentity
open ArtinGalois.BlockPermutationLemmas

variable {B : Type} [CommRing B] {N : ℕ}

theorem phi_eq_zero (m : ℕ) (σ : Equiv.Perm (Fin N)) (h : σ ∉ BlockPermutationGroup N m) :
    MvPolynomial.rename (Sum.elim id σ) (Phi (B := B) (N := N) m) = 0 := by
  have h' : ¬ ∀ a, ((σ a : ℕ) < m) ↔ ((a : ℕ) < m) := h
  obtain ⟨a', ha⟩ := not_forall.mp h'
  unfold Phi
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (σ a')) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ a') ?_
  have hne : ((σ a' : ℕ) < m) ≠ ((a' : ℕ) < m) := fun e => ha (Iff.of_eq e)
  rw [if_pos hne]
  simp

theorem rename_decomp (m : ℕ) {ι : Type} [Fintype ι] (f g : ι → MvPolynomial (Fin N) B)
    (hd : (∑ j, MvPolynomial.rename Sum.inl (f j) * MvPolynomial.rename Sum.inr (g j))
      = Phi (B := B) (N := N) m) (σ : Fin N → Fin N) :
    MvPolynomial.rename (Sum.elim id σ) (Phi (B := B) (N := N) m)
      = ∑ j, f j * MvPolynomial.rename σ (g j) := by
  rw [← hd, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr, MvPolynomial.rename_id_apply]

end ArtinGaloisProofs.BlockPolynomialIdentity

namespace ArtinGalois.BlockPermutationLemmas

theorem invariantDecompositionIdentity_holds : InvariantDecompositionIdentity := by
  intro B _ N m V ι _ f g hinv hd x hx
  have step : ∑ j, f j • Ups V m (g j • x) = ∑ q : Equiv.Perm (Fin N) ⧸ BlockPermutationGroup N m,
      MvPolynomial.rename (Sum.elim id q.out) (Phi (B := B) (N := N) m) • V.s q.out x := by
    simp only [Ups, Finset.smul_sum, V.comm, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ArtinGaloisProofs.BlockPolynomialIdentity.rename_decomp m f g hd, Finset.sum_smul]
  rw [step, Finset.sum_eq_single ((1 : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) ⧸ BlockPermutationGroup N m)]
  · have hmem : ((1 : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) ⧸ BlockPermutationGroup N m).out ∈ BlockPermutationGroup N m := by
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (BlockPermutationGroup N m) (1 : Equiv.Perm (Fin N))
      rw [hh, one_mul]
      exact h.2
    rw [hx _ hmem, ArtinGaloisProofs.BlockPolynomialIdentity.rename_decomp m f g hd, ArtinGaloisProofs.BlockPolynomialIdentity.rename_decomp m f g hd]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hinv j _ hmem).2, MvPolynomial.rename_id_apply]
  · intro q _ hq
    rw [ArtinGaloisProofs.BlockPolynomialIdentity.phi_eq_zero m q.out ?_, zero_smul]
    intro hmem
    apply hq
    rw [← QuotientGroup.out_eq' q, QuotientGroup.eq, mul_one]
    exact (BlockPermutationGroup N m).inv_mem hmem
  · intro h
    exact absurd (Finset.mem_univ _) h

end ArtinGalois.BlockPermutationLemmas
