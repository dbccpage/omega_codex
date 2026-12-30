import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.LaurentRegular
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open MvPolynomial ArtinAllFields.EF.Sh Finset

variable {R ι : Type} [CommRing R] [Fintype ι] {N : ℕ}

theorem esym_eq_aeval {B : Type} [CommRing B] [Algebra R B] (x : Fin N → B) (i : Fin N) :
    esym x i = aeval x (esymm (Fin N) R (i + 1)) := by
  simp [esym, esymm]

theorem esym_perm {B : Type} [CommRing B] (x : Fin N → B) (σ : Equiv.Perm (Fin N)) (i : Fin N) : esym (fun k => x (σ k)) i = esym x i := by
  rw [esym_eq_aeval (R := ℤ), esym_eq_aeval (R := ℤ)]
  conv_rhs => rw [← esymm_isSymmetric (Fin N) ℤ (i + 1) σ, aeval_rename]
  rfl

variable (x : ι → Fin N → R)

def sd (σ : ι → Equiv.Perm (Fin N)) : MvPolynomial (ι × Fin N) R :=
  ∏ j, ∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, (C (x j i.1) - X (j, σ j i.2))

variable (R) in
def es' (a : ι × Fin N) : MvPolynomial (ι × Fin N) R := esym (fun i => X (a.1, i)) a.2

theorem rename_es' (σ : ι → Equiv.Perm (Fin N)) (a : ι × Fin N) : rename (fun q : ι × Fin N => (q.1, σ q.1 q.2)) (es' R a) = es' R a := by
  show (rename (R := R) (fun q : ι × Fin N => (q.1, σ q.1 q.2))).toRingHom (es' R a) = _
  rw [es', map_esym]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
  exact esym_perm (fun i => (X (a.1, i) : MvPolynomial (ι × Fin N) R)) (σ a.1) a.2

theorem rename_sd (σ τ : ι → Equiv.Perm (Fin N)) : rename (fun q : ι × Fin N => (q.1, σ q.1 q.2)) (sd x τ) = sd x (σ * τ) := by
  simp [sd, map_prod, Equiv.Perm.mul_apply]

theorem sub_eval_mem {κ : Type} (s : κ → R) (P : MvPolynomial κ R) :
    P - C (eval s P) ∈ Ideal.span (Set.range fun a => X a - C (s a)) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hP hQ
  | mul_X P a hP =>
    rw [map_mul, eval_X, map_mul, show P * X a - C (eval s P) * C (s a) = (P - C (eval s P)) * X a + C (eval s P) * (X a - C (s a)) by ring]
    exact add_mem (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩))

theorem exists_coeff : ∃ t : ι × Fin N → MvPolynomial (ι × Fin N) R,
    ∑ σ, sd x σ = C (disc x) + ∑ a, aeval (es' R) (t a) * (es' R a - C (esym (x a.1) a.2)) := by
  let P : ι → MvPolynomial (Fin N) R := fun j =>
    ∑ σ : Equiv.Perm (Fin N), ∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, (C (x j i.1) - X (σ i.2))
  have hP : ∀ j, (P j).IsSymmetric := fun j τ => by
    simp only [P, map_sum, map_prod, map_sub, rename_C, rename_X]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
  have hQ : ∀ j, ∃ Q : MvPolynomial (Fin N) R, aeval (fun i : Fin N => esymm (Fin N) R (i + 1)) Q = P j := fun j => by
    obtain ⟨Q, e⟩ := esymmAlgHom_surjective (R := R) (n := N) (σ := Fin N) (by simp) ⟨P j, hP j⟩
    exact ⟨Q, by have := congrArg Subtype.val e; rwa [esymmAlgHom_apply] at this⟩
  choose Q hQ using hQ
  let QQ : MvPolynomial (ι × Fin N) R := ∏ j, rename (fun i => (j, i)) (Q j)
  have key : ∀ (B : Type) [CommRing B] [Algebra R B] (Y : ι → Fin N → B),
      aeval (fun a : ι × Fin N => esym (Y a.1) a.2) QQ = ∏ j, aeval (Y j) (P j) := fun B _ _ Y => by
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [aeval_rename, ← hQ, ← AlgHom.comp_apply, comp_aeval]
    congr 1
    exact congrArg _ (funext fun i => esym_eq_aeval (Y j) i)
  have e1 : aeval (es' R) QQ = ∑ σ, sd x σ := by
    refine (key _ fun j i => X (j, i)).trans ?_
    simp only [P, sd, map_sum, map_prod, map_sub, aeval_C, aeval_X, algebraMap_eq]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have e2 : eval (fun a : ι × Fin N => esym (x a.1) a.2) QQ = disc x := by
    rw [← coe_aeval_eq_eval]
    refine (key R x).trans ?_
    rw [disc]
    refine prod_congr rfl fun j _ => ?_
    simp only [P, map_sum, map_prod, map_sub, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Finset.sum_eq_single 1]
    · rfl
    · intro σ _ hσ
      obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
        by_contra! c; exact hσ (Equiv.ext c)
      exact Finset.prod_eq_zero (i := (σ k, k)) (by simp [hk]) (sub_self _)
    · simp
  obtain ⟨t, ht⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 (sub_eval_mem (fun a : ι × Fin N => esym (x a.1) a.2) QQ)
  refine ⟨t, ?_⟩
  rw [← e1, ← e2]
  have := congrArg (aeval (es' R)) ht
  simp only [smul_eq_mul, map_sum, map_mul, map_sub, aeval_X, aeval_C, algebraMap_eq] at this
  rw [this]
  ring

end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
