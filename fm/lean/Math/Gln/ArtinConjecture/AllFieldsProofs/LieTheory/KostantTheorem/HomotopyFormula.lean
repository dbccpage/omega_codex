import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.HomotopyFormulaStatement
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantHomotopyFormula
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM

variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}

theorem eps_sum {α : Type} (s : Finset α) (j : Fin d) (f : α → Finset (Fin d) → V) :
    eps j (∑ i ∈ s, f i) = ∑ i ∈ s, eps j (f i) := by
  funext S
  by_cases h : j ∈ S <;> simp [eps, h, Finset.sum_apply, Finset.smul_sum]

theorem iota_sum {α : Type} (s : Finset α) (j : Fin d) (f : α → Finset (Fin d) → V) :
    iota j (∑ i ∈ s, f i) = ∑ i ∈ s, iota j (f i) := by
  funext S
  by_cases h : j ∈ S <;> simp [iota, h, Finset.sum_apply, Finset.smul_sum]

theorem pointwise_sum {α : Type} (s : Finset α) (A : Module.End ℂ V) (f : α → Finset (Fin d) → V) :
    pw A (∑ i ∈ s, f i) = ∑ i ∈ s, pw A (f i) := by
  funext S
  simp [pw, Finset.sum_apply, map_sum]

theorem eps_sub (j : Fin d) (f g : Finset (Fin d) → V) :
    eps j (f - g) = eps j f - eps j g := by
  funext S
  by_cases h : j ∈ S <;> simp [eps, h, smul_sub]

theorem iota_sub (j : Fin d) (f g : Finset (Fin d) → V) :
    iota j (f - g) = iota j f - iota j g := by
  funext S
  by_cases h : j ∈ S <;> simp [iota, h, smul_sub]

theorem eps_iota_pointwise_zero (i j : Fin d) (f : Finset (Fin d) → V) :
    eps i (iota j (pw (0 : Module.End ℂ V) f)) = 0 := by
  funext S
  simp [eps, iota, pw]

theorem pair (hC : CanonicalAnticommutationRelations) (p q : Fin d) (A B : Module.End ℂ V) (φ : Finset (Fin d) → V) :
    eps p (pw A (iota q (pw B φ))) + iota q (pw B (eps p (pw A φ))) =
      (if p = q then pw (B * A) φ else 0) + eps p (iota q (pw (A * B - B * A) φ)) := by
  obtain ⟨-, -, hCom, -, -, -⟩ := hC.1 V d p q (pw (B * A) φ) A
  obtain ⟨-, -, -, -, hI, -⟩ := hC.1 V d q q (pw B φ) A
  obtain ⟨-, -, -, hE, -, -⟩ := hC.1 V d p p (pw A φ) B
  rw [← hI, ← hE]
  have e1 : pw A (pw B φ) = pw (A * B) φ := rfl
  have e2 : pw B (pw A φ) = pw (B * A) φ := rfl
  have e3 : pw (A * B - B * A) φ = pw (A * B) φ - pw (B * A) φ := rfl
  rw [e1, e2, e3, iota_sub, eps_sub, ← hCom]
  abel

variable {r a b : ℕ}

def jx (p : Fin r × Fin a × Fin b) : Fin (r * (a * b)) := rootVectorIndex p.1 p.2.1 p.2.2

theorem blockRootIndex_injective : Function.Injective (jx : Fin r × Fin a × Fin b → Fin (r * (a * b))) := by
  intro p q h
  simp only [jx, rootVectorIndex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  ext <;> simp [h]

def up (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (p : Fin r × Fin a × Fin b) : Module.End ℂ V :=
  E p.1 (Fin.castAdd b p.2.1) (Fin.natAdd a p.2.2)

def dn (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (p : Fin r × Fin a × Fin b) : Module.End ℂ V :=
  E p.1 (Fin.natAdd a p.2.2) (Fin.castAdd b p.2.1)

variable (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (φ : Finset (Fin (r * (a * b))) → V)

theorem multiBlockKoszulDifferential_eq : multiBlockKoszulDifferential E φ = ∑ p, eps (jx p) (pw (up E p) φ) := by
  simp only [multiBlockKoszulDifferential, blockKoszulDifferential, Fintype.sum_prod_type, jx, up]

theorem hKt_eq : ∑ t, hKt E t φ = ∑ p, iota (jx p) (pw (dn E p) φ) := by
  simp only [hKt, Fintype.sum_prod_type, jx, dn]

theorem diag (hB : BlocksCommute E) : ∑ t, homotopyLaplacianBlock E t φ =
    ∑ p, pw (dn E p * up E p) φ +
      ∑ p, ∑ q, eps (jx p) (iota (jx q) (pw (up E p * dn E q - dn E q * up E p) φ)) := by
  simp only [homotopyLaplacianBlock, Finset.sum_add_distrib]
  congr 1
  · simp only [Fintype.sum_prod_type, dn, up]
  · simp only [Fintype.sum_prod_type, jx, dn, up]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    symm
    refine Finset.sum_eq_single t ?_ (fun h => absurd (Finset.mem_univ t) h)
    intro s _ hs
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
    rw [(hB t s hs.symm _ _ _ _).eq, sub_self, eps_iota_pointwise_zero]

theorem main (hC : CanonicalAnticommutationRelations) (hB : BlocksCommute E) :
    multiBlockKoszulDifferential E (∑ t, hKt E t φ) + ∑ t, hKt E t (multiBlockKoszulDifferential E φ) = ∑ t, homotopyLaplacianBlock E t φ := by
  rw [diag E φ hB, hKt_eq E φ, hKt_eq E (multiBlockKoszulDifferential E φ), multiBlockKoszulDifferential_eq, multiBlockKoszulDifferential_eq]
  simp only [pointwise_sum, eps_sum, iota_sum]
  rw [Finset.sum_comm (f := fun q p => iota (jx q) (pw (dn E q) (eps (jx p) (pw (up E p) φ))))]
  simp only [← Finset.sum_add_distrib, pair hC, blockRootIndex_injective.eq_iff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

end ArtinAllFieldsLemmas.KostantHomotopyFormula

theorem ArtinAllFieldsProofs.P3_11.kosHom1M_holds : ArtinAllFieldsProofs.P3_11.KosHom1M := by
  unfold ArtinAllFieldsProofs.P3_11.KosHom1M
  intro hC V _ _ r a b E φ hB
  exact ArtinAllFieldsLemmas.KostantHomotopyFormula.main E φ hC hB

end
