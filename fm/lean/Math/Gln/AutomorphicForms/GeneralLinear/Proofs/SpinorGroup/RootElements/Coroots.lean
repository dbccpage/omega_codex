import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.RootElements.Torus

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

set_option linter.unusedSimpArgs false
noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCoroots
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem N_diag (i : Fin n) : fM R i * eM R i = diagonal fun A => if i ∉ (ix n).symm A then (1 : R) else 0 := by
  ext A B
  rw [mul_apply, diagonal_apply]
  simp only [eM, transpose_apply, fM, of_apply]
  by_cases hA : i ∈ (ix n).symm A
  · simp [hA]
  · rw [Finset.sum_eq_single (ix n (insert i ((ix n).symm A)))]
    · by_cases hAB : A = B
      · subst hAB
        simp [hA, ← mul_pow]
      · have : ¬ (i ∉ (ix n).symm B ∧ insert i ((ix n).symm A) = insert i ((ix n).symm B)) := by
          rintro ⟨hB, e⟩
          apply hAB
          apply (ix n).symm.injective
          have := congrArg (fun s => s.erase i) e
          simpa [Finset.erase_insert hA, Finset.erase_insert hB] using this
        simp [hAB, this]
    · intro C _ hC
      have : (ix n).symm C ≠ insert i ((ix n).symm A) := fun e => hC (by rw [← e]; simp)
      simp [this]
    · simp

theorem fGenerator_mul_self (hR : Rel R n) (i : Fin n) : fM R i * fM R i = 0 := (hR.ff i i).2
theorem esq (hR : Rel R n) (i : Fin n) : eM R i * eM R i = 0 := (hR.ee i i).2

variable (R) in
def AA (α : RadicalRoot d n) : SpinorMatrix R n :=
  if α.1.1 = α.1.2 then -(fM R α.1.1 * pM R n) else fM R α.1.1 * fM R α.1.2
variable (R) in
def BB (α : RadicalRoot d n) : SpinorMatrix R n :=
  if α.1.1 = α.1.2 then eM R α.1.1 * pM R n else eM R α.1.2 * eM R α.1.1

theorem rootElement_single_val (hR : Rel R n) (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (y : R) : (nb (Pi.single α y)).val = 1 + y • AA R α := by
  rw [nb_single_eq_ro hR hN, (ro_val_and_inv_val_eq_one_add_smul hR _ _ (isRoot_of_rootIndex α true true) _).1, AA]
  split_ifs with h <;> simp [ga, gb, sg, h]

theorem oppositeRootElement_single_val (hR : Rel R n) (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (u : R) :
    (nn (Pi.single α (sg α u))).val = 1 + (-u) • BB R α := by
  rw [unipotent_single_eq_rootElement hR hN, (ro_val_and_inv_val_eq_one_add_smul hR _ _ (isRoot_of_rootIndex α false false) _).1, BB]
  split_ifs with h
  · simp [ga, gb, sg, h]
  · have : eM R α.1.1 * eM R α.1.2 = -(eM R α.1.2 * eM R α.1.1) := eq_neg_of_add_eq_zero_left (hR.ee _ _).1
    simp [ga, gb, sg, h, this]

theorem rels (hR : Rel R n) (α : RadicalRoot d n) : AA R α * AA R α = 0 ∧ BB R α * BB R α = 0 ∧
    AA R α * (BB R α * AA R α) = AA R α ∧ BB R α * (AA R α * BB R α) = BB R α ∧
    AA R α * BB R α = (diagonal fun I => if α.1.1 ∉ (ix n).symm I ∧ α.1.2 ∉ (ix n).symm I then (1 : R) else 0) ∧
    BB R α * AA R α = diagonal fun I => if α.1.1 ∈ (ix n).symm I ∧ α.1.2 ∈ (ix n).symm I then (1 : R) else 0 := by
  by_cases h : α.1.1 = α.1.2
  · simp only [AA, BB, if_pos h]
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := shortRoot_relations (fM R α.1.1) (eM R α.1.1) (pM R n) (fGenerator_mul_self hR _) (esq hR _) hR.pm.1
      (by simpa using hR.ef α.1.1 α.1.1) (hR.pm.2 _).1 (hR.pm.2 _).2
    refine ⟨r1, r2, r3, r4, ?_, ?_⟩
    · rw [r5, N_diag, ← h]; simp
    · rw [r6, N_diag, ← h, ← diagonal_one, diagonal_sub]
      congr 1; funext I
      by_cases hI : α.1.1 ∈ (ix n).symm I <;> simp [hI]
  · simp only [AA, BB, if_neg h]
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := longRoot_relations (fM R α.1.1) (fM R α.1.2) (eM R α.1.1) (eM R α.1.2) (fGenerator_mul_self hR _) (fGenerator_mul_self hR _)
      (esq hR _) (esq hR _) (hR.ff _ _).1 (hR.ee _ _).1 (by simpa using hR.ef α.1.1 α.1.1)
      (by simpa using hR.ef α.1.2 α.1.2) (by simpa [h] using hR.ef α.1.1 α.1.2)
      (by simpa [Ne.symm h] using hR.ef α.1.2 α.1.1)
    refine ⟨r1, r2, r3, r4, ?_, ?_⟩
    · rw [r5, N_diag, N_diag, diagonal_mul_diagonal]
      congr 1; funext I
      by_cases hI : α.1.1 ∈ (ix n).symm I <;> by_cases hJ : α.1.2 ∈ (ix n).symm I <;> simp [hI, hJ]
    · rw [r6, N_diag, N_diag, ← diagonal_one, diagonal_sub, diagonal_sub, diagonal_mul_diagonal]
      congr 1; funext I
      by_cases hI : α.1.1 ∈ (ix n).symm I <;> by_cases hJ : α.1.2 ∈ (ix n).symm I <;> simp [hI, hJ]

theorem coroot_tor_val (hR : Rel R n) (hM : LeviEmbeddingProperties R n) (α : RadicalRoot d n) (c : Rˣ) : (SpinorDefinitions.tor α c).val =
    c.val • (AA R α * BB R α) + (c⁻¹).val • (BB R α * AA R α) + 1 - AA R α * BB R α - BB R α * AA R α := by
  obtain ⟨-, -, -, -, r5, r6⟩ := rels hR α
  rw [SpinorDefinitions.tor, Units.val_mul, (hM.mem d 1 c).2.2.1, hM.dg, r5, r6, smul_mul_assoc, one_mul]
  simp only [← diagonal_one, ← diagonal_smul, diagonal_add, diagonal_sub]
  congr 1; funext I
  have hp : ∀ s : Finset (Fin n), ∏ k ∈ s, (((if k = α.1.1 then c⁻¹ else 1) * if k = α.1.2 then c⁻¹ else 1 : Rˣ) : R) =
      (if α.1.1 ∈ s then (c⁻¹).val else 1) * (if α.1.2 ∈ s then (c⁻¹).val else 1) := by
    intro s
    simp only [Units.val_mul, Finset.prod_mul_distrib, apply_ite Units.val, Units.val_one, Finset.prod_ite_eq']
  simp only [Pi.smul_apply, smul_eq_mul, hp]
  by_cases hI : α.1.1 ∈ (ix n).symm I <;> by_cases hJ : α.1.2 ∈ (ix n).symm I <;> simp [hI, hJ]

theorem rootReflectionElement_val (hR : Rel R n) (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (y : Rˣ) : (SpinorDefinitions.mm α y).val =
    y.val • AA R α - (y⁻¹).val • BB R α + 1 - AA R α * BB R α - BB R α * AA R α := by
  obtain ⟨r1, r2, r3, r4, -, -⟩ := rels hR α
  rw [SpinorDefinitions.mm, Units.val_mul, Units.val_mul, oppositeRootElement_single_val hR hN, rootElement_single_val hR hN]
  exact mmF _ _ _ _ (by simp) r1 r2 r3 r4

theorem mm_mul_eq_coroot_mul (hR : Rel R n) (hM : LeviEmbeddingProperties R n) (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (c y : Rˣ) :
    SpinorDefinitions.mm α (c * y) = SpinorDefinitions.tor α c * SpinorDefinitions.mm α y := by
  obtain ⟨r1, r2, r3, r4, -, -⟩ := rels hR α
  apply Units.ext
  rw [Units.val_mul, rootReflectionElement_val hR hN, rootReflectionElement_val hR hN, coroot_tor_val hR hM, torus_mul_weyl_element_identity _ _ _ _ _ _ r1 r2 r3 r4]
  simp [mul_inv, mul_comm]

theorem mm_one_val_of_short (hR : Rel R n) (hW : WeylElementProperties R n) (hN : UnipotentElementProperties R n d) (α : RadicalRoot d n) (h : α.1.1 = α.1.2) :
    (SpinorDefinitions.mm α (1 : Rˣ)).val = -((wI R {α.1.1}).val * pM R n) := by
  obtain ⟨-, -, -, -, r5, r6⟩ := shortRoot_relations (fM R α.1.1) (eM R α.1.1) (pM R n) (fGenerator_mul_self hR _) (esq hR _) hR.pm.1
      (by simpa using hR.ef α.1.1 α.1.1) (hR.pm.2 _).1 (hR.pm.2 _).2
  rw [rootReflectionElement_val hR hN, AA, BB, if_pos h, if_pos h, r5, r6, (hW.val _).1]
  simp only [pr, Finset.sort_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Pi.add_apply,
    add_mul, inv_one, Units.val_one, one_smul]
  abel

theorem main : St_rel → St_row → AllLeviEmbeddingProperties → AllWeylElementProperties → St_nn → St_rot := fun hrel _ hmt hwi hnn R _ n d =>
  { val := fun a b y h => ⟨(ro_val_and_inv_val_eq_one_add_smul (hrel R n) a b h y).1, rootElement_mem_spinorGroup (hrel R n) a b h y⟩
    swap := fun a c y h => ro_some_swap_eq_ro_neg (hrel R n) a c y h
    nn := fun α y => ⟨unipotent_single_eq_rootElement (hrel R n) (hnn R n d) α y, nb_single_eq_ro (hrel R n) (hnn R n d) α y⟩
    tor := fun t α y => oppositeUnipotent_single_mul_torus (hrel R n) (hmt R n) (hnn R n d) t α y
    mm := fun α c y => mm_mul_eq_coroot_mul (hrel R n) (hmt R n) (hnn R n d) α c y
    m1 := fun α h => mm_one_val_of_short (hrel R n) (hwi R n) (hnn R n d) α h }

end GeneralLinearForms.Proofs₂.SpinorCoroots
