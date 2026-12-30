import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.LocalHeckeAction
import Gln.ArtinConjecture.GaloisFields.Algebra.BlockPolynomials.VanishingIdentity
import Gln.ArtinConjecture.GaloisFields.Algebra.BlockPolynomials.IteratedDecomposition
import Gln.ArtinConjecture.GaloisFields.Algebra.SymmetricPolynomials.TwoBlocks
set_option autoImplicit false
open scoped Classical
open MvPolynomial ArtinGalois.BlockPermutationLemmas ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.TwoBlockEvaluation

variable {P : Type} {b : ℕ}

theorem exists_eval_terms_eq_of_mem_adjoin (x : MvPolynomial (P × Fin (2 * b + 1)) ℤ)
    (hx : x ∈ Algebra.adjoin ℤ (Set.range (heckeGeneratorPolynomial : BlockGeneratorIndex P b → _))) :
    ∃ F : List (GeneratorWordTerm P b), evT F = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨g, rfl⟩ := h
    exact ⟨[(1, [g])], by simp [evT]⟩
  | algebraMap r => exact ⟨[(r, [])], by simp [evT]⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, rfl⟩ := hx
    obtain ⟨G, rfl⟩ := hy
    exact ⟨F ++ G, by simp [evT]⟩
  | mul x y hxm hym hx hy =>
    obtain ⟨F, rfl⟩ := hx
    obtain ⟨G, rfl⟩ := hy
    clear hxm hym
    refine ⟨F.flatMap fun t => G.map fun s => (t.1 * s.1, t.2 ++ s.2), ?_⟩
    induction F with
    | nil => simp [evT]
    | cons t F ih =>
      have h1 : evT (G.map fun s => (t.1 * s.1, t.2 ++ s.2)) = C t.1 * (t.2.map heckeGeneratorPolynomial).prod * evT G := by
        clear ih
        induction G with
        | nil => simp [evT]
        | cons s G ihG =>
          simp only [evT, List.map_cons, List.sum_cons, List.map_append, List.prod_append, map_mul] at ihG ⊢
          rw [ihG]; ring
      simp only [evT, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih h1 ⊢
      rw [ih, h1]; ring

def bE (b : ℕ) : Fin (b + 1) ⊕ Fin b ≃ Fin (2 * b + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem blockEquiv_inl_val₂ (i : Fin (b + 1)) : (bE b (Sum.inl i)).val = i.val := by simp [bE]

theorem blockEquiv_inr_val₂ (i : Fin b) : (bE b (Sum.inr i)).val = b + 1 + i.val := by simp [bE]

theorem blk_one : blkOne b = Finset.univ.map (Function.Embedding.inl.trans (bE b).toEmbedding) := by
  ext a
  obtain ⟨i | i, rfl⟩ := (bE b).surjective a <;>
    simp [blkOne, blockEquiv_inl_val₂, blockEquiv_inr_val₂, Finset.mem_map, (bE b).injective.eq_iff] <;> omega

theorem blk_two : blkTwo b = Finset.univ.map (Function.Embedding.inr.trans (bE b).toEmbedding) := by
  ext a
  obtain ⟨i | i, rfl⟩ := (bE b).surjective a <;>
    simp [blkTwo, blockEquiv_inl_val₂, blockEquiv_inr_val₂, Finset.mem_map, (bE b).injective.eq_iff] <;> omega

theorem rename_esymm_eq_esymmBlockVariables {γ : Type} [Fintype γ] (φ : γ ↪ Fin (2 * b + 1)) (w : P) (j : ℕ) :
    rename (fun a => (w, φ a)) (esymm γ ℤ j) = esymmBlockVariables (Finset.univ.map φ) w j := by
  simp [esymmBlockVariables, esymm, Finset.powersetCard_map, map_sum, map_prod]

def firstBlockElementarySymmetric (b : ℕ) : MvPolynomial (Fin (2 * b + 1)) ℤ := ∑ t ∈ (blkOne b).powersetCard (b + 1), ∏ a ∈ t, X a

theorem rename_eq_esymmBlockVariables_blkOne (w : P) : rename (fun a => (w, a)) (firstBlockElementarySymmetric b) = esymmBlockVariables (blkOne b) w (b + 1) := by
  simp [firstBlockElementarySymmetric, esymmBlockVariables, map_sum, map_prod]

theorem clear_z (f : MvPolynomial (Fin (2 * b + 1)) ℤ)
    (hf : ∀ σ ∈ BlockPermutationGroup (2 * b + 1) (b + 1), rename σ f = f) :
    ∃ M : ℕ, ∀ M', M ≤ M' → ∀ w : P,
      rename (fun a => (w, a)) (firstBlockElementarySymmetric b ^ M' * f) ∈ Algebra.adjoin ℤ (Set.range (heckeGeneratorPolynomial : BlockGeneratorIndex P b → _)) := by
  have hb : rename (bE b).symm f ∈ Algebra.adjoin ℤ (gens (Fin (b + 1)) (Fin b)) := by
    refine block_symm _ fun σ τ => ?_
    let ρ : Equiv.Perm (Fin (2 * b + 1)) := ((bE b).symm.trans (Equiv.sumCongr σ τ)).trans (bE b)
    have hρ : ρ ∈ BlockPermutationGroup (2 * b + 1) (b + 1) := by
      intro a
      obtain ⟨i | i, rfl⟩ := (bE b).surjective a <;> simp [ρ, blockEquiv_inl_val₂, blockEquiv_inr_val₂] <;> omega
    conv_rhs => rw [← hf ρ hρ]
    rw [rename_rename, rename_rename]
    congr 2
    funext a
    simp [ρ]
  have hz : ∀ w : P, rename (fun a => (w, a)) (firstBlockElementarySymmetric b) ∈
      Algebra.adjoin ℤ (Set.range (heckeGeneratorPolynomial : BlockGeneratorIndex P b → _)) := fun w =>
    Algebra.subset_adjoin ⟨(w, Sum.inl (Fin.last b)), by simp [heckeGeneratorPolynomial, rename_eq_esymmBlockVariables_blkOne]⟩
  suffices key : ∀ g ∈ Algebra.adjoin ℤ (gens (Fin (b + 1)) (Fin b)), ∃ M : ℕ, ∀ M', M ≤ M' → ∀ w : P,
      rename (fun a => (w, a)) (firstBlockElementarySymmetric b ^ M' * rename (bE b) g) ∈
        Algebra.adjoin ℤ (Set.range (heckeGeneratorPolynomial : BlockGeneratorIndex P b → _)) by
    obtain ⟨M, hM⟩ := key _ hb
    exact ⟨M, fun M' h w => by simpa [rename_rename] using hM M' h w⟩
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem g h =>
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := h
    · refine ⟨0, fun M' _ w => ?_⟩
      rw [map_mul, map_pow]
      refine mul_mem (pow_mem (hz w) _) (Algebra.subset_adjoin ⟨(w, Sum.inl ⟨j.val, by simpa using j.isLt⟩), ?_⟩)
      simp only [heckeGeneratorPolynomial, rename_rename, blk_one]
      exact (rename_esymm_eq_esymmBlockVariables _ w _).symm
    · refine ⟨1, fun M' hM w => ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
      rw [pow_add, pow_one, mul_comm (firstBlockElementarySymmetric b), mul_assoc, map_mul, map_pow]
      refine mul_mem (pow_mem (hz w) _) (Algebra.subset_adjoin ⟨(w, Sum.inr ⟨j.val, by simpa using j.isLt⟩), ?_⟩)
      simp only [heckeGeneratorPolynomial, map_mul, rename_eq_esymmBlockVariables_blkOne, rename_rename, blk_two]
      exact congrArg _ (rename_esymm_eq_esymmBlockVariables _ w _).symm
  | algebraMap r =>
    refine ⟨0, fun M' _ w => ?_⟩
    simp only [map_mul, map_pow, AlgHom.commutes]
    exact mul_mem (pow_mem (hz w) _) (Subalgebra.algebraMap_mem _ _)
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨L, hL⟩ := hy
    refine ⟨max M L, fun M' h w => ?_⟩
    rw [map_add, mul_add, map_add]
    exact add_mem (hM M' (le_of_max_le_left h) w) (hL M' (le_of_max_le_right h) w)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨L, hL⟩ := hy
    refine ⟨M + L, fun M' h w => ?_⟩
    have := mul_mem (hM (M' - L) (by omega) w) (hL L le_rfl w)
    rw [← map_mul] at this
    convert this using 2
    rw [map_mul, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (by omega : L ≤ M')]

theorem act_rename (σ : P → Equiv.Perm (Fin (2 * b + 1))) (w : P) (g : MvPolynomial (Fin (2 * b + 1)) ℤ) :
    rename (placewisePermutation σ) (rename (fun a => (w, a)) g) = rename (fun a => (w, a)) (rename (σ w) g) := by
  rw [rename_rename, rename_rename]
  rfl

theorem main [Fintype P] : ∃ (M K : ℕ) (F G : Fin K → List (GeneratorWordTerm P b)),
    VanishesOffBlockPerms F G ∧ ∑ k, evT (F k) * evT (G k) = twistedResultantProduct M := by
  obtain ⟨k, f, g, hinv, hd⟩ := existsInvariantDecomposition_holds ℤ (2 * b + 1) (b + 1)
  choose Mf hMf using fun j => clear_z (P := P) (f j) fun σ hσ => (hinv j σ hσ).1
  choose Mg hMg using fun j => clear_z (P := P) (g j) fun σ hσ => (hinv j σ hσ).2
  let M := Finset.univ.sup fun j => max (Mf j) (Mg j)
  have hM : ∀ j, Mf j ≤ M ∧ Mg j ≤ M := fun j =>
    max_le_iff.1 (Finset.le_sup (f := fun j => max (Mf j) (Mg j)) (Finset.mem_univ j))
  let e := Fintype.equivFin (P → Fin k)
  choose F hF using fun κ : P → Fin k => exists_eval_terms_eq_of_mem_adjoin
    (∏ w, rename (fun a => (w, a)) (firstBlockElementarySymmetric b ^ M * f (κ w)))
    (prod_mem fun w _ => hMf (κ w) M (hM _).1 w)
  choose G hG using fun κ : P → Fin k => exists_eval_terms_eq_of_mem_adjoin
    (∏ w, rename (fun a => (w, a)) (firstBlockElementarySymmetric b ^ M * g (κ w)))
    (prod_mem fun w _ => hMg (κ w) M (hM _).2 w)
  have hsum : ∀ σ : P → Equiv.Perm (Fin (2 * b + 1)),
      ∑ i, evT (F (e.symm i)) * rename (placewisePermutation σ) (evT (G (e.symm i))) =
        ∏ w, rename (fun a => (w, a)) (firstBlockElementarySymmetric b ^ M * rename (σ w) (firstBlockElementarySymmetric b) ^ M *
          rename (Sum.elim id (σ w)) (Phi (B := ℤ) (N := 2 * b + 1) (b + 1))) := by
    intro σ
    rw [Equiv.sum_comp e.symm (fun κ => evT (F κ) * rename (placewisePermutation σ) (evT (G κ)))]
    simp only [hF, hG, map_prod, act_rename, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun w j => rename (fun a => (w, a)) (firstBlockElementarySymmetric b ^ M * f j) *
      rename (fun a => (w, a)) (rename (σ w) (firstBlockElementarySymmetric b ^ M * g j)))]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [ArtinGaloisProofs.BlockPolynomialIdentity.rename_decomp _ f g hd (σ w), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow]
    ring
  refine ⟨M, Fintype.card (P → Fin k), fun i => F (e.symm i), fun i => G (e.symm i), ?_, ?_⟩
  · rintro σ ⟨w, hw⟩
    rw [hsum σ]
    refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
    rw [ArtinGaloisProofs.BlockPolynomialIdentity.phi_eq_zero _ _ hw, mul_zero, map_zero]
  · have h1 := hsum fun _ => 1
    have h2 : placewisePermutation (fun _ : P => (1 : Equiv.Perm (Fin (2 * b + 1)))) = id := funext fun v => by simp [placewisePermutation]
    simp only [h2, rename_id_apply] at h1
    rw [h1, twistedResultantProduct, finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Equiv.Perm.coe_one, rename_id_apply, map_mul, map_mul, map_pow, rename_eq_esymmBlockVariables_blkOne, ← pow_add, ← two_mul]

end ArtinGaloisProofs.TwoBlockEvaluation

theorem ArtinGalois.Fam.phiW_holds : ArtinGalois.Fam.TwistedResultantDecomposition := by
  unfold ArtinGalois.Fam.TwistedResultantDecomposition
  intro P _ b
  have := Fintype.ofFinite P
  exact ArtinGaloisProofs.TwoBlockEvaluation.main
