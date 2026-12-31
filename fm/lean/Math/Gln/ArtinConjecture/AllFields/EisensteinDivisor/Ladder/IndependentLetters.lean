import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.DeterminantDerivatives
noncomputable section
namespace ArtinAllFields.EisensteinLadder
variable {n : ℕ} {R Γ Λ ι : Type} [CommRing R] [Monoid Γ] [Fintype ι] [DecidableEq ι]

theorem sum_rel_mul (c : Γ → ι → R) (g : Option ι → Γ) (a : ι) : ∑ i, rel c g i * c (g i) a = 0 := by
  rw [DeterminantDerivatives.sum_rel_mul_eq_det]
  exact Matrix.det_zero_of_column_eq (Option.some_ne_none a) fun _ => rfl

theorem rel_none (c : Γ → ι → R) (g : Option ι → Γ) : rel c g none = frameDet c (g ∘ some) := by
  rw [rel, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0, 0} ι).symm]
  trans (Matrix.fromBlocks (Matrix.of fun a => c (g (some a))) 0 (Matrix.of fun _ : Unit => c (g none)) 1).det
  · congr 1
    ext (i | i) (j | j) <;> simp
  · simp [frameDet]

theorem Local.deriv {𝒟 : Fields R} {x : ConeRepresentation n Γ R} {X : Set Γ} {s : R} (hs : Local 𝒟 x X s)
    {η : Derivation ℤ R R} (hη : η ∈ 𝒟.S) (h : ∀ g ∈ X, ∀ i k, Local 𝒟 x X (η ((x g).m i k))) :
    Local 𝒟 x X (η s) := fun ξ hξ H => by
  have := hs _ (𝒟.lie_mem ξ hξ η hη) fun g hg i k => by
    simp [Derivation.commutator_apply, H g hg, h g hg i k ξ hξ H]
  simpa [Derivation.commutator_apply, hs ξ hξ H] using this

theorem Fields.localise [IsDomain R] (𝒟 : Fields R) (M : Submonoid R) (hM : 0 ∉ M) (S : Type) [CommRing S]
    [Algebra R S] [IsLocalization M S] (x : ConeRepresentation n Γ R) :
    ∃ 𝒟' : Fields S,
      (∀ X μ s, Effaced 𝒟 x X μ s → Effaced 𝒟' (x.push (algebraMap R S)) X μ (algebraMap R S s)) ∧
      ∀ (Λ : Type) [Finite Λ] (ℓ : Λ → Γ), ∀ δ ∈ M, Indep 𝒟 x ℓ δ → Indep 𝒟' (x.push (algebraMap R S)) ℓ 1 :=
  ⟨DeterminantDerivatives.locFields 𝒟 M S, fun _ _ _ => DeterminantDerivatives.effaced_loc S hM, fun _ _ _ _ => DeterminantDerivatives.indep_loc S⟩

theorem Indep.frameDet_ne_zero [IsDomain R] {𝒟 : Fields R} {x : ConeRepresentation n Γ R} {f : Full n → Γ} {δ : R}
    (h : Indep 𝒟 x f δ) (hδ : δ ≠ 0) : frameDet (full x) f ≠ 0 :=
  DeterminantDerivatives.det_ne_zero _ hδ fun i => (h (Matrix.single i i 1)).imp fun _ h => h.2

theorem Indep.reg_ne_zero [IsDomain R] {𝒟 : Fields R} {x : ConeRepresentation n Γ R} {ℓ : Λ → Γ} {δ : R}
    (h : Indep 𝒟 x ℓ δ) (hδ : δ ≠ 0) {w : List Λ} (hw : w.Nodup) (h0 : w ≠ []) :
    (x (w.map ℓ).prod).reg ≠ 0 := by
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil h0
  rw [map_list_prod, List.map_map, List.map_cons, List.prod_cons]
  exact DeterminantDerivatives.reg_ne_zero _ hδ (fun Y => (h Y).imp fun _ h a i k => h.2 a (i, k)) (List.nodup_cons.1 hw).1

end ArtinAllFields.EisensteinLadder
