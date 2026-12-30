import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.CoheightDimension

theorem finite_of_radical' {A S : Type} [CommRing A] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (I : Ideal A) [IsAdicComplete I A] (g : A →+* S)
    (h : (I.map g).radical = maximalIdeal S) {k : ℕ} (w : Fin k → S)
    (hs : ∀ s : S, ∃ a : Fin k → A, s - ∑ j, g (a j) * w j ∈ maximalIdeal S) : g.Finite := by
  let _ := g.toAlgebra
  have key : ∀ n : ℕ, ∃ N : Submodule A S, N.FG ∧ ∀ s, ∃ t ∈ N, s - t ∈ maximalIdeal S ^ n := fun n => by
    induction n with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | succ n ih =>
      obtain ⟨N, hN, ih⟩ := ih
      obtain ⟨r, v, hv⟩ :=
        Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal S ^ n))
      refine ⟨N ⊔ Submodule.span A (Set.range fun ij : Fin r × Fin k => w ij.2 * v ij.1),
        hN.sup (Submodule.fg_span (Set.finite_range _)), fun s => ?_⟩
      obtain ⟨t, ht, h⟩ := ih s
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 (hv ▸ h)
      choose a ha using fun i => hs (c i)
      refine ⟨t + ∑ ij : Fin r × Fin k, a ij.1 ij.2 • (w ij.2 * v ij.1),
        Submodule.add_mem_sup ht (Submodule.sum_mem _ fun ij _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)), ?_⟩
      have e : s - (t + ∑ ij : Fin r × Fin k, a ij.1 ij.2 • (w ij.2 * v ij.1)) =
          ∑ i, (c i - ∑ j, g (a i j) * w j) * v i := by
        rw [← sub_sub, ← hc, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_mul, Finset.sum_mul, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        ring
      rw [e, pow_succ']
      exact sum_mem fun i _ => Ideal.mul_mem_mul (ha i) (hv ▸ Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h.ge (IsNoetherian.noetherian _)
  obtain ⟨N, hN, hN'⟩ := key n
  have : IsHausdorff I S := IsHausdorff.of_map (J := maximalIdeal S) (Ideal.le_radical.trans h.le)
  refine ⟨(ArtinSoluble.CA.eq_top_of_complete I hN (eq_top_iff.2 fun s _ => ?_)) ▸ hN⟩
  obtain ⟨t, ht, h⟩ := hN' s
  rw [Ideal.smul_top_eq_map]
  exact Submodule.mem_sup.2 ⟨t, ht, _, hn h, by ring⟩

theorem isCompleteNoetherianLocal_coefficientRing (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] : ArtinSoluble.CA.IsCNL O :=
  ArtinSoluble.CA.isCNL_of_finite_of_isLocalRing (algebraMap ℤ_[p] O) (RingHom.finite_algebraMap.2 inferInstance)

end ArtinGaloisProofs.CoheightDimension
