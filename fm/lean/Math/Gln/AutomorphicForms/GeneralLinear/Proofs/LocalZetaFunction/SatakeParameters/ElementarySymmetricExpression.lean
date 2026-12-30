import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.LocalLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.BlockTriangularOrbits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeSymmetricPolynomials
open GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction

theorem esT (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem ae {τ : Type} (f : τ → ℂ) (p : MvPolynomial τ ℂ) : MvPolynomial.aeval f p = MvPolynomial.eval f p := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id]

theorem exf (n : ℕ) (β : Multiset ℂ) (h : β.card = n) : ∃ f : Fin n → ℂ, β = Finset.univ.val.map f := by
  induction β using Quotient.inductionOn with
  | _ L =>
    simp at h; subst h
    exact ⟨L.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

theorem ex1 (n i : ℕ) (P : ℂ[X]) : ∃ F : MvPolynomial ℕ ℂ, ∀ β : Multiset ℂ, β.card = n →
    MvPolynomial.eval (fun j => β.esymm j) F = ((β.powersetCard i).map fun I => P.eval I.prod).prod := by
  let G : MvPolynomial (Fin n) ℂ := ∏ I ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
    Polynomial.aeval (∏ x ∈ I, (MvPolynomial.X x : MvPolynomial (Fin n) ℂ)) P
  have hG : G.IsSymmetric := by
    intro e
    simp only [G, map_prod, ← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]
    refine Finset.prod_nbij' (fun I => I.map e.toEmbedding) (fun I => I.map e.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
    · intro I hI; simpa [Finset.mem_powersetCard] using hI
    · intro I hI; simpa [Finset.mem_powersetCard] using hI
    · intro I _; ext x; simp
    · intro I _; ext x; simp
    · intro I _; simp [Finset.prod_map]
  obtain ⟨F0, hF0⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℂ) (n := n) (by simp) ⟨G, hG⟩
  have h1 : MvPolynomial.aeval (fun t : Fin n => MvPolynomial.esymm (Fin n) ℂ (t + 1)) F0 = G := by
    rw [← MvPolynomial.esymmAlgHom_apply, hF0]
  refine ⟨MvPolynomial.rename (fun t : Fin n => (t : ℕ) + 1) F0, fun β hβ => ?_⟩
  obtain ⟨f, rfl⟩ := exf n β hβ
  rw [MvPolynomial.eval_rename]
  have h2 := congrArg (MvPolynomial.aeval f) h1
  rw [MvPolynomial.comp_aeval_apply] at h2
  simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm] at h2
  simp only [G, map_prod, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X] at h2
  rw [Multiset.powersetCard_map, ← Finset.map_val_val_powersetCard, Multiset.map_map, Multiset.map_map]
  rw [ae] at h2
  exact h2

end GeneralLinearForms.Proofs₂.SatakeSymmetricPolynomials
