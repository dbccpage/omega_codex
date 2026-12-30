import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.LocalEvaluation
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem isClosed_coefIntegers (c : Coef B) : IsClosed (Oof B c.Ep : Set (Ql B.p)) :=
  haveI := c.fin
  (ArtinGaloisProofs.F8R_O.compact_Oof c.Ep).isClosed

theorem nat_inv {m : ℕ} (h : ‖(m : Ql B.p)‖ = 1) : (m : Ql B.p)⁻¹ ∈ Oof B c.Ep :=
  ArtinGaloisProofs.F8R_O.mem_Oof.2 ⟨inv_mem (natCast_mem c.Ep m), by rw [norm_inv, h, inv_one]⟩

theorem weightPoint_mem_integers {χ : Arith D} {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hδ : χ.δ = 1) (hμO : ∀ g, (χ.μ g : Ql B.p) ∈ Oof B c.Ep)
    (hf : EvSr χ f) (z : WeightDiamondIwasawaAlgebra D c) : f z ∈ Oof B c.Ep := by
  rw [← SetLike.mem_coe, ← (isClosed_coefIntegers c).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (ArtinGaloisProofs.AnchorFamilyExistence.inv_p_lt_one (B := B))
  obtain ⟨U, hU⟩ := hf.2.2 k
  obtain ⟨z', h1, h2⟩ := ArtinGaloisProofs.AnchorFamilyExistence.decomp U z
  refine ⟨f z', ?_, ?_⟩
  · clear h1
    induction h2 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [show f (ArtinSoluble.Iwasawa.of c.O g) = _ from hf.2.1 g, hδ, MonoidHom.one_apply, Units.val_one, mul_one]
      exact hμO _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [ArtinGaloisProofs.AnchorFamilyExistence.weightRingEvaluation_smul hf]; exact mul_mem a.2 hx
  · rw [dist_eq_norm, ← map_sub]
    exact (hU _ h1).trans_lt hk

theorem esymm_pow_mem (R : Subring ℂ) (a : Multiset ℂ) (h : ∀ i, 0 < i → i ≤ a.card → a.esymm i ∈ R) (f i : ℕ) :
    (a.map (· ^ f)).esymm i ∈ R := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = a := ⟨a.toList, a.coe_toList⟩
  set n := l.length
  have e : (l : Multiset ℂ) = Finset.univ.val.map l.get := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [e, Multiset.map_map]
  let P : MvPolynomial (Fin n) ℤ := MvPolynomial.expand f (MvPolynomial.esymm (Fin n) ℤ i)
  have hP : P.IsSymmetric := fun σ => by
    show MvPolynomial.rename σ (MvPolynomial.expand f _) = _
    rw [MvPolynomial.rename_expand, MvPolynomial.esymm_isSymmetric (Fin n) ℤ i σ]
  obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℤ) (n := n) (by simp) ⟨P, hP⟩
  have hQ' : MvPolynomial.aeval (fun j : Fin n => MvPolynomial.esymm (Fin n) ℤ (j + 1)) Q = P := by
    rw [← MvPolynomial.esymmAlgHom_apply, hQ]
  have hev : MvPolynomial.aeval l.get P = (Finset.univ.val.map ((fun x => x ^ f) ∘ l.get)).esymm i := by
    rw [MvPolynomial.aeval_expand, MvPolynomial.aeval_esymm_eq_multiset_esymm]
    rfl
  rw [← hev, ← hQ', ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  clear hQ hQ'
  induction Q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine mul_mem hp ?_
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← e]
    exact h _ (Nat.succ_pos _) (Nat.succ_le_of_lt (j.2.trans_le (le_of_eq (Multiset.coe_card l).symm)))

end ArtinGaloisProofs.BaseChangeFamilyExistence
