import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.MellinTransforms
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out ClassSubquotientOfProduct)
open AutomorphicComparison (Rp GLv)
open BaseChangeAndInduction.G
namespace InductionLocalClassLemmas
variable {x y : Pt} {ψ : AddChar x.K Circle} {n m N : ℕ}
variable {P Pd : Polynomial ℂ} {ε : ℂ → ℂ}
theorem eq_of_generic_of_support_eq (G : GoodPsi x ψ) {a b : Cl x} (ha : 0 < dm a) (ga : IsGenericClass ψ a) (hb : 0 < dm b) (gb : IsGenericClass ψ b)
    (e : supp b = supp a) : b = a :=
  (AutomorphicTensorProduct.segment_first_statement_holds x ψ a G ha ga).2.2.2 b hb gb e
theorem irreducible_singleton_of_generic {a : Cl x} (h : 0 < dm a) (g : IsGenericClass ψ a) : IrrM ψ {a} := fun L e c q => by
  have : L = [a] := by
    have : (L : Multiset (Cl x)) = ([a] : List (Cl x)) := e
    simpa using this
  subst this
  rw [(LocalHarmonicAnalysis.LinkedSegments.self_aux h).2 c q]; exact g
theorem classRankinSelbergData_mk {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} (h : 0 < dm (cl ρ)) (k : IsGenericClass ψ (cl ρ))
    (h' : 0 < dm (cl ρ')) (k' : IsGenericClass ψ (cl ρ')) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : IsClassRankinSelbergData ψ (cl ρ) (cl ρ') P Pd ε :=
  ⟨n, m, ρ, ρ', irreducibleGeneric_of_generic_class h k, irreducibleGeneric_of_generic_class h' k', rfl, rfl, L⟩
theorem classRankinSelbergData_pull {c : y.K ≃+* x.K} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {a b : Cl x} (q : IsClassRankinSelbergData ψ a b P Pd ε) :
    IsClassRankinSelbergData (AutomorphicRepresentationsGL.Ld.pψ c ψ) (pull c.toRingHom a) (pull c.toRingHom b) P Pd ε := by
  obtain ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩ := q
  obtain ⟨p, g⟩ := generic_class_of_irreducibleGeneric i
  obtain ⟨p', g'⟩ := generic_class_of_irreducibleGeneric i'
  have e : ∀ {n : ℕ} (ρ : Rp (GLv (Fin n) x.v)), pull c.toRingHom (cl ρ) = cl (AutomorphicRepresentationsGL.Ld.pull c ρ) := fun ρ => by
    rw [pull_cl, pullbackRep_eq_pull]
  rw [e, e]
  refine classRankinSelbergData_mk ?_ ?_ ?_ ?_ ((le_pull_iff h).2 L)
  · rw [← e, rank_pull_class h]; exact p
  · rw [← e]; exact generic_pull_class h g
  · rw [← e, rank_pull_class h]; exact p'
  · rw [← e]; exact generic_pull_class h g'
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem classRankinSelbergData_localComponentClass (gl : Glob) (τ : Cusp k (Fin N)) (hN : 0 < N) (v : AutomorphicTensorProduct.Pl k) {a : Cl (ptV k v)} (ha : 0 < dm a)
    (ga : IsGenericClass (ψv v) a) (L : HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) P Pd ε) : IsClassRankinSelbergData (ψv v) (localComponentClass τ v) a P Pd ε := by
  obtain ⟨-, -, -, d, g, -⟩ := gl _ _ τ v hN
  have q := classRankinSelbergData_mk (x := ptV k v) (ψ := ψv v) (ρ := τ.loc v) (ρ' := a.out.2) (by rw [d]; exact hN) g
    (by rw [cl_out]; exact ha) (by rw [cl_out]; exact ga) L
  rwa [cl_out] at q
theorem classRankinSelbergData_cuspForm_pair (gl : Glob) (τ : Cusp k (Fin N)) (hN : 0 < N) (b : Cusp k (Fin m)) (hm : 0 < m) (v : AutomorphicTensorProduct.Pl k)
    (L : HasPairLAndEpsilonFactors (τ.loc v) (b.loc v) (ψv v) P Pd ε) : IsClassRankinSelbergData (ψv v) (localComponentClass τ v) (localComponentClass b v) P Pd ε := by
  obtain ⟨-, -, -, d, g, -⟩ := gl _ _ τ v hN
  obtain ⟨-, -, -, d', g', -⟩ := gl _ _ b v hm
  exact classRankinSelbergData_mk (x := ptV k v) (by rw [d]; exact hN) g (by rw [d']; exact hm) g' L
theorem psi_pull_eq' {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) : AutomorphicRepresentationsGL.Ld.pψ e.symm (ψv v) = ψv w := by
  ext y
  show ((ψv v (e.symm y) : Circle) : ℂ) = ψv w y
  rw [← addChar_isSplitCompletionIso_incl hs (e.symm y), e.apply_symm_apply]
end InductionLocalClassLemmas
end BaseChangeAndInduction
