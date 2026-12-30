import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.UnitaryWeightModel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter ArtinSoluble ArtinSoluble.Z Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FormCohomologyOccurrence
open ArtinGalois.ZCoh ArtinGalois.GLnCohomologyOccurrence

theorem cm_ex : ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), IsCMField k := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qb) (show 0 < 2 by norm_num)
  have hint : IsIntegral ℚ i := IsIntegral.of_pow (show 0 < 2 by norm_num) (hi ▸ isIntegral_one.neg)
  have := IntermediateField.adjoin.finiteDimensional hint
  let k : CharactersWithLocalConditions.Fld := IntermediateField.adjoin ℚ {i}
  have : FiniteDimensional ℚ k := this
  have nf : NumberField k := ⟨⟩
  let j : k := ⟨i, IntermediateField.mem_adjoin_simple_self ℚ i⟩
  have hj : j ^ 2 = -1 := Subtype.ext hi
  have tc : IsTotallyComplex k := ⟨fun v => by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hr
    have h1 := congrArg (InfinitePlace.embedding_of_isReal hr) hj
    rw [map_pow, map_neg, map_one] at h1
    nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal hr j)]⟩
  have h2 : Module.finrank ℚ k = 2 := by
    have hle : Module.finrank ℚ k ≤ 2 := by
      rw [IntermediateField.adjoin.finrank hint]
      have hd : minpoly ℚ i ∣ (X ^ 2 + 1 : ℚ[X]) := minpoly.dvd _ _ (by simp [hi])
      have h0 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      exact (natDegree_le_of_dvd hd (fun h => by simp [h] at h0)).trans h0.le
    have := IsTotallyComplex.finrank (K := k)
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    omega
  have : Algebra.IsQuadraticExtension ℚ k := ⟨h2⟩
  exact ⟨k, nf, IsCMField.ofCMExtension ℚ k⟩

theorem card_weights (π : Form) (s : π.K →+* ℂ) : (π.weights s).card = π.f.n := by
  obtain ⟨ψ, -, -, h⟩ := π.inf s
  simpa using RamanujanSelberg.ParameterCardinality.inf_card h

theorem asc_eq (π : Form) (s : π.K →+* ℂ) (j : Fin π.f.n) :
    asc π s j = (π.weights s).orderEmbOfFin (card_weights π s) j := by
  have hj : j.val < ((π.weights s).sort (· ≤ ·)).length := by simpa [card_weights] using j.isLt
  rw [asc, List.getD_eq_getElem _ _ hj]
  rfl

theorem wt_anti (π : Form) (s : π.K →+* ℂ) : Antitone (wtOf π s) := by
  intro a b hab
  rcases hab.lt_or_eq with h | h
  · have key : ∀ a b : Fin π.f.n, a ≤ b → asc π s a + (b.val : ℤ) - a.val ≤ asc π s b := by
      intro a b
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      intro hab
      replace hab : a ≤ b := hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have h1 := ih (by omega)
        have h2 : asc π s ⟨m, by omega⟩ < asc π s ⟨m + 1, hb⟩ := by
          rw [asc_eq π s ⟨m, by omega⟩, asc_eq π s ⟨m + 1, hb⟩]
          exact OrderEmbedding.strictMono _ (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))
        push_cast at h1 ⊢
        omega
    have := key a b hab
    simp only [wtOf]
    omega
  · rw [h]

theorem map_asc (π : Form) (s : π.K →+* ℂ) :
    (Finset.univ : Finset (Fin π.f.n)).val.map (fun j : Fin π.f.n => asc π s j) = (π.weights s).val := by
  rw [← Finset.map_orderEmbOfFin_univ (π.weights s) (card_weights π s), Finset.map_val]
  exact Multiset.map_congr rfl fun j _ => asc_eq π s j

theorem wt_is (π : Form) (s : π.K →+* ℂ) :
    ((Finset.univ : Finset (Fin π.f.n)).val.map fun j : Fin π.f.n =>
      ((-wtOf π s j + j.val - ((π.f.n : ℤ) - 1) / 2 : ℤ) : ℂ) - π.x) =
    (π.weights s).val.map fun k : ℤ => (k : ℂ) - π.x := by
  rw [← map_asc π s, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, wtOf]
  congr 2
  omega

theorem rep_ex (π : Form) [IsTotallyComplex π.K] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (σ : Representation ℂ (GL (Fin π.f.n) π.K) V),
      ArtinGalois.RCt.IsWt (wtOf π) σ := by
  obtain ⟨F₀, _, _⟩ := cm_ex
  choose d ξ hξ using fun σ => AutomorphicCohomology.HighestWeightExistenceProof.highestWeightExistence_holds F₀ π.f.n (wtOf π σ) π.f.pos (wt_anti π σ)
  let l : ArtinGalois.RCt.WeightWithModels π.K π.f.n := ⟨wtOf π, wt_anti π, fun i => d (AutomorphicRepresentationsGL.coE i), fun i => d (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)),
    fun i => ξ _, fun i => ξ _, fun i => hξ _, fun i => hξ _⟩
  obtain ⟨W, -, hW⟩ := ArtinGaloisProofs.TotallyComplexHighestWeight.first l
  exact ⟨_, inferInstance, inferInstance, AutomorphicCohomology.matRep W, ArtinGaloisProofs.ParameterInduction.isWt_of l W hW⟩

end ArtinGaloisProofs.FormCohomologyOccurrence
