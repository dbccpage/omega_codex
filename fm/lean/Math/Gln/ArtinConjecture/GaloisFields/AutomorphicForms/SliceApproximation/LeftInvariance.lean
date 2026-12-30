import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.ConstantTerms
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
set_option autoImplicit false
open ArtinGalois.AutomorphicAnalyticInputs IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership

theorem left_inv {k : DworkFamily.St.Fld} [NumberField k] (r : ℕ) (F : RamanujanSelberg.G k r → ℂ) (v : RamanujanSelberg.Pl k)
    (hR : ∀ x ∈ RamanujanSelberg.KO v r, ∀ a, F (a * RamanujanSelberg.finitePlaceEmbedding v x) = F a) (h0 : ∀ a, cpt v a ∉ RamanujanSelberg.KO v r → F a = 0) :
    ∀ x ∈ RamanujanSelberg.KO v r, ∀ a, F (RamanujanSelberg.finitePlaceEmbedding v x * a) = F a := by
  intro x hx a
  by_cases ha : cpt v a ∈ RamanujanSelberg.KO v r
  · have e : RamanujanSelberg.finitePlaceEmbedding v x * a = a * RamanujanSelberg.finitePlaceEmbedding v ((cpt v a)⁻¹ * x * cpt v a) := by
      rw [← ArtinGaloisProofs.ThetaSpectralExpansion.conj_jFin]; group
    rw [e, hR _ ((RamanujanSelberg.KO v r).mul_mem ((RamanujanSelberg.KO v r).mul_mem ((RamanujanSelberg.KO v r).inv_mem ha) hx) ha) a]
  · have h1 : cpt v (RamanujanSelberg.finitePlaceEmbedding v x * a) ∉ RamanujanSelberg.KO v r := by
      rw [map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self]
      intro hc
      have := (RamanujanSelberg.KO v r).mul_mem ((RamanujanSelberg.KO v r).inv_mem hx) hc
      rw [← mul_assoc, inv_mul_cancel, one_mul] at this
      exact ha this
    rw [h0 _ h1, h0 _ ha]

theorem mem_integralGL_of_entries_mem {k : Type} [Field k] [NumberField k] {r : ℕ} (v : RamanujanSelberg.Pl k) (b : GL (Fin r) (v.adicCompletion k))
    (h1 : ∀ i j, b.val i j ∈ v.adicCompletionIntegers k) (h2 : ∀ i j, (b⁻¹).val i j ∈ v.adicCompletionIntegers k) :
    b ∈ RamanujanSelberg.KO v r := by
  let X : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers k) := fun i j => ⟨b.val i j, h1 i j⟩
  let Y : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers k) := fun i j => ⟨(b⁻¹).val i j, h2 i j⟩
  have key : ∀ U V : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers k),
      U.map (v.adicCompletionIntegers k).subtype * V.map (v.adicCompletionIntegers k).subtype = 1 → U * V = 1 := by
    intro U V h
    refine Matrix.map_injective (f := (v.adicCompletionIntegers k).subtype) Subtype.val_injective ?_
    show (U * V).map _ = (1 : Matrix _ _ _).map _
    rw [Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨X, Y, key X Y b.mul_inv, key Y X b.inv_mul⟩, Units.ext rfl⟩

theorem exists_finset_boundedDenominator {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (r R : ℕ) (hR : 0 < R) :
    ∃ S : Finset (RamanujanSelberg.Pl k), ∀ v ∉ S, ∀ a ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceBoundedDenominatorSet (k := k) (r := r) R, cpt v a ∈ RamanujanSelberg.KO v r := by
  have hI : Ideal.span {((R : ℕ) : 𝓞 k)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hR.ne'
  have hfin := Ideal.finite_factors hI
  refine ⟨hfin.toFinset, fun v hv a ha => ?_⟩
  have hv' : ((R : ℕ) : 𝓞 k) ∉ v.asIdeal := fun h => hv (hfin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 h))
  have hval : Valued.v ((R : ℕ) : v.adicCompletion k) = 1 := by
    have e : ((R : ℕ) : v.adicCompletion k) = (((R : ℕ) : k) : v.adicCompletion k) := by
      rw [← map_natCast (algebraMap k (v.adicCompletion k))]; rfl
    have e2 : ((R : ℕ) : k) = algebraMap (𝓞 k) k ((R : ℕ) : 𝓞 k) := (map_natCast _ R).symm
    rw [e, valuedAdicCompletion_eq_valuation', e2, valuation_of_algebraMap, intValuation_eq_one_iff.2 hv']
  have hint : ∀ b : GL (Fin r) (v.adicCompletion k), (∀ i j, Valued.v ((R : v.adicCompletion k) * b.val i j) ≤ 1) →
      ∀ i j, b.val i j ∈ v.adicCompletionIntegers k := by
    intro b hb i j
    have := hb i j
    rw [map_mul, hval, one_mul] at this
    exact this
  refine mem_integralGL_of_entries_mem v (cpt v a) (hint _ fun i j => (ha v i j).1) (hint _ fun i j => ?_)
  rw [← map_inv]; exact (ha v i j).2

end ArtinGaloisProofs.SlicePoincareMembership
