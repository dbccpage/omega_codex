import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem fib_fin (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (v : Pl k) :
    {w : Pl K | w.under (𝓞 k) = v}.Finite := by
  have h := IsDedekindDomain.primesOver_finite (A := 𝓞 k) v.asIdeal (𝓞 K) 
  refine Set.Finite.of_finite_image (f := fun w : Pl K => w.asIdeal) (h.subset ?_) (fun a _ b _ hab => HeightOneSpectrum.ext hab)
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w.isPrime, ⟨?_⟩⟩
  have hw' : w.under (𝓞 k) = v := hw
  rw [← hw', HeightOneSpectrum.under_asIdeal]

def bd (g : ℂ → Multiset ℂ) : Multiset ℂ →+ Multiset ℂ where
  toFun s := s.bind g
  map_zero' := Multiset.zero_bind _
  map_add' s t := Multiset.add_bind s t g

theorem main : RecurrencesAndSeparation.St_pt → IteratedNthRoots → SystemInductionsInTowers := by
  intro hpt hrr k K L _ _ _ _ _ _ _ _ _ _ b
  funext v
  have hT := (hpt k K).2.2.2 L
  have hset : {u : Pl L | u.under (𝓞 k) = v} = ⋃ w ∈ {w : Pl K | w.under (𝓞 k) = v}, {u : Pl L | u.under (𝓞 K) = w} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, exists_eq_right', ← (hT u).1]
  unfold ind
  rw [hset, finsum_mem_biUnion _ (fib_fin k K v) fun w _ => fib_fin K L w]
  · refine finsum_mem_congr rfl fun w _ => ?_
    show bd _ _ = _
    rw [AddMonoidHom.map_finsum_mem _ _ (fib_fin K L w)]
    refine finsum_mem_congr rfl fun u hu => ?_
    have hu' : u.under (𝓞 K) = w := hu
    show ((b u).bind _).bind _ = _
    rw [Multiset.bind_assoc, (hT u).2, hu']
    refine Multiset.bind_congr fun z _ => ?_
    exact hrr _ _ z ((hpt k K).2.1 w).2 ((hpt K L).2.1 u).2
  · intro w _ w' _ hne
    refine Set.disjoint_left.2 fun u hu hu' => hne ?_
    exact (show u.under (𝓞 K) = w from hu).symm.trans hu'

end GeneralLinearForms.Proofs₂.IteratedInduction
