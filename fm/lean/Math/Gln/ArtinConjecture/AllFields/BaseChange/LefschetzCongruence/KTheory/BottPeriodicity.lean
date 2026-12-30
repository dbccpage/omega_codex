import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.BottPeriodicity.Clutching
namespace ArtinAllFields.ComplexKTheory

theorem bott (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : Function.Bijective fun x : K X × K X =>
    (pull .fst x.1 + pull .fst x.2 * (pull .snd (hopf (Fin 2)) - 1) : K (X × ComplexProjectiveSpace (Fin 2))) := Bott.bijective

end ArtinAllFields.ComplexKTheory
