import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.ExistenceFromRamanujan

open NumberField Filter RamanujanSelberg
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

variable (H : ∀ n, RamanujanBound.Statement.Ramanujan n) (t : AdelicTransferComparison.Transfers)

include H in
theorem unr_of : Unr := fun k _ _ => UnderRamanujan.unr (h := ⟨H⟩) k

include t in
theorem prods_of : Prods := (UnderRamanujan.weak (AdelicTransferComparison.ofTransfers AdelicTransferComparison.cusps t)).1

include H t

theorem halfIntegral_exponents_gaussianField : HalfIntegralAtInfinity GaussianRationalField :=
  have : UnderRamanujan.RamH := ⟨H⟩
  have h := AdelicTransferComparison.ofTransfers AdelicTransferComparison.cusps t
  have ⟨p, w⟩ := UnderRamanujan.weak h
  have hw : WPr ℚ := fun c d hc hd => ((h ℚ).1 c d).imp fun _ hY => (hc.and hd).mono fun v ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb, hY v a b ha hb⟩
  Main.Top.s_GlobalArchimedeanVectors_temperedAtInfinityOfWeakInduction ℚ GaussianRationalField (w ℚ GaussianRationalField).1 (UnderRamanujan.halfIntegral_exponents_rat
    (fun K _ _ => ⟨fun L _ _ _ _ _ => ⟨(w K L).2, fun M _ _ _ _ _ => ⟨(w L M).2, fun N _ _ _ _ _ => (w M N).2⟩⟩, fun _ S _ => p K S⟩) hw w h)

theorem exFin_of : ExFin := by
  have : UnderRamanujan.RamH := ⟨H⟩
  have h := AdelicTransferComparison.ofTransfers AdelicTransferComparison.cusps t
  have w := (UnderRamanujan.weak h).2
  refine ⟨fun K _ _ => UnderRamanujan.inverseRootRules_of_weakInduction₂ (w ℚ K).1 ((h ℚ).2 K).2, fun K _ _ => ⟨(w ℚ K).1, fun f e => ?_⟩⟩
  obtain ⟨Y, s⟩ := ((h ℚ).2 K).2 f
  have := (Main.Top.numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v, a, ha⟩ := ((UnderRamanujan.degs K).up _ e).exists
  refine ⟨Y, ?_, UnderRamanujan.unitary (s v a ha) fun z hz => ?_, s⟩
  · obtain ⟨b, hb, eb⟩ := s v a ha
    have k := congrArg Multiset.card eb
    rw [Multiset.card_map, ha.1, Multiset.card_sum] at k
    refine (Finset.sum_congr rfl fun i _ => ?_).trans k.symm
    rw [Multiset.card_map]
    exact (hb i).1.symm
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, UnderRamanujan.unr ℚ f _ a ha y hy, one_pow]

end UnramifiedPlaces.PotentialAutomorphy
