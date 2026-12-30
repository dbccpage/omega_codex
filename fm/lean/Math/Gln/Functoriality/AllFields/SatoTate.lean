import Gln.Functoriality.AllFields.Statements.Equivalence
import Gln.Functoriality.Bridges.Part03
import Gln.Functoriality.Bridges.Part04
import Gln.Functoriality.Bridges.Top
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace FunctorialityAllFields.SatoTate₂
open TransferCuspidality TransferCuspidality.FirstNonCuspidalPower TransferCuspidality.SymPowerCuspidalityCriterion TransferCuspidality.CuspidalityAssembly CompletedLFunctionTheory.LowRankEquidistribution
variable {F : Type} [Field F] [NumberField F]

theorem generic (tr : TransfersOverField F) {α β : Pl F → ℂ} (hcu : TransferCuspidality.IsCuspidalFamily (two α β)) (hD : ¬ IsDihedral₂ α β) (hT : ¬ IsTetrahedral α β) (hO : ¬ IsOctahedral α β)
    (hI : ¬ IsQuasiIcosahedral α β) : (∀ k, TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k)) ∧ ∀ j, 0 < j → ¬ HasChr α β j := by
  have hk := localIsogenyCalculus_holds
  obtain ⟨R, _, ⟨M⟩⟩ := modAll F tr
  have D : BasedRingDictionary M := representation_family_dictionary F tr R M
  obtain ⟨hchr, hta, tow⟩ := D.tow α β hcu
  have hts : ∀ k, IsTemperedAutomorphic (TransferCuspidality.sym α β k) := fun k => (hk.tena F tr).2.2.2.2.2 α β k hcu
  have co := core R M.B _ _ _ tow
  beta_reduce at co
  obtain ⟨m, h1, -, h3, h4, h5, h6, -, -, -, h10, -, -, -, -, lT⟩ := co
  have top : m = ⊤ := by
    rcases h3 with h | h | h | h | h
    · exact absurd ((D.stw _ hta).1 (h4.2 h)) hD
    · exact absurd ⟨hD, (selfTwist_ad_iff_selfTwist_sym_two hk D hcu hta.2 hchr (hts 2)).2 ((h5 (by rw [h]; norm_num)).2 h)⟩ hT
    · exact absurd ⟨hD, hT, (D.stw _ (hts 3)).1 ((h6 (by rw [h]; norm_num)).2 h)⟩ hO
    · obtain ⟨p, hp, A, -, hrk, hpA, -, -, hS, -⟩ := h10 h
      exact absurd ⟨hD, hT, hO, exists_sym_five_iso_twist_tensor hk tr D hchr hta (hts 5) hp hrk hpA hS⟩ hI
    · exact h
  exact ⟨fun k => (D.cusp _ (hts k)).1 ((h1 k).2 (top ▸ ENat.natCast_lt_top k)),
    fun j hj hch => lT top j hj ((D.hasC _ (hts j)).2 hch)⟩

theorem satoTate_of_transfersOverField (tr : TransfersOverField F) : CompletedLFunctionResults.SatoTate F := by
  intro π α β hUC hD hT hO hI
  have x := localIsogenyCalculus_holds
  obtain ⟨f, hp⟩ : TransferCuspidality.IsCuspidalFamily (two α β) := (AutomorphicRepComparison.IsModerateCuspFunction.famLink AutomorphicRepComparison.checks.2.1 F _).2 ⟨2, π, hUC⟩
  obtain ⟨hall, hno⟩ := generic tr ⟨f, hp⟩ hD hT hO hI
  have hs := (x.ops F).2.1
  have hn : f.n = 2 := (x.dec F).rankU _ _ _ ((x.dec F).rankP f _ hp) (two_rank α β)
  have hU : CyclicBaseChange.Unr f := hp.mono fun v h => ⟨_, h⟩
  have hpv : ∀ᶠ v in cofinite, Sat v f.φ {α v, β v} := hp
  have hu : ∀ᶠ v in cofinite, ∀ a b, Sat v f.φ {a, b} → ({a, b} : Multiset ℂ) = {α v, β v} :=
    hpv.mono fun v h a b h' => hs f v _ _ h' h
  obtain ⟨-, hab, hfull⟩ : CyclicBaseChange.SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f := by
    rcases (forms2 tr f hn hU).1 with h | h | h
    · exact absurd (of_dihedral hs hp h) hD
    · obtain ⟨j, hj, hc⟩ := hasChr_of_bounded (x.dec F) (x.l3 F) hs (fun b hb => ((x.ops F).2.2 b hb).2.1) hp hall h.1
      exact absurd hc (hno j hj)
    · exact h
  refine ⟨fun X Y h0 h1 h2 => dens_congr ?_ (hab X Y h0 h1 h2),
    fun r hr hj e he X Y h0 h1 h2 => dens_congr ?_ (hfull r ⟨hr, fun j => ?_⟩ e he X Y h0 h1 h2)⟩
  · filter_upwards [hpv, hu] with v h u
    constructor
    · rintro ⟨a, b, s, m⟩
      rwa [(pair_eq (u a b s)).1] at m
    · exact fun m => ⟨α v, β v, h, m⟩
  · filter_upwards [hpv, hu] with v h u
    constructor
    · rintro ⟨a, b, s, m, t, ht, m'⟩
      obtain ⟨e1, e2⟩ := pair_eq (u a b s)
      exact ⟨e2 ▸ m, t, ht, e1 ▸ m'⟩
    · rintro ⟨m, t, ht, m'⟩
      exact ⟨α v, β v, h, m, t, ht, m'⟩
  · rw [← hj j]
    constructor
    · intro g
      filter_upwards [g, hu] with v ⟨a, b, s, m⟩ u
      rwa [(pair_eq (u a b s)).2] at m
    · intro g
      filter_upwards [g, hpv] with v m h
      exact ⟨α v, β v, h, m⟩

theorem sT2 (F : Type) [Field F] [NumberField F] (tr : TransfersOverField F) : CompletedLFunctionResults.SatoTate F ∧ CompletedLFunctionResults.TrichotomySatoTateRankTwo F := ⟨satoTate_of_transfersOverField tr, forms2 tr⟩
end FunctorialityAllFields.SatoTate₂
