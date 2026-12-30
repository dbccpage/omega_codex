import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.NumberFieldTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PoleOrder
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.PrimeNumberTheorems
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality
namespace TemperedFormSystem
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg CyclicBaseChange CyclicBaseChange.FieldIsoTransport
variable {F : Type} [Field F] [NumberField F]

theorem bind_univ {ι α β : Type} [Fintype ι] (p : ι → α) (g : α → Multiset β) :
    (Finset.univ.val.map p).bind g = ∑ i, g (p i) := by
  show ((Finset.univ.val.map p).map g).sum = (Finset.univ.val.map fun i => g (p i)).sum
  rw [Multiset.map_map]
  rfl

theorem temperedTensorProducts_of_tensorTransfer (hT : SolubleTowers.TensorProductWithTemperedFactor F) : TemperedTensorProducts F := fun A B hA hB => by
  obtain ⟨fA, -, sA, iA⟩ := RamanujanSelberg.up F A
  obtain ⟨fB, -, sB, iB⟩ := RamanujanSelberg.up F B
  have tA : fA.IsTemperedAtAlmostAllPlaces := by
    filter_upwards [hA] with v h
    exact ⟨_, sA v h.1, h.2⟩
  obtain ⟨S, -, hU, hS, hI⟩ := hT fA fB tA
  have hU' : ∀ i, S.x i = 0 := hU
  choose p hp using fun i => RamanujanSelberg.dnF F (S.f i)
  refine ⟨Finset.univ.val.map p, ?_, fun τ => ?_⟩
  · filter_upwards [hA, hB] with v a b
    obtain ⟨c, hc, e⟩ := hS v _ _ (sA v a.1) (sB v b.1)
    rw [bind_univ]
    simp only [hU', neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id'] at e
    rw [tn, e]
    exact Finset.sum_congr rfl fun i _ => ((hp i).2.1 v _ (hc i)).2
  · obtain ⟨c, hc, e⟩ := hI τ _ _ (iA τ) (iB τ)
    rw [bind_univ]
    simp only [hU', Complex.ofReal_zero, add_zero, Multiset.map_id'] at e
    rw [e]
    exact Finset.sum_congr rfl fun i _ => (hp i).2.2.1 τ _ (hc i)

theorem ops : SatakeTensorDeterminesPairing F ∧ (∃ o : UC F, ∀ᶠ v in cofinite, sat o v = {1}) ∧ (∀ A : UC F,
    (∃ B : UC F, ∀ᶠ v in cofinite, sat B v = (sat A v).map (·⁻¹)) ∧ ∃ B : UC F, ∀ᶠ v in cofinite, sat B v = {(sat A v).prod}) ∧
    StandardLFunctionRegularNonvanishing F := by
  obtain ⟨k, k', _, _, _, s, σ, -⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF F F
  obtain ⟨hP, ⟨ho, hO⟩, hN⟩ := opsK (ArtinSatoTate.pair ArtinSatoTate.poleOrd) k
  obtain ⟨a, hq, hd, hu⟩ := ClauseTransportFieldIso.setup RamanujanSelberg.tr s
  choose d hd using hd
  choose u hu using hu
  have hN' : ∀ v, PlaceNorm₃ k (a v) = PlaceNorm₃ F v := fun v => by
    have := hq v
    unfold q at this
    exact_mod_cast this
  refine ⟨qPair_transport hd hP, ⟨u (UC.one k), ?_⟩, fun A => ⟨?_, ?_⟩, fun A h => ?_⟩
  · filter_upwards [ae_tr a ho, rel_sat (hu (UC.one k))] with v e1 e2
    rw [← e2, e1]
  · obtain ⟨B, hB⟩ := (hO (d A)).1
    refine ⟨u B, ?_⟩
    filter_upwards [ae_tr a hB, rel_sat (hu B), rel_sat (hd A)] with v e1 e2 e3
    rw [← e2, e1, e3]
  · obtain ⟨B, hB⟩ := (hO (d A)).2
    refine ⟨u B, ?_⟩
    filter_upwards [ae_tr a hB, rel_sat (hu B), rel_sat (hd A)] with v e1 e2 e3
    rw [← e2, e1, e3]
  · refine nice_tr hN' (rel_sat (hd A)) 0 (hN (d A) ?_)
    rcases h with h | ⟨hne, r, r0, hr⟩
    · exact Or.inl (by rw [(hd A).hn]; exact h)
    · refine Or.inr ⟨fun hc => hne ?_, r, r0, ae_of_tr a ?_⟩
      · filter_upwards [ae_tr a hc, rel_sat (hd A)] with v e1 e2
        rw [← e2, e1]
      · filter_upwards [hr, rel_sat (hd A)] with v e1 e2
        rw [e2]
        exact e1

theorem sys (hT : TemperedTensorProducts F) (hP : SatakeTensorDeterminesPairing F) (hone : ∃ o : UC F, ∀ᶠ v in cofinite, sat o v = {1}) (hO : ∀ A : UC F,
    (∃ B : UC F, ∀ᶠ v in cofinite, sat B v = (sat A v).map (·⁻¹)) ∧ ∃ B : UC F, ∀ᶠ v in cofinite, sat B v = {(sat A v).prod})
    (hN : StandardLFunctionRegularNonvanishing F) (htempered : ∀ f : Form F, f.n ≤ 6 → Unr f → f.IsTemperedAtAlmostAllPlaces) : Nonempty (Sys F) := by
  obtain ⟨o, ho⟩ := hone
  obtain ⟨R1, -⟩ := RamanujanSelberg.rkL RamanujanSelberg.up F
  have tp : ∀ π : UC F, (∀ᶠ v in cofinite, ∀ z ∈ sat π v, ‖z‖ = 1) → IsTemperedAlmostEverywhere₄ π := fun π h => by
    filter_upwards [h, (R1 π).2.2] with v a b
    exact ⟨b, a⟩
  choose dl hdl using fun A => (hO A).1
  choose dt hdt using fun A => (hO A).2
  have tone : IsTemperedAlmostEverywhere₄ o := tp o (by
    filter_upwards [ho] with v e z hz
    rw [e, Multiset.mem_singleton] at hz
    simp [hz])
  have tdl : ∀ A, IsTemperedAlmostEverywhere₄ A → IsTemperedAlmostEverywhere₄ (dl A) := fun A h => tp _ (by
    filter_upwards [hdl A, h] with v e t z hz
    rw [e] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_inv, t.2 y hy, inv_one])
  have tdt : ∀ A, IsTemperedAlmostEverywhere₄ A → IsTemperedAlmostEverywhere₄ (dt A) := fun A h => tp _ (by
    filter_upwards [hdt A, h] with v e t z hz
    rw [e, Multiset.mem_singleton] at hz
    rw [hz]
    exact norm_prod _ t.2)
  have hten : ∀ A B : {π : UC F // IsTemperedAlmostEverywhere₄ π}, ∃ S : Multiset {π : UC F // IsTemperedAlmostEverywhere₄ π},
      (∀ᶠ v in cofinite, S.bind (fun c => sat c.1 v) = tn (sat A.1 v) (sat B.1 v)) ∧
      ∀ τ, S.bind (fun c => inf c.1 τ) = (inf A.1 τ).bind fun z => (inf B.1 τ).map (z + ·) := fun A B => by
    obtain ⟨S0, h1, h2⟩ := hT A.1 B.1 A.2 B.2
    obtain ⟨S, rfl⟩ := lift (p := IsTemperedAlmostEverywhere₄) S0 fun p hp => tp p (by
      filter_upwards [h1, A.2, B.2] with v e a b z hz
      exact norm_eq_one_of_mem_tensor a.2 b.2 (e ▸ Multiset.mem_bind.2 ⟨p, hp, hz⟩))
    refine ⟨S, ?_, fun τ => ?_⟩
    · simpa only [bind_map'] using h1
    · simpa only [bind_map'] using h2 τ
  choose tt ht1 ht2 using hten
  have uno : ∀ A : UC F, (∀ᶠ v in cofinite, sat A v = {1}) → A = o := fun A hc => by
    have := hP {A} {o} {A} {A} (by
      filter_upwards [hc, ho] with v e1 e2
      simp [e1, e2])
    simpa [prC, Multiset.count_singleton] using this
  exact ⟨{
    C := {π : UC F // IsTemperedAlmostEverywhere₄ π}
    rk := fun A => A.1.1.1
    sa := fun A => sat A.1
    inf := fun A => inf A.1
    one := ⟨o, tone⟩
    dual := fun A => ⟨dl A.1, tdl _ A.2⟩
    det := fun A => ⟨dt A.1, tdt _ A.2⟩
    ten := tt
    pos := fun A => A.1.2.1
    card := fun A => by
      filter_upwards [A.2] with v t
      exact ⟨(R1 A.1).2.1 v t.1, t.2⟩
    cardInfEqRank := fun A τ => (R1 A.1).1 τ
    one_sa := ho
    dual_sa := fun A => hdl A.1
    det_sa := fun A => hdt A.1
    tensor_satake := ht1
    tensorProductInf := ht2
    pair := fun S T S' T' h => by
      have := hP (S.map Subtype.val) (T.map Subtype.val) (S'.map Subtype.val) (T'.map Subtype.val)
        (by simpa only [bind_map'] using h)
      simpa only [countPairing_map_of_injective _ Subtype.val_injective] using this
    nice := fun A h => hN A.1 (h.imp id fun ⟨hne, r⟩ => ⟨fun hc => hne (Subtype.ext (uno A.1 hc)), r⟩)
    up := fun A => by
      obtain ⟨f, h1, h2, h4⟩ := RamanujanSelberg.up F A.1
      exact ⟨f, h1, (R1 A.1).2.2.mono h2, h4⟩
    dn := fun f hf => by
      obtain ⟨π, h1, h2, h4, -, -⟩ := RamanujanSelberg.dnF F f
      refine ⟨⟨π, ?_⟩, h1, fun v a ha => (h2 v a ha).2, h4⟩
      filter_upwards [hf] with v hv
      obtain ⟨a, s, n⟩ := hv
      obtain ⟨p, e⟩ := h2 v a s
      exact ⟨p, fun z hz => n z (e ▸ hz)⟩
    tmp := fun f h5 hu => htempered f (by omega) hu }⟩

theorem nonempty_temperedSystem_of_transfers (h : TransfersOverField F) : Nonempty (Sys F) :=
  sys (temperedTensorProducts_of_tensorTransfer h.1) ops.1 ops.2.1 ops.2.2.1 ops.2.2.2 h.2.2
end TemperedFormSystem
end TransferCuspidality
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TransferCuspidality
theorem tri : TrichotomyWithInfinityType := by
  intro F _ _ hTR f α β hp
  obtain ⟨𝒮⟩ := TemperedFormSystem.nonempty_temperedSystem_of_transfers hTR
  have : Infinite (RamanujanSelberg.Pl F) := CyclicBaseChange.TemperedSystemBasics.infinite_finitePlaces₂
  have hn : f.n = 2 := by
    obtain ⟨v, hv⟩ := hp.exists
    have e := hv.1
    simp [two] at e
    omega
  have hU : CyclicBaseChange.Unr f := hp.mono fun v h => ⟨_, h⟩
  have hTe : f.IsTemperedAtAlmostAllPlaces := hTR.2.2 f (by omega) hU
  obtain ⟨π, hr, hd, hi⟩ := 𝒮.dn f hTe
  have h2 : 𝒮.rk π = 2 := hr.trans hn
  have hsa : ∀ᶠ v in cofinite, 𝒮.sa π v = {α v, β v} := hp.mono fun v h => hd v _ h
  have hsat : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (𝒮.sa π v) := by
    filter_upwards [hp] with v h
    rw [hd v _ h]
    exact h
  rcases CyclicBaseChange.systemTrichotomyOfFusionGraph_holds CyclicBaseChange.fusionGraphTrichotomy_holds CyclicBaseChange.basic F 𝒮 π h2 with ⟨η, h1, hne, ht⟩ | ⟨⟨N, hN, hb⟩, hs⟩ | h3
  · left
    obtain ⟨g, hg, hgs, _⟩ := 𝒮.up η
    refine ⟨g, hg.trans h1, ?_, ?_⟩
    · intro hall
      have hTg : g.IsTemperedAtAlmostAllPlaces := by
        filter_upwards [hgs, 𝒮.card η] with v h3 h4
        exact ⟨_, h3, h4.2⟩
      obtain ⟨A, _, hAd, _⟩ := 𝒮.dn g hTg
      apply hne
      have : ({η} : Multiset 𝒮.C) = {𝒮.one} := by
        refine (CyclicBaseChange.basic F 𝒮).1 _ _ ?_
        filter_upwards [hgs, hall, 𝒮.one_sa] with v a b c
        have e1 := hAd v _ a
        have e2 := hAd v _ b
        simp only [Multiset.singleton_bind]
        rw [c, ← e2, e1]
      simpa using this
    · filter_upwards [hsat, hgs, 𝒮.card η, 𝒮.tensor_satake π η] with v a b c d
      obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (c.1.trans h1)
      refine ⟨_, z, a, hz ▸ b, ?_⟩
      rw [ht, hz, Multiset.singleton_bind] at d
      have d' : 𝒮.sa π v = (𝒮.sa π v).map (z * ·) := by
        conv_lhs => rw [d]
        simp only [CyclicBaseChange.tn, Multiset.map_singleton, Multiset.bind_singleton, mul_comm]
      exact d'.symm
  · right; left
    refine ⟨⟨N, hN, ?_⟩, fun τ s t hl => hs τ s t (hi τ _ hl)⟩
    filter_upwards [hp, hsa, hb] with v a b c
    exact ⟨α v, β v, a, c _ _ b⟩
  · right; right
    intro k
    obtain ⟨σ, -, hσ⟩ := h3 k 0
    obtain ⟨g, -, hg, -⟩ := 𝒮.up σ
    refine ⟨g, ?_⟩
    filter_upwards [hg, hσ, hsa] with v a b c
    rw [b _ _ c] at a
    simp only [zpow_zero, one_mul, Multiset.map_id'] at a
    exact a
end TransferCuspidality
end
end
