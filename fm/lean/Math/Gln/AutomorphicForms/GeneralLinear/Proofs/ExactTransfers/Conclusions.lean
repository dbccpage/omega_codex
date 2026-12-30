import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.Conclusions
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SolubleExtensions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_ends
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_ends

theorem mainA : WhittakerExponentBound.St_cS → ProductsFromTransfers.St_Ev → SatakeUniqueness.SatakeParametersUnique₂ → WhittakerExponentBound.St_t10 → RecurrencesAndSeparation.St_M → TemperedEverywhere.ExponentBoundOfWeakInduction → GlobalArchimedeanVectors.TemperedAtInfinityOfWeakInduction → TemperedEverywhere.St_EvA → ExactTransfers.ExactTransferImplications → ExactTransfers.WeakTransfersAreExact → ExactTransfers.AdditivityOfAdditiveExponents → ExactTransfers.St_addG → ExactTransfers.InfinitesimalAdditivityDescent → ExactTransfers.GaloisLiftInfinitesimalCharacters → ExactTransfers.AllFieldsExactTransfer := by
  intro cS Ev sU t10 cM t1 ti evA pl c16 aS aG aD hlG h0 hT hS hE
  have tow := Ev h0 (fun _ _ _ => True) ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩ hE
  have hw : ∀ (K : Type) [Field K] [NumberField K], WPr K := fun K _ _ => wpr fun S => by
    obtain ⟨N, S₁, _, h1, -, -, h2, -⟩ := sets cS K K S ∅
    exact ⟨S₁, h1, tow.2.1 K trivial N S₁ h2⟩
  have hi : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakInduction k K := fun k K _ _ _ _ _ f S b hb => by
    obtain ⟨N, S₁, S₂, -, h1, -, h2, h3⟩ := sets cS k K ∅ S
    obtain ⟨Y, hY⟩ := (hE k K trivial trivial N S₁ S₂ h2 h3).2 f b fun v hv => hb v fun e => hv (h1 e)
    exact ⟨Y, S₁.eventually_cofinite_notMem.mono hY⟩
  have hl : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakBaseChange k K := fun k K _ _ _ _ _ f hf => by
    obtain ⟨S, a, ha⟩ := par f hf
    obtain ⟨N, S₁, S₂, h1, -, hO, h2, h3⟩ := sets cS k K S ∅
    have ha' : Par f S₁ a := fun v hv => ha v fun e => hv (h1 e)
    obtain ⟨Y, hY⟩ := (hE k K trivial trivial N S₁ S₂ h2 h3).1 f a ha'
    refine ⟨Y, S₂.eventually_cofinite_notMem.mono fun w hw a' h' => ?_⟩
    rw [sU k f _ _ _ h' (ha' _ fun e => hw ((hO w).2 e))]
    exact hY w hw
  have aQ := aS ℚ (hS ℚ)
  have ad : ∀ (K : Type) [Field K] [NumberField K], InfinitesimalCharactersAdd K := fun K _ _ => by
    obtain ⟨M, _, _, a, hG, ⟨g⟩, -⟩ := cM ℚ K
    exact @aD K M _ _ _ _ g.toRingHom.toAlgebra (hlG ℚ K M (hw ℚ) aQ (hi ℚ K) (hi ℚ M) (hl ℚ M) (fun g => @hl K M _ _ _ _ g.toRingHom.toAlgebra) g) (hw M) (aG ℚ M (hw ℚ) aQ (hi ℚ M) (hw M))
  have p := fun (K : Type) [Field K] [NumberField K] => (pl K (hw K) (t1 ℚ K (hi ℚ K) fun v f δ α => t10 h0 ℚ v f δ α) (ti ℚ K (hi ℚ K) (hT ℚ))).2.2 (ad K)
  refine ⟨fun k _ _ => ⟨p k, fun K _ _ _ => ⟨(c16 k K (hi k K)).1, (c16 k K (hi k K)).2 (hw k) (ad k) (hl k K)⟩⟩, fun k₀ _ _ h k _ _ => ?_⟩
  have t := (evA h0 hT hE).2 k₀ h k
  exact ⟨t, (p k).2.2.2.2.2 fun n f _ hf => hf.mono fun v ⟨a, ha⟩ => ⟨a, ha, (t f).2.2.2.1 v a ha⟩⟩

theorem wi (sU : SatakeUniqueness.SatakeParametersUnique₂) {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (h : WeakTransferTowers.HasWeakInductions k K) : WeakInduction k K := by
  intro f S b hb
  obtain ⟨Y, b', h1, h2⟩ := h f (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hb v hv⟩)
  have e : ∀ᶠ w in cofinite, b' w = b w := (h1.and S.eventually_cofinite_notMem).mono fun w ⟨p, r⟩ => sU K f w _ _ p (hb w r)
  have e' : ∀ᶠ v : Pl k in cofinite, ∀ w : Pl K, w.under (𝓞 k) = v → b' w = b w :=
    (Set.Finite.image (fun w : Pl K => w.under (𝓞 k)) e).subset fun v hv => by
      by_contra hn
      exact hv fun w hw => by_contra fun h' => hn ⟨w, h', hw⟩
  refine ⟨Y, (h2.and e').mono fun v ⟨p, r⟩ => ?_⟩
  convert p using 1
  exact finsum_mem_congr rfl fun w hw => by rw [r w hw]

theorem mainR : SatakeUniqueness.SatakeParametersUnique₂ → WhittakerExponentBound.St_t10 → WhittakerExponentBound.CMFieldGaloisOverTotallyReal → SolubleTowerLemmas.St_q2 → ProductsFromTransfers.St_hLI → SaturatedPlaceSets.St_sat → TemperedEverywhere.ExponentBoundOfWeakInduction → GlobalArchimedeanVectors.TemperedAtInfinityOfWeakInduction → ExactTransfers.ExactTransferImplications → ExactTransfers.WeakTransfersAreExact → ExactTransfers.AdditivityOfAdditiveExponents → ExactTransfers.St_addG → ExactTransfers.SolubleTowerExactTransfer := by
  intro sU t10 cKG q2 hLI sat t1 ti pl c16 aS aG ⟨h0, hA, hL, hT, hS⟩ k _ _ hk
  have hw : ∀ (K : Type) [Field K] [NumberField K], Reach K → WPr K := fun K _ _ hK => wpr fun S => by
    obtain ⟨S', h1, h2⟩ := sat K S
    exact ⟨S', h1, (h0 K).2 hK S' h2⟩
  let C : ∀ (k : Type) [Field k] [NumberField k], Prop := fun k _ _ => Reach k ∧ WhittakerExponentBound.T1F k ∧ HalfIntegralAtInfinity k ∧ InfinitesimalCharactersAdd k
  have up : ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L], Group.IsSolvable Gal(L/k) → C k → C L := by
    intro k L _ _ _ _ _ _ hs hx
    obtain ⟨r, -, hi⟩ := hLI hA hL k L hx.1 hs
    exact ⟨r, t1 k L (wi sU hi) hx.2.1, ti k L (wi sU hi) hx.2.2.1, aG k L (hw k hx.1) hx.2.2.2 (wi sU hi) (hw L r)⟩
  have tr : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], C k := fun k _ _ h => ⟨fun _ h1 _ => h1 k (Or.inl h), fun v f δ α => t10 h0 k v f δ α, hT k, aS k (hS k)⟩
  have hC : C k := hk C (fun k _ _ hk => hk.elim (fun _ => tr k) fun _ => by
    obtain ⟨k0, _, _, _, _, hG, h2⟩ := cKG k
    exact up k0 k (q2 k0 k h2).2 (tr k0)) up
  refine ⟨(pl k (hw k hk) hC.2.1 hC.2.2.1).2.2 hC.2.2.2, fun K _ _ _ _ hs => ?_⟩
  obtain ⟨-, hl, hi⟩ := hLI hA hL k K hk hs
  refine ⟨(c16 k K (wi sU hi)).1, (c16 k K (wi sU hi)).2 (hw k hk) hC.2.2.2 fun f hf => ?_⟩
  obtain ⟨D, hD⟩ := hl f hf
  exact ⟨D, hD.mono fun w ⟨a, h1, h2⟩ a' h' => sU k f _ _ _ h1 h' ▸ h2⟩

end GeneralLinearForms.Proofs₂.ExactTransfers_ends
