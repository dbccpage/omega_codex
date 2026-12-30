import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.IsobaricSums.Flattening
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.EulerSums
import Gln.AutomorphicForms.GeneralLinear.InducedParameters.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_hlI
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransferIsobaricSums GeneralLinearForms.Proofs₂.TemperedAtInfinityProof

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem inv_le (herm : RankinSelbergIntegrals.St_herm) {F : Type} [Field F] [NumberField F] [AdeleTopologyProperties F] {T : Finset (Pl F)} {a : Sys F} {l} (f : Form F) (h : Par f T a) (V : CayleyRelation.HasVectorWithParameters T a l) :
    ∀ u ∉ T, ∀ z ∈ a u, ‖z⁻¹‖ ≤ q u := fun u hu z hz => by
  have : (conj z)⁻¹ ∈ a u := by rw [← herm F f u _ (h u hu)]; exact Multiset.mem_map_of_mem _ hz
  have h := CayleyEulerProducts.norm_param_le_residueCard_of_vw V u hu _ this
  rwa [norm_inv, RCLike.norm_conj, ← norm_inv] at h

theorem same_of {F : Type} [Field F] [NumberField F] {T : Finset (Pl F)} {a : Sys F} (f : Form F) (h : Par f T a) : Same f f :=
  T.eventually_cofinite_notMem.mono fun v hv => ⟨_, h v hv, h v hv⟩

theorem sums (adl : AdelicAnalysis.AdelesLocallyCompact) (hup : NumberFieldPlaces.St_up) (hdch : DeepCharacters.HighlyRamifiedCharacterFamily) (hgjb : CayleyRelation.GodementJacquetTestFunction) (hHH : CayleyRelation.EulerProductFunctionsFarRight) (hrel : CayleyRelation.St_rel) (hkey : CayleyRelation.St_key) (sets : CayleyRelation.St_sets) (cL : WhittakerExponentBound.St_cL)
    (cIv : WhittakerExponentBound.St_cIv) (vw : GlobalArchimedeanVectors.ArchimedeanVectorProperty) (herm : RankinSelbergIntegrals.St_herm) (ui : GodementJacquet.WeakInductionHasNoShift) (f : Form K) (β : Sys K) (l : (K →+* ℂ) → Multiset ℂ) (hf : ∀ᶠ w in cofinite, Sat w f.φ (β w))
    (hl : ∀ σ, HasInfinitesimalCharacter σ f.φ (l σ)) (L) (h : HasIsobaricInfinitesimalCharacter₂ (WhittakerExponentBound.ind K β : Sys k) L) : ∑ τ, L τ = ∑ σ, l σ := by
  have := adl k
  have := adl K
  obtain ⟨r, g, c, l', x, a1, a2, a3, rfl⟩ := dec h
  have a4 := (eventually_all.2 a1).and a3
  have hfb := eventually_cofinite.1 hf
  have hYf := eventually_cofinite.1 a4
  obtain ⟨M₀, T, T', hEx, hEx', hOv, hBk, hBK⟩ := sets k K hYf.toFinset hfb.toFinset
  have hβ : Par f T' β := fun u hu => not_not.1 fun h => hu (hBK (hfb.mem_toFinset.2 h))
  have hc := fun v (hv : v ∉ T) => not_not.1 fun h => hv (hBk (hYf.mem_toFinset.2 h))
  have h0 := ui k K f T' β (Finset.univ.val.map fun i => (-x i, g i, c i)) T hβ (fun p hp => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    exact fun v hv => (hc v hv).1 i) (a3.mono fun v hv => by unfold GodementJacquet.shiftedSatakeUnion; rw [bind_map_univ_eq_sum]; exact hv.symm)
  have hx : ∀ i, x i = 0 := fun i => neg_eq_zero.1 (h0 _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i)))
  have hs : ∀ v ∉ T, (WhittakerExponentBound.ind K β : Sys k) v = ∑ i, c i v := fun v hv => by simp [(hc v hv).2, hx]
  have V := vw K f T' β l hβ fun σ => ⟨f, same_of f hβ, hl σ⟩
  have V' := fun i => vw k (g i) T (c i) (l' i) (fun u hu => (hc u hu).1 i) fun σ => ⟨g i, same_of (T := T) _ fun u hu => (hc u hu).1 i, a2 i σ⟩
  obtain ⟨j1, p1⟩ := CayleyEulerProducts.pack hgjb hHH hrel M₀ T' β l hEx' V (inv_le herm f hβ V)
  choose jj pj using fun i => CayleyEulerProducts.pack hgjb hHH hrel M₀ T (c i) (l' i) hEx (V' i) (inv_le herm (g i) (fun u hu => (hc u hu).1 i) (V' i))
  obtain ⟨Js, ⟨χ, hχm⟩, hD, -⟩ := hdch M₀ (max j1 (max 2 (Finset.univ.sup jj))) hEx.1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hχ := hD χ hχm
  obtain ⟨H1, H1', a1, R1⟩ := p1 _ (le_max_left _ _) χ hχ
  choose Hj Hj' aj Rj using fun j => pj j _ (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_trans (le_max_right _ _) (le_max_right _ _))) χ hχ
  have hdc := CayleyEulerProducts.dirichletChar_eq_restriction hup k K χ
  have hdci : (fun u : Pl K => (DeepCharacters.dc χ u : ℂ)⁻¹) = characterBaseChange K (fun u : Pl k => (DeepCharacters.dc χ u : ℂ)⁻¹) := by
    funext w; rw [hdc]; simp [characterBaseChange, inv_pow]
  have hs' : ∀ v ∉ T, (WhittakerExponentBound.ind K (GammaMultiplicativity.iv β) : Sys k) v = ∑ i, GammaMultiplicativity.iv (c i) v := fun v hv => by
    rw [← cIv k K β]
    simp only [GammaMultiplicativity.iv]
    rw [← multiset_map_sum_distrib, hs v hv]
  have key := hkey Unit (Fin r) (fun _ => H1) (fun _ => H1') (fun _ => ∑ σ, l σ) Hj Hj' (fun j => ∑ σ, l' j σ) 2 (fun _ => R1) Rj fun s h => by
    simp only [Finset.univ_unique, Finset.prod_singleton]
    exact ⟨lr_sum hs (cL k K T T' β _ s _ hOv (hdc ▸ (a1 s h).1)) fun j => (aj j s h).1,
      lr_sum hs' (cL k K T T' _ _ s _ hOv (hdci ▸ (a1 s h).2.2.1)) fun j => (aj j s h).2.2.1, (a1 s h).2.1, (a1 s h).2.2.2⟩
  simp only [Finset.univ_unique, Finset.sum_singleton] at key
  rw [key, Finset.sum_comm]
  simp [hx]

theorem ev_fib {p : Pl K → Prop} (h : ∀ᶠ w in cofinite, p w) : ∀ᶠ v : Pl k in cofinite, ∀ w : Pl K, w.under (𝓞 k) = v → p w := by
  refine eventually_cofinite.2 (((eventually_cofinite.1 h).image fun w => w.under (𝓞 k)).subset fun v hv => ?_)
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, h1, h2⟩ := hv
  exact ⟨w, h2, h1⟩

theorem und (hup : NumberFieldPlaces.St_up) : Tendsto (fun w : Pl K => w.under (𝓞 k)) cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton fun v => by
  obtain ⟨S', hS'⟩ := (hup k K).1 {v}
  exact S'.finite_toSet.subset fun w hw => Finset.mem_coe.2 ((hS' w).2 (Finset.mem_singleton.2 hw))

theorem heckeCharacter_value_ne_zero (chr : AdelicAnalysis.St_char) {F : Type} [Field F] [NumberField F] {κ : Pl F → ℂ} {s} (h : IsUnramifiedCharacterData κ s) (v : Pl F) : κ v ≠ 0 := fun e => by
  obtain ⟨θ, -, h, -⟩ := h
  obtain ⟨η, -, -, c⟩ := (chr F).1 θ
  have := (c v _ (h v)).2
  simp [e] at this

theorem tensor_singleton (a : Multiset ℂ) (e : ℂ) : ten a {e} = a.map (· * e) := by simp [ten, Multiset.bind_singleton]

theorem fib_sum (A : (K →+* ℂ) → Multiset ℂ) : ∑ τ : k →+* ℂ, ∑ τ' with τ'.comp (algebraMap k K) = τ, A τ' = ∑ τ', A τ' :=
  Finset.sum_fiberwise _ _ _

end GeneralLinearForms.Proofs₂.ExactTransfers_hlI
