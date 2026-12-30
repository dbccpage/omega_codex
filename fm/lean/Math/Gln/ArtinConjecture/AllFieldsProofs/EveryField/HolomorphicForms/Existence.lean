import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Frame
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Cramer
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.FarTwists
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.IwasawaIndependence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.CentreBound
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.CoboundaryVanishing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Λ →+* C}

theorem exists_forms' (𝔈 : Curve p) (γ : Path 𝒯 t C m) (pt : IsPoint ι) {r : MatRep K.fixingSubgroup (Fin N) Λ} {w 𝔰} (cont : r.Cont Λ)
    (one : ∀ g i k, (r g - 1) i k ∈ maximalIdeal Λ)
    (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (two : 2 ≤ N) (hi : High t m w) (v2 : V2 (r.map ι) ⊤ (w 0 - w ⊤)) (cp : IsComp t m 𝔰 (w 0))
    (e : ∀ s, γ.χ (𝒯.π (weilToGalois s)) * ι (r (weilToGalois s) ⊤ ⊤) = algebraMap _ C (Blk.mono (m · + w ⊤) (recip s)))
    (card : 2 * Fintype.card σ = Module.finrank ℚ_[p] K * N) : ∃ c : σ → _, (∀ i, γ.IsLim 𝔈 (r.map ι) (c i)) ∧ IsCond (γ.tay pt) (locTw 𝒯.π r) c ∧
      grRank (ctr (γ.tay pt)) (locTw 𝒯.π r) (fun i => (c i).map PowerSeries.constantCoeff) ⊤ ≤ Module.finrank ℚ_[p] K / 2 ∧
      ∀ (k : Type) [Field k] (f : C⟦X⟧ →+* k), Function.Injective f →
        ∀ i, grRank (f.comp (γ.tay pt)) (locTw 𝒯.π r) (fun i => (c i).map f) i ≤ Module.finrank ℚ_[p] K / 2 + 1 := by
  classical
  obtain ⟨Fr⟩ := frame_nonempty (p := p) K
  obtain ⟨E, hE, hind⟩ := exists_exps (t := t) (m := m) 𝒯 Fr o hi
  have ind : ∀ (a : cmType K t × Fin N → C) v, (∀ g, ∑ k, a k • E γ.χ k g = cob (𝒯 := 𝒯) (r.map ι) γ.χ v g) → a = 0 :=
    fun a v hav => hind 0 ⊤ 𝔰 γ (fun k => ⟨anti.antitone le_top, anti.antitone (by simp)⟩) v2 cp e a v fun g => by rw [hav g]; simp only [cob, tw, Matrix.smul_mulVec]
  obtain ⟨s, h, sup, hol, ke, kc, ⟨y, hy, det⟩, ker⟩ := exists_cramer γ hE o anti hi ind card
  let c : σ → Form K.fixingSubgroup (Fin N) C⟦X⟧ := fun i => Finsupp.onFinset s (fun a => γ.jet fun χ => h χ i a) (fun a ha => by
    by_contra hs
    apply ha
    have h0 : (fun χ => h χ i a) = fun _ => (0 : C) := funext fun χ => by
      by_contra hne
      exact hs (sup χ i (Finsupp.mem_support_iff.mpr hne))
    rw [h0, Path.jet_const]
    simp)
  have hc : ∀ i a, c i a = γ.jet fun χ => h χ i a := fun i a => Finsupp.onFinset_apply
  have h0 : ∀ i, (c i).map PowerSeries.constantCoeff = h γ.χ i := fun i => Finsupp.ext fun a => by
    simp only [Form.map, Finsupp.mapRange_apply, hc]
    exact Path.jet_zero γ (hol i a)
  have cond : IsCond (γ.tay pt) (locTw 𝒯.π r) c :=
    ⟨cycle_of_jets γ pt cont h s sup hol kc c hc, indep γ pt cont one o hi c y hy (by simpa only [h0] using det)⟩
  refine ⟨c, fun i => ⟨s, fun χ => h χ i, fun χ => sup χ i, fun a => ⟨hol i a, hc i a⟩, ?_⟩, cond, ?_,
    fun k _ f inj i => generic_bound γ pt cont one hE o anti hi card h s sup hol ke kc c hc cond k f inj i⟩
  · filter_upwards [far_kill (𝔈 := 𝔈) hE o hi h ke kc] with y hy z hz using hy i z hz
  · rw [show (fun i => (c i).map PowerSeries.constantCoeff) = fun i => h γ.χ i from funext h0]
    exact centre_bound γ pt cont hE o anti two hi cp e (h γ.χ) ker

end ArtinAllFieldsProofs.CochainLinearForms
