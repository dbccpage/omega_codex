import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.TaylorJet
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


theorem genJet_mem (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {Fr : Blk.Frame K} {r : MatRep K.fixingSubgroup (Fin N) Λ}
    {w : Fin N → ℤ} (cont : r.Cont Λ) (one : ∀ g i k, (r g - 1) i k ∈ maximalIdeal Λ)
    {e : Chars 𝒯.G C → cmType K t × Fin N → K.fixingSubgroup → Fin N → C} (he : IsExps t m (r.map ι) Fr w e)
    (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (hi : High t m w) (k : Type) [Field k] (f : C⟦X⟧ →+* k) (inj : Function.Injective f) :
    (∀ a, genJet γ e f a ∈ genericCocycleSpan γ pt r f) ∧
      ∀ v : Fin N → k, (fun g => (locTw 𝒯.π r g).map (f.comp (γ.tay pt)) *ᵥ v - v) ∈ genericCocycleSpan γ pt r f := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨φ0⟩ := padicHom_nonempty (PComplete.mem_maximalIdeal p Λ)
  obtain ⟨h0, hne⟩ := exists_padicLog_direction_ne_zero γ
  obtain ⟨g0, rfl⟩ := 𝒯.onto h0
  obtain ⟨n, y, L, H⟩ := gens_at (PComplete.mem_maximalIdeal p (Iwasawa Λ 𝒯.G)) (locTw_cont cont)
    ((algebraMap Λ (Iwasawa Λ 𝒯.G)).comp φ0) g0
  set Δ := (locTw 𝒯.π r g0 - ((algebraMap Λ (Iwasawa Λ 𝒯.G)).comp φ0) (fixingCyclotomicCharacter g0) • 1).det with hΔ
  have fΔ : f (γ.tay pt Δ) ≠ 0 := fun h => tay_det_ne γ pt o anti one φ0 hne (inj (h.trans (map_zero f).symm))
  refine ⟨fun a => ?_, fun v => ?_⟩
  · let F : Fin n → Chars 𝒯.G C → C := fun l χ => ((L l).map (pt.evHom χ)).val (e χ a)
    have hol : ∀ l, F l ∈ 𝒯.hol t C m C := fun l => by
      have : F l = (L l).sum fun b c => (ev ι c) * (fun χ => e χ a b.1 b.2) := by
        funext χ
        simp only [F, Form.val, Form.map]
        rw [Finsupp.sum_mapRange_index (by simp)]
        simp [Finsupp.sum, Finset.sum_apply]
      rw [this]
      exact sum_mem fun b _ => mul_mem (Torus.holOn_ev pt _) (he.hol a b.1 b.2)
    have mapeq : ∀ χ : Chars 𝒯.G C, (fun g => (locTw 𝒯.π r g).map (pt.evHom χ)) = fun g => (χ (𝒯.π g) : C) • (r.map ι) g :=
      fun χ => funext fun g => Matrix.ext fun i k => by
        have e1 : ev ι (Iwasawa.of Λ (𝒯.π g)) χ = (χ (𝒯.π g) : C) := (ev_of (p := p) ι (𝒯.π g) χ).trans (by simp)
        have e2 : ev ι (algebraMap Λ (Iwasawa Λ 𝒯.G) (r g i k)) χ = ι (r g i k) := ev_algebraMap (p := p) ι _ χ
        simp only [Matrix.map_apply, locTw_apply, Iwasawa.coe_univChar, map_mul, IsPoint.evHom_apply, e1, e2]
        rfl
    have key : ∀ g' j, γ.tay pt Δ * γ.jet (fun χ => e χ a g' j) = ∑ l, γ.jet (F l) * γ.tay pt ((y l).1 g' j) := by
      intro g' j
      have e1 : Set.EqOn (ev ι Δ * fun χ => e χ a g' j) (fun χ => ∑ l, F l χ * ev ι ((y l).1 g' j) χ) (𝒯.hyp t C m) := by
        intro χ hχ
        have hz := (he.pos χ hχ a).1
        rw [← mapeq χ] at hz
        have := H C (pt.evHom χ) (pt.isPoint_evHom χ) (e χ a) hz g' j
        show ev ι Δ χ * e χ a g' j = _
        simpa only [IsPoint.evHom_apply, F] using this
      rw [tay_eq, ← Path.jet_mul γ (Torus.holOn_ev pt Δ) (he.hol a g' j), Path.jet_congr γ e1]
      let s : 𝒯.hol t C m C := ∑ l, ⟨F l, hol l⟩ * ⟨ev ι ((y l).1 g' j), Torus.holOn_ev pt _⟩
      have hs : (s : Chars 𝒯.G C → C) = fun χ => ∑ l, F l χ * ev ι ((y l).1 g' j) χ := by
        funext χ; simp [s, Finset.sum_apply]
      rw [← hs]
      show γ.jetHom C s = _
      simp only [s, map_sum, map_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [tay_eq]; rfl
    have val : genJet γ e f a = ∑ l, (f (γ.jet (F l)) / f (γ.tay pt Δ)) • fun g => (f.comp (γ.tay pt)) ∘ (y l).1 g := by
      funext g' j
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, RingHom.comp_apply]
      apply mul_left_cancel₀ fΔ
      rw [Finset.mul_sum]
      have k := congrArg f (key g' j)
      simp only [map_mul, map_sum] at k
      rw [genJet, k]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [val]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y l, rfl⟩)
  · have cb : ∀ l : Fin N, cobd (locTw 𝒯.π r).lin (Pi.single l 1) ∈ contCocycles (Iwasawa Λ 𝒯.G) (locTw 𝒯.π r).lin ∅ :=
      fun l => IsContCocycle.cobd ((locTw_cont cont).orbit _) (by simp)
    have val : (fun g => (locTw 𝒯.π r g).map (f.comp (γ.tay pt)) *ᵥ v - v) =
        ∑ l, v l • fun g => (f.comp (γ.tay pt)) ∘ (⟨_, cb l⟩ : contCocycles (Iwasawa Λ 𝒯.G) (locTw 𝒯.π r).lin ∅).1 g := by
      funext g j
      simp [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
    rw [val]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end ArtinAllFieldsProofs.CochainLinearForms
