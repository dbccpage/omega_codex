import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericDeterminant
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


theorem finrank_genericCocycleSpan_le (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {r : MatRep K.fixingSubgroup (Fin N) Λ} {w : Fin N → ℤ}
    (cont : r.Cont Λ) (one : ∀ g i k, (r g - 1) i k ∈ maximalIdeal Λ) (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (hi : High t m w)
    (k : Type) [Field k] (f : C⟦X⟧ →+* k) (inj : Function.Injective f) :
    FiniteDimensional k (genericCocycleSpan γ pt r f) ∧ Module.finrank k (genericCocycleSpan γ pt r f) ≤ (Module.finrank ℚ_[p] K + 1) * N := by
  have hp' : ((p : ℕ) : Iwasawa Λ 𝒯.G) ∈ maximalIdeal (Iwasawa Λ 𝒯.G) := by
    simpa using map_nonunit (algebraMap Λ (Iwasawa Λ 𝒯.G)) _ (PComplete.mem_maximalIdeal p Λ)
  have hc : IsCont (Iwasawa Λ 𝒯.G) fun g : K.fixingSubgroup =>
      ((Iwasawa.univChar Λ 𝒯.G (𝒯.π g) : (Iwasawa Λ 𝒯.G)ˣ) : Iwasawa Λ 𝒯.G) := by
    refine ((isCont_char_iff (χ := Iwasawa.univChar Λ 𝒯.G)).2 fun j => ?_).comp 𝒯.π.continuous
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒯.G _ (PComplete.mem_maximalIdeal p Λ) j
    rw [Iwasawa.maximalIdeal_eq]
    exact eventually_of_mem U.mem_nhds_one hU
  have cr : (locTw 𝒯.π r).Cont (Iwasawa Λ 𝒯.G) := fun i l => by
    simp only [locTw_apply]
    exact hc.mul (cont.localHom (algebraMap Λ (Iwasawa Λ 𝒯.G)) i l)
  obtain ⟨φ0⟩ := padicHom_nonempty (PComplete.mem_maximalIdeal p Λ)
  obtain ⟨n0, n, D, u, P, hn, hX⟩ := ArtinAllFields.EF.MC.CohomologyPosition.CocycleGenerators.exists_presents hp' cr ((algebraMap Λ (Iwasawa Λ 𝒯.G)).comp φ0)
  obtain ⟨g0, hg0⟩ := exists_fixingSubgroup_padicLog_ne_zero γ
  obtain ⟨X, hDX⟩ := hX g0
  have hne := (map_ne_zero_iff f inj).2 (taylor_det_localTwist_sub_cyclotomic_ne_zero γ pt one o anti φ0 g0 hg0)
  let F : Iwasawa Λ 𝒯.G →+* k := f.comp (γ.tay pt)
  generalize hd : (locTw 𝒯.π r g0 - ((algebraMap Λ (Iwasawa Λ 𝒯.G)).comp φ0) (fixingCyclotomicCharacter g0 : ℤ_[p]) • 1).det = d at hDX hne
  have hne' : F d ≠ 0 := hne
  let Db : Matrix (Fin n0) (Fin n) k := D.map F
  let Xb : Matrix (Fin n) (Fin n0) k := X.map F
  have hDXb : Db * Xb = Matrix.diagonal fun _ => F d := by
    have h2 := congrArg (fun M => M.map F) hDX
    simp only [Matrix.map_mul] at h2
    rw [h2]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  let L := Matrix.mulVecLin Db
  have hsurj : LinearMap.range L = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ⟨Xb *ᵥ ((F d)⁻¹ • y), ?_⟩
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hDXb]
    funext i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne', one_mul]
  have hk := LinearMap.finrank_range_add_finrank_ker L
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hk
  let Φ : (Fin n → k) →ₗ[k] (K.fixingSubgroup → Fin N → k) := LinearMap.pi fun g => ((u g).map F).mulVecLin
  have hle : genericCocycleSpan γ pt r f ≤ (LinearMap.ker L).map Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, hxz⟩ := (P (Iwasawa Λ 𝒯.G)).surjOn z.2
    refine ⟨F ∘ x, ?_, ?_⟩
    · have h0 : mvec D x = 0 := hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, L, Matrix.mulVecLin_apply]
      funext i
      have h1 := congrArg (fun v => F (v i)) h0
      simpa [mvec, Db, Matrix.mulVec, dotProduct, map_sum] using h1
    · funext g j
      have h1 := congrArg (fun v => F (v g j)) hxz
      simpa [Φ, mvec, Matrix.mulVec, dotProduct, map_sum, F] using h1
  have : FiniteDimensional k ((LinearMap.ker L).map Φ) := inferInstance
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  calc Module.finrank k (genericCocycleSpan γ pt r f) ≤ Module.finrank k ((LinearMap.ker L).map Φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank k (LinearMap.ker L) := Submodule.finrank_map_le Φ _
    _ = (Module.finrank ℚ_[p] K + 1) * N := by simp only [Fintype.card_fin] at hn; omega


end ArtinAllFieldsProofs.CochainLinearForms
