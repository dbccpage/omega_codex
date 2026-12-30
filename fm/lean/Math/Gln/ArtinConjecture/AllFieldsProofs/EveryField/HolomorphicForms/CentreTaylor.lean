import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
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

theorem centre_taylor_localTwist_and_mem_cocycles (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {ν : Type} [Fintype ν] [DecidableEq ν] (r : MatRep K.fixingSubgroup ν Λ)
    (cont : r.Cont Λ) :
    (∀ g i j, ctr (γ.tay pt) (locTw 𝒯.π r g i j) = (γ.χ (𝒯.π g) : C) * ι (r g i j)) ∧
      ∀ z, spec (ctr (γ.tay pt)) r z ∈ Blk.cocycles (tw (𝒯 := 𝒯) (r.map ι) γ.χ) := by
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have e : ∀ a, ctr (γ.tay pt) a = ev ι a γ.χ := fun a => γ.jet_zero (Torus.holOn_ev pt a)
  have h1 : ∀ g i j, ctr (γ.tay pt) (locTw 𝒯.π r g i j) = (γ.χ (𝒯.π g) : C) * ι (r g i j) := by
    intro g i j
    rw [e, show locTw 𝒯.π r g i j = algebraMap Λ _ (r g i j) * Iwasawa.of Λ (𝒯.π g) by
      simp [locTw, Iwasawa.univChar, mul_comm], ev_single, smul_eq_mul]
  refine ⟨h1, fun z => ⟨continuous_pi fun i => ?_, fun g h => ?_⟩⟩
  · obtain ⟨M, ρ, r0, r1, le⟩ := pt.isPoint_evHom γ.χ
    refine Metric.continuous_iff'.2 fun g ε hε => ?_
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
    filter_upwards [isCont_self_iff.1 (z.2.cont.apply i) n g] with x hx
    rw [dist_eq_norm]
    show ‖ctr (γ.tay pt) (z.1 x i) - ctr (γ.tay pt) (z.1 g i)‖ < ε
    rw [e, e]
    exact lt_of_eq_of_lt (congrArg _ (map_sub (pt.evHom γ.χ) (z.1 x i) (z.1 g i)).symm) ((le n _ hx).trans_lt hn)
  · funext i
    show ctr (γ.tay pt) (z.1 (g * h) i) = ctr (γ.tay pt) (z.1 g i) + (tw (𝒯 := 𝒯) (r.map ι) γ.χ g *ᵥ (ctr (γ.tay pt) ∘ z.1 h)) i
    rw [z.2.mul g h, Pi.add_apply, map_add, MatRep.lin_apply]
    refine congrArg (_ + ·) ?_
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul, h1, tw]

end ArtinAllFieldsProofs.CochainLinearForms
