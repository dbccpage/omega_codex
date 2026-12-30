import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Collision
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.CentreTaylor
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.LastCoordinate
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

theorem centre_bound {σ : Type} [Fintype σ] [DecidableEq σ] (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {Fr : Blk.Frame K}
    {r : MatRep K.fixingSubgroup (Fin N) Λ} {w : Fin N → ℤ} {𝔰 : Emb p K} (cont : r.Cont Λ)
    {e : Chars 𝒯.G C → cmType K t × Fin N → K.fixingSubgroup → Fin N → C} (he : IsExps t m (r.map ι) Fr w e)
    (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (two : 2 ≤ N) (hi : High t m w) (cp : IsComp t m 𝔰 (w 0))
    (he' : ∀ s, γ.χ (𝒯.π (weilToGalois s)) * ι (r (weilToGalois s) ⊤ ⊤) = algebraMap _ C (Blk.mono (m · + w ⊤) (recip s)))
    (h0 : σ → Form K.fixingSubgroup (Fin N) C)
    (ker : ∀ z ∈ Blk.cocycles (tw (𝒯 := 𝒯) (r.map ι) γ.χ), (∀ i, (h0 i).val z = 0) → z ∈ expCob (r.map ι) e γ.χ) :
    grRank (ctr (γ.tay pt)) (locTw 𝒯.π r) h0 ⊤ ≤ Module.finrank ℚ_[p] K / 2 := by
  classical
  set d := Module.finrank ℚ_[p] K with hd
  have o' : IsOrd (r.map ι) w := o
  have hχ : γ.χ ∈ 𝒯.hyp t C m := fun σ _ => LocalAtP.CriticalPoints₂.wt_of_type γ.centre σ
  let δ : Kˣ →ₜ* C.Cˣ := Blk.Sen.xz C.C (fun σ => m σ + w ⊤)
  have hδ : ∀ u, (δ u : C) = algebraMap (PadicAlgCl p) C (Blk.mono (fun σ => m σ + w ⊤) u) := fun u => Blk.Sen.xz_apply _ u
  have hδr : ∀ s, (δ (recip s) : C) = γ.χ (𝒯.π (weilToGalois s)) * (r.map ι) (weilToGalois s) ⊤ ⊤ := fun s => (hδ _).trans (he' s).symm
  have h0t : (0 : Fin N) < ⊤ := by rw [Fin.lt_def]; simp; omega
  have rig : ∀ σ ∈ cmType K t, 2 ≤ m σ + w ⊤ := fun σ hσ => hi σ hσ ⊤
  have mov : ∀ σ ∉ cmType K t, m σ + w ⊤ ≤ 0 := by
    intro σ hσ
    have := anti h0t
    by_cases e : σ = 𝔰
    · subst e; have := cp.one; omega
    · have := cp.le σ hσ e; omega
  obtain ⟨l, hl, rel⟩ := coll_rel (k := fun σ => m σ + w ⊤) Fr δ hδ rig mov
  set ψr := lastDiagonalCharacter o' anti γ.χ with hψr
  have hρ : ∀ w', ψr (weilToGalois w') = Blk.ofChar δ w' := fun w' => by
    ext i j; rw [hψr, lastDiagonalCharacter_apply]; exact (hδr w').symm
  let z : cmType K t → K.fixingSubgroup → Unit → C := fun σ g _ => e γ.χ (σ, ⊤) g ⊤
  have hz : ∀ σ, z σ ∈ Blk.cocycles ψr := fun σ => last_coordinate_mem_cocycles o' anti γ.χ (he.pos γ.χ hχ (σ, ⊤)).1
  have hcl : ∀ σ : cmType K t, Fr.exp δ (σ : Emb p K) = Blk.ofGal (Blk.ofChar δ) (z σ) := fun σ =>
    (he.diag γ.χ hχ (σ, ⊤) δ hδr).symm
  simp only [hcl] at rel
  rw [← ofGal_sum hρ Finset.univ l z hz, Blk.ofGal_eq_zero hρ (Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (hz σ))] at rel
  obtain ⟨v, hv⟩ := rel
  let f : Option (cmType K t) → K.fixingSubgroup → C := fun a => Option.elim a (fun g => (γ.χ (𝒯.π g) : C) * (r.map ι) g ⊤ ⊤ - 1)
    (fun σ g => e γ.χ (σ, ⊤) g ⊤)
  have nli : ¬ LinearIndependent C f := by
    rw [Fintype.not_linearIndependent_iff]
    obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hl
    refine ⟨fun a => Option.elim a (-(v ())) l, ?_, some σ, hσ⟩
    rw [Fintype.sum_option]
    funext g
    have e1 := congrFun (hv g) ()
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Pi.sub_apply, z] at e1
    simp only [Option.elim, f, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simp only [hψr, lastDiagonalCharacter_apply] at e1 ⊢
    rw [e1]; ring
  have hcard : Set.finrank C (Set.range f) ≤ d / 2 := by
    have h1 := finrank_range_le_card (R := C) f
    have h2 : Set.finrank C (Set.range f) ≠ Fintype.card (Option (cmType K t)) :=
      fun h => nli (linearIndependent_iff_card_eq_finrank_span.2 h.symm)
    have h3 := CohomologyPosition.BoundarySplittingRank.two_card K t
    rw [Fintype.card_option, Fintype.card_coe] at h1 h2
    omega
  let P : (K.fixingSubgroup → Fin N → C) →ₗ[C] (K.fixingSubgroup → C) := LinearMap.pi fun g =>
    (LinearMap.proj (R := C) (φ := fun _ : Fin N => C) ⊤).comp (LinearMap.proj (R := C) (φ := fun _ : K.fixingSubgroup => Fin N → C) g)
  have fin := FiniteDimensional.span_of_finite C (Set.finite_range f)
  refine (Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans hcard
  rintro _ ⟨y, ⟨hys, hyk, -⟩, rfl⟩
  have hyc : y ∈ Blk.cocycles (tw (𝒯 := 𝒯) (r.map ι) γ.χ) := by
    refine Submodule.span_le.2 ?_ hys
    rintro _ ⟨x, rfl⟩
    exact (centre_taylor_localTwist_and_mem_cocycles γ pt r cont).2 x
  have h1 : P y ∈ (expCob (r.map ι) e γ.χ).map P := Submodule.mem_map_of_mem (ker y hyc hyk)
  rw [expCob, Submodule.map_span] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨x, hx | hx, rfl⟩
  · obtain ⟨⟨σ, j⟩, rfl⟩ := hx
    by_cases hj : j = ⊤
    · subst hj; exact Submodule.subset_span ⟨some σ, rfl⟩
    · have : P (e γ.χ (σ, j)) = 0 := funext fun g => he.tri γ.χ (σ, j) g ⊤ (anti (fin_lt_top_of_ne hj))
      rw [this]; exact zero_mem _
  · obtain ⟨v, rfl⟩ := hx
    have : P (cob (𝒯 := 𝒯) (r.map ι) γ.χ v) = v ⊤ • f none := funext fun g => by
      simp only [P, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, f,
        Option.elim]
      rw [last_cob o' anti]; ring
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)

end ArtinAllFieldsProofs.CochainLinearForms
