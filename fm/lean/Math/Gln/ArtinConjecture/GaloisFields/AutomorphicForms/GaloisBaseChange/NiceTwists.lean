import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.RankOfTwist
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeGaloisConductor
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)

section
variable {F : Type} [Field F] [NumberField F]
variable (hM : Main) (hOps : Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
include hM hOps hL

theorem nice_of_sum (φ' : Fam F) (hφ' : Poly φ') (A : RamanujanSelberg.RealIsobaricSum F) (hu : A.Unitary) (hr : A.r ≠ 0)
    (hsph : ∀ i, Sph (A.f i).φ) (hmem : ∀ i θ ζ, OfForm r (A.f i) θ → IsTensorFamily₃ φ' θ ζ → Nice ε ζ)
    (Y ζ : Fam F) (hY : OfSum r A Y) (hζ : IsTensorFamily₃ φ' Y ζ) : Nice ε ζ := by
  obtain ⟨rA, fA, xA⟩ := A
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have hx : xA = fun _ => 0 := funext hu
  subst hx
  exact nice_sum hM hOps hL φ' hφ' k fA hsph hmem Y ζ hY hζ
end

theorem ext_over (hLLC : LocalCorrespondence.LLC) {K : Type} [Field K] [NumberField K] (u : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl ℚ)
    (h : u.under (𝓞 ℚ) = v) : ∃ e : LocalCorrespondence.Ext (lf v) (lf u), e.Over := by
  subst h; exact hLLC.2.1.2.2 ℚ K u

section
variable (hM : Main) (hOps : Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
variable (hdictionary : WeakTransferIffDataEq) (hFS : FunSum) (hRamanujanRealPlaceRational : RamanujanRealPlaceRational) (hL1c : L1c) (hWDb : ArtinGalois.EL.WDb) (hWDc : ArtinGalois.EL.WDc)
  (hRk : ArtinGalois.FamilyRanksAndTraces.Ranks)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
include hM hOps hL hdictionary hFS hRamanujanRealPlaceRational hL1c hWDb hWDc hRk

theorem twist_compatible_of_places_above (hInd : ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd f S)
    (τ' : RamanujanSelberg.Form ℚ) (φ' : Fam ℚ) (hφ' : OfForm r τ' φ') (S0 : Finset (RamanujanSelberg.Pl ℚ)) (v0 : RamanujanSelberg.Pl ℚ) (hv0 : v0 ∈ S0)
    (D : ∀ v : RamanujanSelberg.Pl ℚ, LocalCorrespondence.Ms (lf v)) (m c : ℕ)
    (hSw : ∀ (A : RamanujanSelberg.RealIsobaricSum ℚ) (X θ ζ ζ' : Fam ℚ), IsSum A → OfSum r A X → ArtinGalois.Par.Near X θ → Small θ → HasAutomorphicDeterminant r θ →
      Functional ε r θ → θ.n ≤ m → (∀ v ∈ S0, CondLe ε (D v) (θ.fin v) c) → IsTensorFamily₃ φ' θ ζ → IsTensorFamily₃ φ' X ζ' →
      (Nice ε ζ' → Nice ε ζ) ∧ (∀ v ∈ S0, (ζ.fin v).inv = ⊥) ∧
      ∀ i (t : ℝ), ¬ EqAtAlmostAllPlaces (cuspFormDatum (A.f i)) fun v m => star (cuspFormDatum τ' v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * Complex.I * m))
    (n : ℕ) (hm : n * Module.finrank ℚ K ≤ m) (V : ∀ w : RamanujanSelberg.Pl K, WD (lf w) n)
    (hVirr : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) ∈ S0 → (V w).Irr)
    (hCond : ∀ v ∈ S0, ∀ (ψ : Fam K) (θ : Fam ℚ), (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = v → UTw (V w) (ψ.fin w)) →
      Ind ψ θ → CondLe ε (D v) (θ.fin v) c)
    (φK : Fam K) (hRes : Res φ' φK) :
    ∀ (σ : RamanujanSelberg.Form K) (ψ η : Fam K), σ.n = n → OfForm r σ ψ →
      (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) ∈ S0 → UTw (V w) (ψ.fin w)) → IsTensorFamily₃ φK ψ η →
      Nice ε η ∧ ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) ∈ S0 → (η.fin w).inv = ⊥ := by
  intro σ ψ η hσn hσ hUTw hTen
  have hsσ := sph_of_ofForm hσ
  obtain ⟨A, hA⟩ := hInd σ hsσ
  have hAsum : IsSum A := (hdictionary ℚ K).2.2.1 σ A hA
  have hcompA := hM.comp a ε r hL ℚ A hAsum.2
  obtain ⟨X, hX⟩ := hcompA.1
  obtain ⟨θ, hθ⟩ := (hOps.1 a ε r hL ℚ K).2.1 ψ
  obtain ⟨ζ, hζ⟩ := ((hOps.1 a ε r hL ℚ ℚ).1 φ' θ).1
  obtain ⟨ζ', hζ'⟩ := ((hOps.1 a ε r hL ℚ ℚ).1 φ' X).1
  have hXd := hcompA.2 X hX
  have hψd : HasDat ψ (cuspFormDatum σ) := hasDat_of_ofForm hM hOps hL hσ
  have hθd : HasDat θ (ind ℚ (cuspFormDatum σ)) := ((hOps.2.1 a ε r hL ℚ K).1 ψ θ hθ).2.2.2 _ hψd
  have hθn : θ.n = Module.finrank ℚ K * n := by
    rw [hRk.1 ℚ K ψ θ hθ, ← hσ.1, hσn]
  have hnear : ArtinGalois.Par.Near X θ := by
    refine ((hOps.2.1 a ε r hL ℚ ℚ).2.2.2.2.2 X θ _ _ hXd.2.1 hθd).2 ⟨?_, ?_⟩
    · rw [hXd.1, hA.2.2.1, hθn, hσn, mul_comm]
    · exact ((hdictionary ℚ K).1 σ A hsσ hAsum).1 hA
  have hKeepQK := hOps.2.1 a ε r hL ℚ K
  have hsmψ : Small ψ := small_of_ofForm hM hOps hL hσ
  have hdetψ : HasAutomorphicDeterminant r ψ :=
    ((hM.comp a ε r hL K (single σ) (fun _ => hsσ)).2 ψ ((ofSum_single_iff hOps hL σ ψ).2 hσ)).2.2.1
  have hsmθ : Small θ := (hKeepQK.1 ψ θ hθ).1 hsmψ
  have hdetθ : HasAutomorphicDeterminant r θ := (hKeepQK.1 ψ θ hθ).2.1 hdetψ
  have hfunθ : Functional ε r θ := (hFS a ε r hL ℚ K (single σ) (single σ) ψ ψ ψ (isSum_single hsσ)
    (isSum_single hsσ) ((ofSum_single_iff hOps hL σ ψ).2 hσ) ((ofSum_single_iff hOps hL σ ψ).2 hσ)).2.2 θ hθ
  have hθm : θ.n ≤ m := by rw [hθn, mul_comm]; exact hm
  have hcond : ∀ v ∈ S0, CondLe ε (D v) (θ.fin v) c := fun v hv =>
    hCond v hv ψ θ (fun w hw => hUTw w (hw ▸ hv)) hθ
  obtain ⟨hNice, hInv, hNd⟩ := hSw A X θ ζ ζ' hAsum hX hnear hsmθ hdetθ hfunθ hθm hcond hζ hζ'
  have hbX : Bdd (X.fin v0) := hL1c a ε r hL ℚ K inferInstance σ A ψ X v0 hA hσ hX
    (fun w hw => ((hWDb (lf w)).2.2.2.2.2.1 _ (ψ.fin w) (hsmψ.1 w)).1
      (irreducible_of_unramified_twist (V w) (ψ.fin w) (hUTw w (hw ▸ hv0)) (hVirr w (hw ▸ hv0))))
  have hX' := hX
  obtain ⟨θw, hθw, hXfin, -, -⟩ := hX
  have hX0 := hXfin v0
  have hx0 : (fun i => ((A.x i : ℝ) : ℂ)) = 0 := funext fun i => by simp [hAsum.1 i]
  rw [hx0] at hX0
  have hbθ : ∀ i, Bdd ((θw i).fin v0) := ((hWDb (lf v0)).2.2.2.2.2.2 _ _ _ _ _ hX0).1 hbX
  have htemp : ∀ i w hw, ∀ c ∈ (θw i).re w hw, c.2 = 0 := fun i =>
    hRamanujanRealPlaceRational a ε r hL (A.f i) (θw i) (hθw i) ⟨v0, hbθ i⟩
  have hsmφ' : Small φ' := small_of_ofForm hM hOps hL hφ'
  have hmem : ∀ i θ ζ, OfForm r (A.f i) θ → IsTensorFamily₃ φ' θ ζ → Nice ε ζ := by
    intro i θ1 ζ1 hθ1 hζ1
    have hinf : InfEq θ1 (θw i) :=
      (((hM.comp a ε r hL ℚ (single (A.f i)) (fun _ => hAsum.2 i)).2 θ1
        ((ofSum_single_iff hOps hL _ _).2 hθ1)).2.2.2 (θw i) ((ofSum_single_iff hOps hL _ _).2 (hθw i))).1
    refine (hM.rs a ε r hL ℚ τ' (A.f i) φ' θ1 ζ1 hφ' hθ1 hζ1).2 (hNd i) ?_ ?_
    · intro w hw c hc
      rw [hζ1.2.1 w hw] at hc
      obtain ⟨x, hx, y, hy, hc2⟩ := exists_snd_eq_add_of_mem_tenR hc
      rw [hinf.1] at hy
      rw [hc2, htemp i w hw y hy, add_zero]
      exact (hsmφ'.2.1 w hw).1 x hx
    · intro w hw; exact absurd hw (rat_not_complex w)
  have hr : A.r ≠ 0 := by
    intro h0
    have hrk := hA.2.2.1
    haveI : IsEmpty (Fin A.r) := by rw [h0]; infer_instance
    have h1 : A.rank = 0 := by simp [RamanujanSelberg.RealIsobaricSum.rank]
    rw [h1] at hrk
    exact absurd hrk.symm (Nat.mul_ne_zero σ.pos.ne' Module.finrank_pos.ne')
  have hnζ' : Nice ε ζ' := nice_of_sum hM hOps hL φ' (poly_of_small hOps hL hsmφ') A hAsum.1 hr hAsum.2 hmem
    X ζ' hX' hζ'
  have hnζ := hNice hnζ'
  have hKeepKK := hOps.2.1 a ε r hL K K
  have hsmφK : Small φK := (hKeepQK.2.1 φ' φK hRes).1 hsmφ'
  have hpη : Poly η := (hKeepKK.2.2.1 φK ψ η hTen).2.1 (poly_of_small hOps hL hsmφK) (poly_of_small hOps hL hsmψ)
  have hind : Ind η ζ := (hOps.2.2.1 ℚ K).1 φ' ζ φK ψ η θ hRes hTen hθ hζ
  refine ⟨(hM.indFE a ε r hL ℚ K η ζ hind hpη).2.1 hnζ, ?_⟩
  intro w hw
  obtain ⟨v, hv⟩ : ∃ v, w.under (𝓞 ℚ) = v := ⟨_, rfl⟩
  haveI : Fintype {u : RamanujanSelberg.Pl K // u.under (𝓞 ℚ) = v} := (finite_over v).fintype
  let eqv := (Fintype.equivFin {u : RamanujanSelberg.Pl K // u.under (𝓞 ℚ) = v}).symm
  choose e he using fun i => ext_over hM.llc (eqv i).1 v (eqv i).2
  have hI := hind.1 v _ eqv e he
  have h5 := ((hWDc (lf v) _ _ _ e _ _ _ hI).2.1.1 (hInv v (hv ▸ hw))) (eqv.symm ⟨w, hv⟩)
  rw [Equiv.apply_symm_apply] at h5
  exact h5
end
end ArtinGaloisProofs.BaseChangeGaloisConductor
