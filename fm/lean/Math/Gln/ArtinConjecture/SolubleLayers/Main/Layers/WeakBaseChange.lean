import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Temperedness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeGL2.Main
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
namespace ArtinSoluble.Main.Wide.WeakBaseChange₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
variable {F : Type} [Field F] [NumberField F]
section places
variable {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem finite_over (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.Finite := by
  haveI := v.isMaximal
  refine Set.Finite.subset ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).preimage
    (fun a _ b _ h => HeightOneSpectrum.ext h)) ?_
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  simp only [Set.mem_preimage]
  refine ⟨w.isPrime, ⟨?_⟩⟩
  rw [← hw]; rfl

theorem finite_over_set (S : Set (RamanujanSelberg.Pl F)) (hS : S.Finite) : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) ∈ S}.Finite := by
  have : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) ∈ S} = ⋃ v ∈ S, {w | w.under (𝓞 F) = v} := by ext; simp
  rw [this]; exact hS.biUnion fun v _ => finite_over v

theorem exists_over (v : RamanujanSelberg.Pl F) : ∃ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v := by
  haveI := v.isMaximal
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  have hne : P ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [hl.over]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  refine ⟨⟨P, hP.isPrime, hne⟩, HeightOneSpectrum.ext ?_⟩
  exact hl.over.symm

theorem ae_res {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res K a) (res K b) := by
  unfold EqAtAlmostAllPlaces at *
  rw [Filter.eventually_cofinite] at *
  refine (finite_over_set _ h).subset ?_
  intro w hw
  simp only [Set.mem_setOf_eq] at hw ⊢
  intro hgood; apply hw; intro m hm
  haveI := w.isPrime
  simp only [res]
  exact hgood _ (Nat.mul_pos (Ideal.inertiaDeg_pos _ _) hm)

theorem nonempty_place₄ : Nonempty (RamanujanSelberg.Pl F) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField F)⟩⟩

end places

section
open ArtinGaloisProofs.WeakTransferDataEquality ArtinGaloisProofs.e_e23
open ArtinGaloisProofs.BaseChangeRankTwo (ip_datS_datF_eq_sum_toL sum_ite_nat)
theorem unitary_two (hA : Adj) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hIP : IsSemidefiniteInnerProduct) {K : Type} [Field K] [NumberField K] [Algebra F K]
    (T : RamanujanSelberg.RealIsobaricSum K) (hT : ∀ i, Sph (T.f i).φ) (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ)
    (hAE : EqAtAlmostAllPlaces (res K (cuspFormDatum f + cuspFormDatum g)) (isobaricSumDatum T)) : T.Unitary := by
  have hfin : HasFiniteNorm (res K (cuspFormDatum f + cuspFormDatum g)) :=
    ((hIP F K).2.2.2.2 _ 0 (ArtinGaloisProofs.PointSequence.fin_add (ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hf) (ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hg))
      ArtinGaloisProofs.e_core.fin_zero).2.1
  have hx := exps_nonneg hA hO hL T hT _ hfin.1 hAE
  obtain ⟨w, hw, hs, hgf, hgg⟩ := (hAE.and ((sph_all hT).and (under_ae (K := K) (hf.and hg)))).exists
  refine unitary_of_det T hx hs ?_
  have hM0 : (0 : ℂ) ∉ (sat f.φ (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) +
      (sat g.φ (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
    intro h0
    rcases Multiset.mem_add.1 h0 with h0 | h0
    · obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
      exact sat_zero f.cusp.ne (sat_spec hgf) ((pow_eq_zero_iff (deg_pos w).ne').1 hz0 ▸ hz)
    · obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
      exact sat_zero g.cusp.ne (sat_spec hgg) ((pow_eq_zero_iff (deg_pos w).ne').1 hz0 ▸ hz)
  rw [← eq_of_ps hM0 (shiftedSatakeSum_zero T hs) fun m hm => by
    rw [ArtinGaloisProofs.e_core.ps_add, ← res_eq, ← res_eq, ← datS_shiftedSatakeSum]; exact hw m hm]
  rw [Multiset.prod_add, norm_mul, Multiset.prod_map_pow, Multiset.map_id', Multiset.prod_map_pow, Multiset.map_id',
    norm_pow, norm_pow, prod_sat _ (sat_spec hgf), prod_sat _ (sat_spec hgg), one_pow, one_mul]

theorem exists_near (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hIP : IsSemidefiniteInnerProduct) {K : Type} [Field K] [NumberField K] [Algebra F K]
    (T : RamanujanSelberg.RealIsobaricSum K) (hT : IsSum T) (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ)
    (ξ : RamanujanSelberg.Form K) (hξ : Sph ξ.φ) (hξae : EqAtAlmostAllPlaces (cuspFormDatum ξ) (res K (cuspFormDatum g)))
    (X : RamanujanSelberg.RealIsobaricSum F) (hX : IsSum X) (hXae : EqAtAlmostAllPlaces (isobaricSumDatum X) (ind F (cuspFormDatum ξ)))
    (hAE : EqAtAlmostAllPlaces (res K (cuspFormDatum f + cuspFormDatum g)) (isobaricSumDatum T)) : ∃ i, ArtinGalois.Pair.Near (T.f i) ξ := by
  by_contra hno
  push Not at hno
  have hb := ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hξ
  have hbB := ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hξ
  have hff := ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hf
  have hgf := ArtinGaloisProofs.e_core.finiteNorm_formDatum hO hg
  have hrf : HasFiniteNorm (res K (cuspFormDatum f)) := ((hIP F K).2.2.2.2 _ _ hff hb).2.1
  have hrg : HasFiniteNorm (res K (cuspFormDatum g)) := ((hIP F K).2.2.2.2 _ _ hgf hb).2.1
  have hA : HasFiniteNorm (res K (cuspFormDatum f + cuspFormDatum g)) := ArtinGaloisProofs.PointSequence.fin_add hrf hrg
  have hAB : ArtinGaloisProofs.e_core.HasExponentBound (res K (cuspFormDatum f + cuspFormDatum g)) :=
    ArtinGaloisProofs.e_core.HasExponentBound.res ((ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hf).add (ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hg))
  have hTB : ArtinGaloisProofs.e_core.HasExponentBound (isobaricSumDatum T) := by
    rw [ArtinGaloisProofs.e_core.sumDatum_eq_listDatum_toList hT.1]; exact ArtinGaloisProofs.e_core.bdP_dL hL (ArtinGaloisProofs.e_core.allSpherical_toList_of_isSum hT)
  have h1 : ArtinGalois.InducedConverseTheorem.ip (isobaricSumDatum T) (cuspFormDatum ξ) = 0 := by
    rw [ip_datS_datF_eq_sum_toL hO T hT ξ hξ]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf'
    rw [if_neg (hno i)]
  have h2 := (ArtinGaloisProofs.e_core.ae_ip' hAB hTB hbB hAE hA hb).2
  have h3 : ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum f + cuspFormDatum g)) (cuspFormDatum ξ) =
      ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum f)) (cuspFormDatum ξ) + ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum g)) (cuspFormDatum ξ) :=
    ((hIP K K).1 _ _ _ 0 hrf hrg hb).2.2.1
  have h4 : ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum g)) (cuspFormDatum ξ) = 1 := by
    rw [(ArtinGaloisProofs.e_core.ae_ip' hbB (ArtinGaloisProofs.e_core.HasExponentBound.res (ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hg)) hbB hξae hb hb).2,
      ArtinGaloisProofs.e_core.ip_datF_eq_ite_near_of_orth hO hξ hξ, if_pos (show ArtinGalois.Pair.Near ξ ξ from Filter.Eventually.of_forall fun _ _ _ => rfl)]
  have h5 : ArtinGalois.InducedConverseTheorem.ip (res K (cuspFormDatum f)) (cuspFormDatum ξ) = star (ArtinGalois.InducedConverseTheorem.ip (cuspFormDatum ξ) (res K (cuspFormDatum f))) :=
    ((hIP K K).1 _ _ _ 0 hb hrf hb).2.2.2.2.1
  have h6 : ArtinGalois.InducedConverseTheorem.ip (ind F (cuspFormDatum ξ)) (cuspFormDatum f) = ArtinGalois.InducedConverseTheorem.ip (cuspFormDatum ξ) (res K (cuspFormDatum f)) :=
    ((hIP F K).2.2.2.2 (cuspFormDatum f) (cuspFormDatum ξ) hff hb).2.2.1
  have hib : HasFiniteNorm (ind F (cuspFormDatum ξ)) := ((hIP F K).2.2.2.2 _ _ hff hb).1
  have hXB : ArtinGaloisProofs.e_core.HasExponentBound (isobaricSumDatum X) := by
    rw [ArtinGaloisProofs.e_core.sumDatum_eq_listDatum_toList hX.1]; exact ArtinGaloisProofs.e_core.bdP_dL hL (ArtinGaloisProofs.e_core.allSpherical_toList_of_isSum hX)
  have h7 := (ArtinGaloisProofs.e_core.ae_ip' (ArtinGaloisProofs.e_core.HasExponentBound.ind hbB) hXB (ArtinGaloisProofs.e_core.hasExponentBound_formDatum hL hf)
    (ArtinGaloisProofs.e_core.ae_symm hXae) hib hff).2
  rw [ip_datS_datF_eq_sum_toL hO X hX f hf] at h7
  obtain ⟨n, hn⟩ := sum_ite_nat (ArtinGaloisProofs.e_core.toL X) f
  rw [hn] at h7
  rw [h2, h3, h4, h5, ← h6, ← h7] at h1
  have : ((n + 1 : ℕ) : ℂ) = 0 := by
    rw [← h1]; push_cast; simp
  exact Nat.succ_ne_zero n (by exact_mod_cast this)

end
open ArtinGaloisProofs.BaseChangeGaloisConductor hiding finite_over finite_over_set exists_over ae_res nonempty_finite_place_rat ext_over twist_compatible_of_places_above
open ArtinGaloisProofs.BaseChangeRankTwo (small_add inv_add remove)
theorem ext_over (hLLC : LocalCorrespondence.LLC) {K : Type} [Field K] [NumberField K] [Algebra F K] (u : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F)
    (h : u.under (𝓞 F) = v) : ∃ e : LocalCorrespondence.Ext (lf v) (lf u), e.Over := by
  subst h; exact hLLC.2.1.2.2 F K u

section
variable (hM : Main) (hOps : Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
variable (hdictionary : WeakTransferIffDataEq) (hFS : FunSum) (I : In) (hWDb : ArtinGalois.EL.WDb) (hWDc : ArtinGalois.EL.WDc)
  (hRk : ArtinGalois.FamilyRanksAndTraces.Ranks)
variable {K : Type} [Field K] [NumberField K] [Algebra F K]
include hM hOps hL hdictionary hFS I hWDb hWDc hRk

theorem twist_compatible_of_places_above (hInd : ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd f S)
    (τ' : RamanujanSelberg.Form F) (φ' : Fam F) (hφ' : OfForm r τ' φ') (S0 : Finset (RamanujanSelberg.Pl F)) {p} (hp : TemperedOfBoundedAbovePrime K p) (hv0 : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = p → w.under (𝓞 F) ∈ S0)
    (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (m c : ℕ)
    (hSw : ∀ (A : RamanujanSelberg.RealIsobaricSum F) (X θ ζ ζ' : Fam F), IsSum A → OfSum r A X → ArtinGalois.Par.Near X θ → Small θ → HasAutomorphicDeterminant r θ →
      Functional ε r θ → θ.n ≤ m → (∀ v ∈ S0, CondLe ε (D v) (θ.fin v) c) → IsTensorFamily₃ φ' θ ζ → IsTensorFamily₃ φ' X ζ' →
      (Nice ε ζ' → Nice ε ζ) ∧ (∀ v ∈ S0, (ζ.fin v).inv = ⊥) ∧
      ∀ i (t : ℝ), ¬ EqAtAlmostAllPlaces (cuspFormDatum (A.f i)) fun v m => star (cuspFormDatum τ' v m) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * Complex.I * m))
    (n : ℕ) (hm : n * Module.finrank F K ≤ m) (V : ∀ w : RamanujanSelberg.Pl K, WD (lf w) n)
    (hVirr : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) ∈ S0 → (V w).Irr)
    (hCond : ∀ v ∈ S0, ∀ (ψ : Fam K) (θ : Fam F), (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → UTw (V w) (ψ.fin w)) →
      Ind ψ θ → CondLe ε (D v) (θ.fin v) c)
    (φK : Fam K) (hRes : Res φ' φK) :
    ∀ (σ : RamanujanSelberg.Form K) (ψ η : Fam K), σ.n = n → OfForm r σ ψ →
      (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) ∈ S0 → UTw (V w) (ψ.fin w)) → IsTensorFamily₃ φK ψ η →
      Nice ε η ∧ ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) ∈ S0 → (η.fin w).inv = ⊥ := by
  intro σ ψ η hσn hσ hUTw hTen
  have hsσ := sph_of_ofForm hσ
  obtain ⟨A, hA⟩ := hInd σ hsσ
  have hAsum : IsSum A := (hdictionary F K).2.2.1 σ A hA
  have hcompA := hM.comp a ε r hL F A hAsum.2
  obtain ⟨X, hX⟩ := hcompA.1
  obtain ⟨θ, hθ⟩ := (hOps.1 a ε r hL F K).2.1 ψ
  obtain ⟨ζ, hζ⟩ := ((hOps.1 a ε r hL F F).1 φ' θ).1
  obtain ⟨ζ', hζ'⟩ := ((hOps.1 a ε r hL F F).1 φ' X).1
  have hXd := hcompA.2 X hX
  have hψd : HasDat ψ (cuspFormDatum σ) := hasDat_of_ofForm hM hOps hL hσ
  have hθd : HasDat θ (ind F (cuspFormDatum σ)) := ((hOps.2.1 a ε r hL F K).1 ψ θ hθ).2.2.2 _ hψd
  have hθn : θ.n = Module.finrank F K * n := by
    rw [hRk.1 F K ψ θ hθ, ← hσ.1, hσn]
  have hnear : ArtinGalois.Par.Near X θ := by
    refine ((hOps.2.1 a ε r hL F F).2.2.2.2.2 X θ _ _ hXd.2.1 hθd).2 ⟨?_, ?_⟩
    · rw [hXd.1, hA.2.2.1, hθn, hσn, mul_comm]
    · exact ((hdictionary F K).1 σ A hsσ hAsum).1 hA
  have hKeepQK := hOps.2.1 a ε r hL F K
  have hsmψ : Small ψ := small_of_ofForm hM hOps hL hσ
  have hdetψ : HasAutomorphicDeterminant r ψ :=
    ((hM.comp a ε r hL K (single σ) (fun _ => hsσ)).2 ψ ((ofSum_single_iff hOps hL σ ψ).2 hσ)).2.2.1
  have hsmθ : Small θ := (hKeepQK.1 ψ θ hθ).1 hsmψ
  have hdetθ : HasAutomorphicDeterminant r θ := (hKeepQK.1 ψ θ hθ).2.1 hdetψ
  have hfunθ : Functional ε r θ := (hFS a ε r hL F K (single σ) (single σ) ψ ψ ψ (isSum_single hsσ)
    (isSum_single hsσ) ((ofSum_single_iff hOps hL σ ψ).2 hσ) ((ofSum_single_iff hOps hL σ ψ).2 hσ)).2.2 θ hθ
  have hθm : θ.n ≤ m := by rw [hθn, mul_comm]; exact hm
  have hcond : ∀ v ∈ S0, CondLe ε (D v) (θ.fin v) c := fun v hv =>
    hCond v hv ψ θ (fun w hw => hUTw w (hw ▸ hv)) hθ
  obtain ⟨hNice, hInv, hNd⟩ := hSw A X θ ζ ζ' hAsum hX hnear hsmθ hdetθ hfunθ hθm hcond hζ hζ'
  have htemp := (temperedAtInfinity_isobaricSum_iff hAsum I hL hX).1 ((temperedAtInfinity_weakInduction_iff I hL hA hσ hX).2 (hp a ε r hL σ ψ hσ fun w hw =>
    ((hWDb (lf w)).2.2.2.2.2.1 _ (ψ.fin w) (hsmψ.1 w)).1 (irreducible_of_unramified_twist (V w) (ψ.fin w) (hUTw w (hv0 w hw)) (hVirr w (hv0 w hw)))))
  have hsmφ' : Small φ' := small_of_ofForm hM hOps hL hφ'
  have hmem : ∀ i θ ζ, OfForm r (A.f i) θ → IsTensorFamily₃ φ' θ ζ → Nice ε ζ := by
    intro i θ1 ζ1 hθ1 hζ1
    refine (hM.rs a ε r hL F τ' (A.f i) φ' θ1 ζ1 hφ' hθ1 hζ1).2 (hNd i) (fun w hw c hc => ?_) fun w hw c hc => ?_
    · rw [hζ1.2.1 w hw] at hc
      obtain ⟨x, hx, y, hy, hc2⟩ := exists_snd_eq_add_of_mem_tenR hc
      rw [hc2, (htemp i θ1 hθ1).1 w hw y hy, add_zero]
      exact (hsmφ'.2.1 w hw).1 x hx
    · rw [hζ1.2.2 w hw] at hc
      obtain ⟨x, hx, h⟩ := Multiset.mem_bind.1 hc
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h
      rw [Complex.add_re, (htemp i θ1 hθ1).2 w hw y hy, add_zero]
      exact (hsmφ'.2.2 w hw).1 x hx
  have hr : A.r ≠ 0 := by
    intro h0
    have hrk := hA.2.2.1
    haveI : IsEmpty (Fin A.r) := by rw [h0]; infer_instance
    have h1 : A.rank = 0 := by simp [RamanujanSelberg.RealIsobaricSum.rank]
    rw [h1] at hrk
    exact absurd hrk.symm (Nat.mul_ne_zero σ.pos.ne' Module.finrank_pos.ne')
  have hnζ' : Nice ε ζ' := nice_of_sum hM hOps hL φ' (poly_of_small hOps hL hsmφ') A hAsum.1 hr hAsum.2 hmem
    X ζ' hX hζ'
  have hnζ := hNice hnζ'
  have hKeepKK := hOps.2.1 a ε r hL K K
  have hsmφK : Small φK := (hKeepQK.2.1 φ' φK hRes).1 hsmφ'
  have hpη : Poly η := (hKeepKK.2.2.1 φK ψ η hTen).2.1 (poly_of_small hOps hL hsmφK) (poly_of_small hOps hL hsmψ)
  have hind : Ind η ζ := (hOps.2.2.1 F K).1 φ' ζ φK ψ η θ hRes hTen hθ hζ
  refine ⟨(hM.indFE a ε r hL F K η ζ hind hpη).2.1 hnζ, ?_⟩
  intro w hw
  obtain ⟨v, hv⟩ : ∃ v, w.under (𝓞 F) = v := ⟨_, rfl⟩
  haveI : Fintype {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} := (finite_over v).fintype
  let eqv := (Fintype.equivFin {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}).symm
  choose e he using fun i => ext_over hM.llc (eqv i).1 v (eqv i).2
  have hI := hind.1 v _ eqv e he
  have h5 := ((hWDc (lf v) _ _ _ e _ _ _ hI).2.1.1 (hInv v (hv ▸ hw))) (eqv.symm ⟨w, hv⟩)
  rw [Equiv.apply_symm_apply] at h5
  exact h5
end
theorem untwist (hM : Main) (hB : Base) (hOps : Ops) (hE23 : WeakInductionBaseChangeTransfer) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {K : Type} [Field K] [NumberField K] [Algebra F K] (π η τ' : RamanujanSelberg.Form F) (hπ : Sph π.φ)
    (hηs : Sph η.φ) (hη1 : η.n = 1) (hae : EqAtAlmostAllPlaces (cuspFormDatum τ') (cuspFormDatum π * cuspFormDatum η)) (T : RamanujanSelberg.RealIsobaricSum K)
    (hTs : ∀ i, Sph (T.f i).φ) (hTae : EqAtAlmostAllPlaces (res K (cuspFormDatum τ')) (isobaricSumDatum T)) : ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC π S := by
  obtain ⟨g, hgs, hgn, hgae⟩ := (hB.tw F).2.1 η hηs
  have hgn1 : g.n = 1 := hgn.trans hη1
  have hprod : EqAtAlmostAllPlaces (cuspFormDatum η * cuspFormDatum g) 1 := dat_mul_star hM hOps hL η g hηs hη1 hgs hgae
  obtain ⟨ξ, hξ⟩ := hM.norm F K g hgn1 hgs
  have hξbc := hξ.1
  have hξsum : IsSum (single ξ) := (hB.dict F K).2.2.2 g (single ξ) hξbc
  have hξae : EqAtAlmostAllPlaces (isobaricSumDatum (single ξ)) (res K (cuspFormDatum g)) := ((hB.dict F K).2.1 g (single ξ) hgs hξsum).1 hξbc
  rw [datS_single] at hξae
  have hξs : Sph ξ.φ := hξsum.2 (⟨0, Nat.one_pos⟩ : Fin 1)
  have hξn : ξ.n = 1 := by
    have := hξbc.2.2.1
    change (∑ _i : Fin 1, ξ.n) = g.n at this
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at this
    exact this.trans hgn1
  choose gi hgis hgin hgiae using fun i => (hB.tw K).1 (T.f i) ξ (hTs i) hξs hξn
  let S : RamanujanSelberg.RealIsobaricSum K := ⟨T.r, gi, T.x⟩
  have hS1 : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum T * cuspFormDatum ξ) := by
    filter_upwards [Filter.eventually_all.2 hgiae] with v hv m hm
    simp only [isobaricSumDatum, S, Pi.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i m hm]; simp only [Pi.mul_apply, mul_assoc]
  have hS2 : EqAtAlmostAllPlaces (isobaricSumDatum T * cuspFormDatum ξ) (res K (cuspFormDatum π * cuspFormDatum η) * res K (cuspFormDatum g)) :=
    ArtinGaloisProofs.BaseChangeGaloisConductor.ae_mul (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_trans (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_symm hTae) (ae_res hae)) hξae
  have hS3 : res K (cuspFormDatum π * cuspFormDatum η) * res K (cuspFormDatum g) = res K (cuspFormDatum π * (cuspFormDatum η * cuspFormDatum g)) := by
    funext w m; simp only [res, Pi.mul_apply, mul_assoc]
  have hS4 : EqAtAlmostAllPlaces (res K (cuspFormDatum π * (cuspFormDatum η * cuspFormDatum g))) (res K (cuspFormDatum π)) := by
    have := ae_res (K := K) (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_mul (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_refl (cuspFormDatum π)) hprod)
    rwa [mul_one] at this
  have hSae : EqAtAlmostAllPlaces (isobaricSumDatum S) (res K (cuspFormDatum π)) :=
    ArtinGaloisProofs.BaseChangeGaloisConductor.ae_trans hS1 (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_trans hS2 (hS3 ▸ hS4))
  have hSu : S.Unitary := (hE23 F K).2 π S hπ hgis (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_symm hSae)
  exact ⟨S, ((hB.dict F K).2.1 π S hπ ⟨hSu, hgis⟩).2 hSae⟩

theorem rank_two (hM : Main) (hB : Base) (hOps : Ops) (hFS : FunSum) (hConv : ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseTheoremRankGeTwo) (I : In)
    (hCI2 : CondInd2) (hSw0 : LocalTwistFactorExchange) (hE23 : WeakInductionBaseChangeTransfer) (hWDb : ArtinGalois.EL.WDb) (hWDc : ArtinGalois.EL.WDc)
    (hRk : ArtinGalois.FamilyRanksAndTraces.Ranks) (K : Type) [Field K] [NumberField K] [Algebra F K] {p} (hp : TemperedOfBoundedAbovePrime K p)
    (hInd : ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd f S)
    (π : RamanujanSelberg.Form F) (hπ : Sph π.φ) (h2 : π.n = 2) : ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC π S := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φπ, hφπ⟩ := exists_ofForm hM hOps hL hπ
  obtain ⟨o, ⟨ho1, hos, -⟩, -⟩ := (hB.tw F).2.2
  obtain ⟨φo, hφo⟩ := exists_ofForm hM hOps hL hos
  have hfin : {v | ¬ (φπ.fin v).Unr}.Finite := Filter.eventually_cofinite.1 φπ.unr
  have hfino : {v | ¬ (φo.fin v).Unr}.Finite := Filter.eventually_cofinite.1 φo.unr
  obtain ⟨v0⟩ := nonempty_place₄ (F := F)
  have fp := (finite_over (K := K) p).image (·.under (𝓞 F))
  let S0 : Finset (RamanujanSelberg.Pl F) := insert v0 (fp.toFinset ∪ (hfin.toFinset ∪ hfino.toFinset))
  have above (w : RamanujanSelberg.Pl K) (h : w.under (𝓞 ℚ) = p) : w.under (𝓞 F) ∈ S0 :=
    Finset.mem_insert_of_mem <| Finset.mem_union_left _ (fp.mem_toFinset.2 ⟨w, h, rfl⟩)
  have hv0 : v0 ∈ S0 := Finset.mem_insert_self _ _
  have hS0ne : S0.Nonempty := ⟨v0, hv0⟩
  have hunr : ∀ v ∉ S0, (φπ.fin v).Unr := fun v hv => by
    by_contra h; exact hv (Finset.mem_insert_of_mem <| Finset.mem_union_right _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 h)))
  have hunro : ∀ v ∉ S0, (φo.fin v).Unr := fun v hv => by
    by_contra h; exact hv (Finset.mem_insert_of_mem <| Finset.mem_union_right _ (Finset.mem_union_right _ (hfino.mem_toFinset.2 h)))
  have hSKfin := finite_over_set (K := K) _ S0.finite_toSet
  let SK := hSKfin.toFinset
  have hmemSK : ∀ w, w ∈ SK ↔ w.under (𝓞 F) ∈ S0 := fun w => by simp [SK]
  have hSKne : SK.Nonempty := by
    obtain ⟨w, hw⟩ := exists_over (K := K) v0
    exact ⟨w, (hmemSK w).2 (hw ▸ hv0)⟩
  obtain ⟨V, hVirr, hConvK⟩ := hConv a ε r hL K 2 SK le_rfl hSKne
  let D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v) := fun v => Classical.choice (hM.llc.2.1.1 (lf v)).1
  choose cf hcf using fun v => hCI2 a ε r hL F K 2 V v (D v)
  obtain ⟨τ', η, φ', hη1, hηs, hae, hφ', hSw⟩ :=
    hSw0 a ε r hL F π φπ S0 D (2 * Module.finrank F K) (S0.sup cf) hφπ hS0ne hunr
  obtain ⟨τo, ηo, φo', hηo1, hηos, haeo, hφo', hSwo⟩ :=
    hSw0 a ε r hL F o φo S0 D (2 * Module.finrank F K) (S0.sup cf) hφo hS0ne hunro
  have hτ's := sph_of_ofForm hφ'
  have hτos := sph_of_ofForm hφo'
  have hτn : τ'.n = 2 := (rank_twist hM hOps hL π η τ' hπ hηs hη1 hτ's hae v0).trans h2
  have hτon : τo.n = 1 := (rank_twist hM hOps hL o ηo τo hos hηos hηo1 hτos haeo v0).trans ho1
  obtain ⟨φs, hAdd⟩ := ((hOps.1 a ε r hL F F).1 φ' φo').2.2.1
  obtain ⟨φK, hRes⟩ := ((hOps.1 a ε r hL F K).1 φs φs).2.2.2.2
  obtain ⟨φK1, hRes1⟩ := ((hOps.1 a ε r hL F K).1 φ' φ').2.2.2.2
  obtain ⟨φK2, hRes2⟩ := ((hOps.1 a ε r hL F K).1 φo' φo').2.2.2.2
  have hsn : φs.n = 3 := by
    have e := (hAdd.1 v0).1
    rw [Fintype.sum_bool] at e
    obtain ⟨e1, -⟩ := hφ'
    obtain ⟨e2, -⟩ := hφo'
    simp only [cond_true, cond_false] at e
    rw [e, ← e1, ← e2, hτn, hτon]
  have hφKn : φK.n = 2 + 1 := by obtain ⟨e, -⟩ := hRes; rw [← e, hsn]
  have hKeep := hOps.2.1 a ε r hL F K
  have hKeepQ := hOps.2.1 a ε r hL F F
  have hKK := hOps.2.1 a ε r hL K K
  have hsm' := small_of_ofForm hM hOps hL hφ'
  have hsmo := small_of_ofForm hM hOps hL hφo'
  have hsmK := (hKeep.2.1 φs φK hRes).1 (small_add hAdd hsm' hsmo)
  have hP1 : Poly φK1 := (hKK.2.2.2.2.1 φK1 φK1).2.2 ((hKeep.2.1 φ' φK1 hRes1).1 hsm')
  have hP2 : Poly φK2 := (hKK.2.2.2.2.1 φK2 φK2).2.2 ((hKeep.2.1 φo' φK2 hRes2).1 hsmo)
  have hdet' : HasAutomorphicDeterminant r φ' :=
    ((hM.comp a ε r hL F (single τ') (fun _ => hτ's)).2 φ' ((ofSum_single_iff hOps hL τ' φ').2 hφ')).2.2.1
  have hdeto : HasAutomorphicDeterminant r φo' :=
    ((hM.comp a ε r hL F (single τo) (fun _ => hτos)).2 φo' ((ofSum_single_iff hOps hL τo φo').2 hφo')).2.2.1
  have hdetK := (hKeep.2.1 φs φK hRes).2.1 ((hKeepQ.2.2.2.1 φ' φo' φs hAdd).1 hdet' hdeto)
  have hdats : HasDat φs (cuspFormDatum τ' + cuspFormDatum τo) := (hKeepQ.2.2.2.1 φ' φo' φs hAdd).2 _ _
    (hasDat_of_ofForm hM hOps hL hφ') (hasDat_of_ofForm hM hOps hL hφo')
  have hdat : HasDat φK (res K (cuspFormDatum τ' + cuspFormDatum τo)) := (hKeep.2.1 φs φK hRes).2.2.2 _ hdats
  have hcond : ∀ v ∈ S0, ∀ (ψ : Fam K) (θ : Fam F), (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → UTw (V w) (ψ.fin w)) →
      Ind ψ θ → CondLe ε (D v) (θ.fin v) (S0.sup cf) := fun v hv ψ θ h hI =>
    condLe_mono (hcf v ψ θ h hI) (Finset.le_sup hv)
  have hVirr' : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) ∈ S0 → (V w).Irr := fun w hw => hVirr w ((hmemSK w).2 hw)
  have htw1 := twist_compatible_of_places_above hM hOps hL hB.dict hFS I hWDb hWDc hRk hInd τ' φ' hφ' S0 hp above D
    (2 * Module.finrank F K) (S0.sup cf) hSw 2 le_rfl V hVirr' hcond φK1 hRes1
  have htw2 := twist_compatible_of_places_above hM hOps hL hB.dict hFS I hWDb hWDc hRk hInd τo φo' hφo' S0 hp above D
    (2 * Module.finrank F K) (S0.sup cf) hSwo 2 le_rfl V hVirr' hcond φK2 hRes2
  have hAddK : Add φK1 φK2 φK := ((hOps.2.2.1 F K).2.1 φ' φo' φs φK1 φK2 φK hRes1 hRes2 hRes).2 hAdd
  obtain ⟨T, hTs, hTae⟩ := hConvK φK (res K (cuspFormDatum τ' + cuspFormDatum τo)) hφKn hsmK hdetK hdat
    (fun σ ψ ζ hσn hσ hU hT => by
      have hU' : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) ∈ S0 → UTw (V w) (ψ.fin w) := fun w hw => hU w ((hmemSK w).2 hw)
      obtain ⟨ζ1, hT1⟩ := ((hOps.1 a ε r hL K K).1 φK1 ψ).1
      obtain ⟨ζ2, hT2⟩ := ((hOps.1 a ε r hL K K).1 φK2 ψ).1
      obtain ⟨hN1, hi1⟩ := htw1 σ ψ ζ1 hσn hσ hU' hT1
      obtain ⟨hN2, hi2⟩ := htw2 σ ψ ζ2 hσn hσ hU' hT2
      have hA : Add ζ1 ζ2 ζ := (hOps.2.2.1 K K).2.2.2.1 φK1 φK2 φK ψ ζ1 ζ2 ζ hAddK hT1 hT2 hT
      have hPψ : Poly ψ := (hKK.2.2.2.2.1 ψ ψ).2.2 (small_of_ofForm hM hOps hL hσ)
      have hPζ1 : Poly ζ1 := (hKK.2.2.1 φK1 ψ ζ1 hT1).2.1 hP1 hPψ
      have hPζ2 : Poly ζ2 := (hKK.2.2.1 φK2 ψ ζ2 hT2).2.1 hP2 hPψ
      refine ⟨((hOps.2.2.2.2 a ε r hL K K).2.1 ζ1 ζ2 ζ).2.1 hA hPζ1 hPζ2 hN1 hN2, fun w hw => ?_⟩
      have hw' := (hmemSK w).1 hw
      exact inv_add (hA.1 w) (fun b => by cases b; exacts [hi2 w hw', hi1 w hw']))
  have hTsum : IsSum T := ⟨unitary_two hB.adj hM.orth hM.lrs hB.ip T hTs τ' τo hτ's hτos hTae, hTs⟩
  obtain ⟨ξ, hξ⟩ := hM.norm F K τo hτon hτos
  have hξsum : IsSum (single ξ) := (hB.dict F K).2.2.2 τo (single ξ) hξ.1
  have hξae : EqAtAlmostAllPlaces (isobaricSumDatum (single ξ)) (res K (cuspFormDatum τo)) := ((hB.dict F K).2.1 τo (single ξ) hτos hξsum).1 hξ.1
  rw [datS_single] at hξae
  have hξs : Sph ξ.φ := hξsum.2 (⟨0, Nat.one_pos⟩ : Fin 1)
  obtain ⟨X, hX⟩ := hInd ξ hξs
  have hXsum : IsSum X := (hB.dict F K).2.2.1 ξ X hX
  have hXae : EqAtAlmostAllPlaces (isobaricSumDatum X) (ind F (cuspFormDatum ξ)) := ((hB.dict F K).1 ξ X hξs hXsum).1 hX
  obtain ⟨i, hi⟩ := exists_near hM.orth hM.lrs hB.ip T hTsum τ' τo hτ's hτos ξ hξs hξae X hXsum hXae hTae
  obtain ⟨T', hT'sum, hT'eq⟩ := remove T hTsum i
  have hT'ae : EqAtAlmostAllPlaces (res K (cuspFormDatum τ')) (isobaricSumDatum T') := by
    filter_upwards [hTae, hi, hξae] with w h1 h2 h3 m hm
    have e1 : res K (cuspFormDatum τ') w m + res K (cuspFormDatum τo) w m = isobaricSumDatum T w m := h1 m hm
    have e4 := hT'eq w m
    have e2 := h2 m hm
    have e3 := h3 m hm
    linear_combination e1 + e4 + e2 + e3
  exact untwist hM hB hOps hE23 hL π η τ' hπ hηs hη1 hae T' hT'sum.2 hT'ae

theorem weakBC (hM : Main) (hB : Base) (hOps : Ops) (hFS : FunSum) (hConv : ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseTheoremRankGeTwo) (I : In)
    (hCI2 : CondInd2) (hSw0 : LocalTwistFactorExchange) (hE23 : WeakInductionBaseChangeTransfer) (hWDb : ArtinGalois.EL.WDb) (hWDc : ArtinGalois.EL.WDc)
    (hRk : ArtinGalois.FamilyRanksAndTraces.Ranks) (K : Type) [Field K] [NumberField K] [Algebra F K] {p} (hp : TemperedOfBoundedAbovePrime K p)
    (hInd : ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd f S) (π : RamanujanSelberg.Form F) (hπ : Sph π.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC π S := by
  by_cases h1 : π.n = 1
  · obtain ⟨g, hg⟩ := hM.norm F K π h1 hπ
    exact ⟨single g, hg.1⟩
  by_cases h2 : π.n = 2
  · exact rank_two hM hB hOps hFS hConv I hCI2 hSw0 hE23 hWDb hWDc hRk K hp hInd π hπ h2
  have h3 : 3 ≤ π.n := by have := π.pos; omega
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φπ, hφπ⟩ := exists_ofForm hM hOps hL hπ
  have hfin : {v | ¬ (φπ.fin v).Unr}.Finite := Filter.eventually_cofinite.1 φπ.unr
  obtain ⟨v0⟩ := nonempty_place₄ (F := F)
  have fp := (finite_over (K := K) p).image (·.under (𝓞 F))
  let S0 : Finset (RamanujanSelberg.Pl F) := insert v0 (fp.toFinset ∪ hfin.toFinset)
  have above (w : RamanujanSelberg.Pl K) (h : w.under (𝓞 ℚ) = p) : w.under (𝓞 F) ∈ S0 :=
    Finset.mem_insert_of_mem <| Finset.mem_union_left _ (fp.mem_toFinset.2 ⟨w, h, rfl⟩)
  have hv0 : v0 ∈ S0 := Finset.mem_insert_self _ _
  have hS0ne : S0.Nonempty := ⟨v0, hv0⟩
  have hunr : ∀ v ∉ S0, (φπ.fin v).Unr := fun v hv => by
    by_contra h; exact hv (Finset.mem_insert_of_mem <| Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
  have hSKfin := finite_over_set (K := K) _ S0.finite_toSet
  let SK := hSKfin.toFinset
  have hmemSK : ∀ w, w ∈ SK ↔ w.under (𝓞 F) ∈ S0 := fun w => by simp [SK]
  have hSKne : SK.Nonempty := by
    obtain ⟨w, hw⟩ := exists_over (K := K) v0
    exact ⟨w, (hmemSK w).2 (hw ▸ hv0)⟩
  have hn1 : 2 ≤ π.n - 1 := by omega
  obtain ⟨V, hVirr, hConvK⟩ := hConv a ε r hL K (π.n - 1) SK hn1 hSKne
  let D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v) := fun v => Classical.choice (hM.llc.2.1.1 (lf v)).1
  choose cf hcf using fun v => hCI2 a ε r hL F K (π.n - 1) V v (D v)
  obtain ⟨τ', η, φ', hη1, hηs, hae, hφ', hSw⟩ :=
    hSw0 a ε r hL F π φπ S0 D ((π.n - 1) * Module.finrank F K) (S0.sup cf) hφπ hS0ne hunr
  have hτ's := sph_of_ofForm hφ'
  have hτn : τ'.n = π.n := rank_twist hM hOps hL π η τ' hπ hηs hη1 hτ's hae v0
  obtain ⟨φK, hRes⟩ := ((hOps.1 a ε r hL F K).1 φ' φ').2.2.2.2
  have hφKn : φK.n = π.n - 1 + 1 := by
    obtain ⟨h, -⟩ := hRes; obtain ⟨h', -⟩ := hφ'
    rw [← h, ← h', hτn]; omega
  have hsmφ' := small_of_ofForm hM hOps hL hφ'
  have hKeep := hOps.2.1 a ε r hL F K
  have hsmK := (hKeep.2.1 φ' φK hRes).1 hsmφ'
  have hdet' : HasAutomorphicDeterminant r φ' :=
    ((hM.comp a ε r hL F (single τ') (fun _ => hτ's)).2 φ' ((ofSum_single_iff hOps hL τ' φ').2 hφ')).2.2.1
  have hdetK := (hKeep.2.1 φ' φK hRes).2.1 hdet'
  have hdat : HasDat φK (res K (cuspFormDatum τ')) := (hKeep.2.1 φ' φK hRes).2.2.2 _ (hasDat_of_ofForm hM hOps hL hφ')
  have hcond : ∀ v ∈ S0, ∀ (ψ : Fam K) (θ : Fam F), (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → UTw (V w) (ψ.fin w)) →
      Ind ψ θ → CondLe ε (D v) (θ.fin v) (S0.sup cf) := fun v hv ψ θ h hI =>
    condLe_mono (hcf v ψ θ h hI) (Finset.le_sup hv)
  have htw := twist_compatible_of_places_above hM hOps hL hB.dict hFS I hWDb hWDc hRk hInd τ' φ' hφ' S0 hp above D
    ((π.n - 1) * Module.finrank F K) (S0.sup cf) hSw (π.n - 1) le_rfl V
    (fun w hw => hVirr w ((hmemSK w).2 hw)) hcond φK hRes
  obtain ⟨T, hTs, hTae⟩ := hConvK φK (res K (cuspFormDatum τ')) hφKn hsmK hdetK hdat (fun σ ψ η hσn hσ hU hT => by
    obtain ⟨h1, h2⟩ := htw σ ψ η hσn hσ (fun w hw => hU w ((hmemSK w).2 hw)) hT
    exact ⟨h1, fun w hw => h2 w ((hmemSK w).1 hw)⟩)
  exact untwist hM hB hOps hE23 hL π η τ' hπ hηs hη1 hae T hTs hTae

end ArtinSoluble.Main.Wide.WeakBaseChange₂
