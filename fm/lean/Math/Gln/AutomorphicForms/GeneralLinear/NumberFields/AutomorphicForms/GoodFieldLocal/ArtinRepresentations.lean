import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.CharacterRestrictions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.RationalField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.ArtinFunctoriality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Inductivity

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology
open SemidirectProduct (inr rightHom)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms
open GeneralLinearForms.MainTheorems₃ (bare factor Compatible StrongArtin Attached HasArtin LeastEigenvalueAtLevel)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

variable {K : Type} [Field K] [NumberField K] {M : Model} {A : ArchFamily} {d : ℕ}

theorem fam_congr (fd : GoodFieldModelHypotheses M) {γ δ : Sys K} (w : IsWeaklyAutomorphic γ) (o : IsGoodFieldOrRankOne γ) (e : γ =ᶠ[cofinite] δ) {p : Nat.Primes} (t : K →+* PadicAlgCl p) : M.fam t δ = M.fam t γ := by
  obtain ⟨φ, h⟩ := (M.aut K γ).1 ⟨w, o⟩
  rw [fd.well K φ γ h, fd.well K φ δ (((fd.rules K).2.2.1.congr φ γ δ h).2 e)]

theorem sum_of (fd : GoodFieldModelHypotheses M) (gK : GoodField K) (fu : FunctorialOnAdmissible K M.fam) (fi : FunctorialInfOnAdmissible K A)
    (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (r : Gal(N/K) →* UnitaryMatrixGroup₂ d) :
    ∃ (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ ∧ Y.rank = d ∧ (∀ v a, Y.HasIsobaricSatakeParameters v a ↔ Fits r v a) ∧
    (∀ (Q : Pl N) (j : ℕ) (C : Finset Gal(N/K)), 0 < j → (∀ σ, σ ∈ C ↔ IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ) → C.card * FunctorialLifts₂.ps j (lr γ (Q.under (𝓞 K))) = ∑ σ ∈ C, (r σ).val.trace) ∧
    (∀ δ, Has Y δ → Compatible M.fam A (fun σ => (r σ).val.trace) δ) ∧ ∀ l, HasIsobaricInfinitesimalCharacter₂ γ l → l = fun _ => Multiset.replicate d 0 := by
  have c : IsContinuousOnDual (r.comp rightHom : (bare K N).L →* UnitaryMatrixGroup₂ d) := continuous_const (y := r 1)
  obtain ⟨Y, γ, hY, rk, s, fa, inf, ex⟩ := (fu N (bare K N) fun i => i.elim).2 d _ c
  have F := s_fr K N
  have api := (fd.rules K).1
  have s' : ∀ (Q : Pl N) σ, IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) σ → ∀ b, Y.HasIsobaricSatakeParameters (Q.under (𝓞 K)) b ↔ b = (r σ).val.charpoly.roots ∧ ∀ τ, IsFr Q 1 τ → r τ = 1 :=
    fun Q σ h => s Q (fun i => i.elim) (inr σ) (fun i => i.elim) ⟨by rw [pow_one]; exact h, fun i => i.elim⟩
  refine ⟨Y, γ, hY, rk, fun v a => ⟨?_, fun h => ?_⟩, fun Q j C hj hC => fa Q (fun i => i.elim) j C inr (fun i => i.elim) hj hC fun σ h => ⟨⟨(hC σ).1 h, fun i => i.elim⟩, rfl⟩,
    fun δ hδ => ⟨fun p e g σ h => ?_, fun e w σ h => (fi N (bare K N) (fun i => i.elim) d _ Y δ c hδ s e w).2 (inr σ) ⟨h, fun i => i.elim⟩⟩, fun l hl => funext fun τ => s_ex.auxiliaryMapInjective (funext fun ζ => ?_)⟩
  · rintro h Q rfl g
    exact ⟨(F.ex Q).elim fun σ k => ((s' Q σ k a).1 h).2 g, fun k => ((s' Q g k a).1 h).1.symm⟩
  · obtain ⟨Q, rfl⟩ := F.onto v
    obtain ⟨σ, k⟩ := F.ex Q
    exact (s' Q σ k a).2 ⟨((h Q rfl σ).2 k).symm, fun τ => (h Q rfl τ).1⟩
  · have a := api.sat Y γ hY
    exact (congrFun (fam_congr fd a.1 (.inl gK) ((hY.2.and hδ.2).mono fun v x => (a.2 v _ x.1).symm.trans (a.2 v _ x.2)) _) g).trans ((ex p e).2 g (inr σ) ⟨h, fun i => i.elim⟩)
  · let := τ.toAlgebra
    obtain ⟨U, -, h⟩ := inf (fun i => i.elim) l (fun i => i.elim) hl (IsAlgClosed.lift : N →ₐ[K] ℂ).toRingHom ζ
    rw [show (IsAlgClosed.lift : N →ₐ[K] ℂ).toRingHom.comp (algebraMap K N) = τ from AlgHom.comp_algebraMap _] at h
    rw [tx, ← h, ← trace_eq_sum_roots_charpoly]
    show (r 1).val.trace = _
    simp [tx, LanglandsGroupStatements.ex]

theorem strongArtin (fd : GoodFieldModelHypotheses M) (gK : GoodField K) (fu : FunctorialOnAdmissible K M.fam) (fi : FunctorialInfOnAdmissible K A) (ws : CompletedRiemannHypothesisSystems K) (wf : CompletedRiemannHypothesisForms K)
    (cu : ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (d : ℕ) (r : Gal(N/K) →* UnitaryMatrixGroup₂ d) (Y : RealIsobaricSum K) (γ : Sys K), Has Y γ → (∀ᶠ v in cofinite, Fits r v (γ v)) →
      (LanglandsGroupStatements.IsIrreducible fun σ => Unitary.toUnits (r σ)) → 0 < d → Y.r = 1) : StrongArtin M.fam A K := fun N _ _ _ _ d r => by
  obtain ⟨Y, γ, hY, rk, s, fa, co, inf⟩ := sum_of fd gK fu fi N r
  obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one K).2.2.1 Y γ hY.2
  obtain rfl := inf L hL
  replace cu := cu N d r Y γ hY (hY.2.mono fun v => (s v _).1)
  suffices ∃ T, Whole γ (∑ _τ : K →+* ℂ, Multiset.replicate d 0) T ∧ (Y.r = 1 → 2 ≤ d → T = 0) from
    this.elim fun T h => ⟨Y, γ, T, hY, rk, s, fa, co γ hY, hL, h.1, fun i => ⟨cu i, fun k => h.2 (cu i (by omega)) k⟩⟩
  by_cases h : Y.r = 1
  · obtain ⟨n, f, x⟩ := Y
    obtain rfl : n = 1 := h
    have hf : Par (f 0) (eventually_cofinite.1 hY.2).toFinset γ := fun v hv => by
      obtain ⟨b, hb, e⟩ : RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, f, x⟩ v (γ v) := by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h)
      have z : x 0 = 0 := hY.1 0
      rw [e]
      simpa [z] using hb 0
    obtain ⟨L, T, hL, -, W, -, p, -⟩ := wf _ _ _ hf
    obtain rfl := inf L hL
    have : (f 0).n = d := by simpa [RealIsobaricSum.rank] using rk
    exact ⟨T, W, fun _ k => p.resolve_right fun ⟨_, _, e, _⟩ => by omega⟩
  · exact (ws γ _ ((fd.rules K).1.sat Y γ hY).1 hL).imp fun T W => ⟨W, fun k => absurd k h⟩

theorem s_fits : St_fits := by
  intro M A fd K _ _ gK fu fi f S a d r hf fin hr v x hx
  obtain ⟨N, _, _, _, _, s, -, -, h1, h2⟩ := LanglandsGroupStatements.s_fac unitarization_by_averaging s_abs s_fr K d r fin 1 one_pos
  obtain ⟨Y, γ, hY, -, sY, -, co, -⟩ := sum_of fd gK fu fi N s
  have co := (co a ⟨hY.1, (hr.and h2).mono fun v k => (sY v _).2 (k.2 _ k.1)⟩).1
  refine h1 v x ?_
  rintro Q rfl
  obtain ⟨p, t, ht⟩ := (fd.named N).1 Q
  have un := fd.good K _ a (EpsilonFactors₂.ind.has_one (S.eventually_cofinite_notMem.mono hf)) (.inl gK) p _ _ x (s_dec K N p t Q ht).1 ⟨fun _ => x, fun _ => hx, by simp⟩
  have key : ∀ σ j, IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ → (s σ).val.trace = FunctorialLifts₂.ps j x := fun σ j h => by
    obtain ⟨g, dg, l⟩ := (AsaiFrobeniusLemmas.fr_iff s_dec ht σ j).1 h
    exact (co p t g σ l).symm.trans (un g (AsaiFrobeniusLemmas.lies_mem l) j dg)
  refine fun σ => ⟨fun h => ArtinRepresentations₂.eq_one_of_trace _ ?_, fun h => Rules.ps_inj fun j => ?_⟩
  · rw [key σ 0 (by simpa using h), ← key 1 0 ((AsaiFrobeniusLemmas.fr_iff s_dec ht 1 0).2 ⟨1, by simp, fun y => by simp⟩)]
    simp
  · rw [← key _ j ((s_fr K N).pow Q _ σ j (one_pos.trans (AsaiFrobeniusLemmas.one_lt _)) h), map_pow, ← uni_pow]
    rfl

theorem everywhere (F : Frame4) (fd : GoodFieldModelHypotheses M) (gK : GoodField K) (fu : FunctorialOnAdmissible K M.fam) (fi : FunctorialInfOnAdmissible K A) : ArtinEverywhere K := fun f hE hI =>
  have hf : Par f (eventually_cofinite.1 hE).toFinset (FunctorialLifts₂.sat f) := fun _ hv => FunctorialLifts₂.HasSatakeParameterAt.sat (by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h))
  have ⟨r, fin, hr⟩ := artinAlmostEverywhereImplication_holds (LanglandsGroupStatements.s_name s_ex (numberFieldCharacterImplication_holds (rationalCharacterImplication_holds s_sh (s_cheb s_ex)))) F K gK.1 gK.2 f _ _ hf hI
  ⟨r, fin, s_fits M A fd K gK fu fi f _ _ _ r hf fin hr⟩

theorem attached (fd : GoodFieldModelHypotheses M) (gK : GoodField K) (fu : FunctorialOnAdmissible K M.fam) (fi : FunctorialInfOnAdmissible K A) (ir : ArtinIrreducible K)
    {f : Form K} {S a} (hf : Par f S a) (h : LanglandsGroupStatements.IsArtin a f.n) : ∃ r : GaloisGroup K →ₜ* GL (Fin f.n) ℂ, Attached M.fam A f a r := by
  obtain ⟨r, fin, hr⟩ := h
  refine ⟨r, fin, ir f S a r hf fin hr, s_fits M A fd K gK fu fi f S a _ r hf fin hr, ?_⟩
  obtain ⟨E, _, _, r₀, tr, fit⟩ := factor r fin
  obtain ⟨Y, γ, hY, -, s, -, co, -⟩ := sum_of fd gK fu fi E r₀
  obtain ⟨c1, c2⟩ := co a ⟨hY.1, (hr.and fit).mono fun v k => (s v _).2 (k.2 _ k.1)⟩
  exact ⟨fun p e g σ k => (c1 p (e.comp (algebraMap E _)) g _ fun x => (congrArg e (AlgEquiv.restrictNormal_commutes σ E x)).trans (k x)).trans (tr σ),
    fun e w σ k => (c2 (e.comp (algebraMap E _)) w _ fun x => (congrArg e (AlgEquiv.restrictNormal_commutes σ E x)).trans (k x)).trans (tr σ)⟩

theorem artinType (fd : GoodFieldModelHypotheses M) (gK : GoodField K) (fu : FunctorialOnAdmissible K M.fam) (fi : FunctorialInfOnAdmissible K A) (ir : ArtinIrreducible K)
    (ev : ArtinEverywhere K) : HasArtin M.fam A K := fun f S _ hf hI =>
  have ⟨r, fin, h⟩ := ev f (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv⟩) hI
  attached fd gK fu fi ir hf ⟨r, fin, S.eventually_cofinite_notMem.mono fun v hv => h v _ (hf v hv)⟩

open Link.Artin in
theorem quarter (fd : GoodFieldModelHypotheses M) (fu : FunctorialOnAdmissible ℚ M.fam) (fi : FunctorialInfOnAdmissible ℚ A) (ir : ArtinIrreducible ℚ)
    (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f) : LeastEigenvalueAtLevel M.fam A := fun n N χ l φ hφ hΔ => by
  obtain ⟨f, S, a, hn, hS, hf, hI, -, eul⟩ := s_ClassicalHecke_St_Cl1 n N χ l φ hφ
  have hl := (hI (algebraMap ℚ ℂ)).2
  have hN := hφ.2.1.2.1
  have l0 := (leastEigenvalue hC n N χ l φ hφ hΔ).1
  obtain ⟨k, hk, tor⟩ := (zeroCharacter hC f S a _ hf (by rw [show Multiset.replicate f.n (0 : ℂ) = l by rw [l0, hn]]; exact hl)).2
  obtain ⟨m, hm, hχ⟩ := dirichlet hN χ
  obtain ⟨g, hg⟩ := twists_and_conjugates_conjugation ℚ f
  obtain ⟨θ, hθ⟩ := every_place_dirichlet_statement ℚ N χ S hN fun v hv h => hv ((hS v).2 h)
  obtain ⟨e, -⟩ := rational_places_aux_one
  have : Infinite (Pl ℚ) := e.infinite_iff.1 inferInstance
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨t, -, ht, -⟩ := s_ExactTransfers_St_twI ℚ g θ (hθ v₀ hv₀).1.symm
  have hβ : Par t S fun v => (a v).map fun z => χ (Ideal.absNorm v.asIdeal) * conj z := fun v hv => by
    have := ht v _ _ (hg v _ (hf v hv)) (hθ v hv)
    simpa only [Multiset.map_map, Function.comp_def, mul_comm] using this
  have tn : t.n = n + 1 := by rw [← (hβ v₀ hv₀).1, Multiset.card_map, (hf v₀ hv₀).1, hn]
  have tor' : Torsion fun v => (a v).map fun z => χ (Ideal.absNorm v.asIdeal) * conj z := by
    refine ⟨k * m, Nat.mul_pos hk hm, (tor.and (facts hC hβ).unit).mono fun v ⟨h1, h2⟩ w hw => ?_⟩
    have h0 := h2 w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    rw [mul_pow, pow_mul', hχ _ fun h => by simp [h] at h0, pow_mul, ← map_pow, h1 z hz]
    simp
  have := attached fd goodField_rat fu fi ir hβ (I.isArtin ((facts hC hβ).artin tor'))
  rw [tn] at this
  obtain ⟨r, hr⟩ := this
  refine ⟨l0, t, _, r, fun v hv => hβ v fun h => hv ((hS v).1 h), hr, fun p c hp hc => ?_⟩
  obtain ⟨v, -, hv, h⟩ := eul p c hp hc
  refine ⟨v, hv, ?_⟩
  rwa [show Ideal.absNorm v.asIdeal = p from Nat.cast_injective (R := ℝ) hv]

end GeneralLinearForms.GoodFieldModel
