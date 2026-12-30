import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.UnramifiedMembers
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
open ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open ArtinGalois.Aut (Sph Unr)
open LocalCorrespondence (lf)

theorem prime_mem {F : Type} [Field F] [NumberField F] (u : RamanujanSelberg.Pl F) : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 F) ∈ u.asIdeal := by
  have hN : ((Ideal.absNorm u.asIdeal : ℕ) : 𝓞 F) ∈ u.asIdeal := Ideal.absNorm_mem _
  have h0 : Ideal.absNorm u.asIdeal ≠ 0 := fun e => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  rw [← Nat.prod_primeFactorsList h0, Nat.cast_list_prod] at hN
  by_contra hc
  push Not at hc
  have key : ∀ L : List ℕ, (∀ p ∈ L, p.Prime) → (L.map (Nat.cast : ℕ → 𝓞 F)).prod ∈ u.asIdeal → False := by
    intro L
    induction L with
    | nil => intro _ h; exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h))
    | cons p L ih =>
      intro hp h
      rw [List.map_cons, List.prod_cons] at h
      rcases u.isPrime.mem_or_mem h with h | h
      · exact hc p (hp p List.mem_cons_self) h
      · exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h
  exact key _ (fun p hp => Nat.prime_of_mem_primeFactorsList hp) hN

theorem prime_unique {F : Type} [Field F] [NumberField F] (u : RamanujanSelberg.Pl F) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : (p : 𝓞 F) ∈ u.asIdeal) (h' : (q : 𝓞 F) ∈ u.asIdeal) : p = q := by
  by_contra hne
  obtain ⟨x, y, e⟩ := ((Nat.coprime_primes hp hq).2 hne).isCoprime
  refine u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e' := congrArg (Int.cast : ℤ → 𝓞 F) e
  push_cast at e'
  rw [← e']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ h')

theorem avoid_ae {F : Type} [Field F] [NumberField F] (bad : Finset ℕ) :
    ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, ∀ l : ℕ, l.Prime → (l : 𝓞 F) ∈ u.asIdeal → l ∉ bad := by
  have h : ∀ l ∈ bad, ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, l.Prime → (l : 𝓞 F) ∉ u.asIdeal := fun l _ => by
    by_cases hl : l.Prime
    · have h0 : Ideal.span {(l : 𝓞 F)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast hl.ne_zero
      rw [eventually_cofinite]
      refine (Ideal.finite_factors h0).subset fun u hu => ?_
      simp only [Set.mem_setOf_eq, Classical.not_imp, not_not] at hu
      exact Ideal.dvd_span_singleton.mpr hu.2
    · exact Eventually.of_forall fun _ h => absurd h hl
  exact ((eventually_all_finset bad).2 h).mono fun u hu l hl hm hb => hu l hb hl hm

theorem bad_primes {F : Type} [Field F] [NumberField F] {p : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ u in cofinite, p u) :
    ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ u : RamanujanSelberg.Pl F, (l : 𝓞 F) ∈ u.asIdeal → p u := by
  choose g hg using fun u : RamanujanSelberg.Pl F => prime_mem u
  refine ⟨(eventually_cofinite.1 h).toFinset.image g, fun l hl hn u hu => ?_⟩
  by_contra hp
  refine hn (Finset.mem_image.2 ⟨u, (Set.Finite.mem_toFinset _).2 hp, ?_⟩)
  exact prime_unique u (hg u).1 hl (hg u).2 hu

theorem hasDat_rk {F : Type} [Field F] [NumberField F] (hL : LocalCorrespondence.LLC) (φ : Fam F) {b : Dat F} (h : HasDat φ b) : IsPowerSumDatum b φ.n :=
  (h.and φ.unr).mono fun v ⟨hv, hu⟩ => by
    obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 (lf v)).2.2
    obtain ⟨R, hR, hR0, hRt, -⟩ := eigs hu.2 hΦ
    exact ⟨R, hR, hR0, fun m hm => (hv (Φ ^ m) m (by rw [deg_pow, hΦ]; ring) hm).symm.trans (hRt m)⟩

theorem galois_of (M : DworkFamily.St.Fld) [NumberField M] (hg : ArtinGalois.Top.GalQ M) : IsGalois ℚ M := by
  have hn : Normal ℚ M := IntermediateField.normal_iff_forall_map_le'.2 fun g => by
    rintro _ ⟨x, hx, rfl⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup M]
    intro h
    have h' := hg.2 g.symm ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact AlgEquiv.commutes _ q) h.1 h.2
    have h'' := (IntermediateField.mem_fixingSubgroup_iff M _).1 h' x hx
    show h.1 (g x) = g x
    exact g.symm.injective ((show g.symm (h.1 (g x)) = x from h'').trans (g.symm_apply_apply x).symm)
  exact { }

theorem main {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] {K K' : Type} [Field K] [NumberField K]
    [Algebra K M] [Field K'] [NumberField K'] [Algebra K K'] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : CorrespondenceInputs a ε r)
    (σ : RamanujanSelberg.Form K') (hs : Sph σ.φ)
    (s1 : ∃ (k : ℕ) (c : Fin k → ℤ) (ξ : Fin k → RamanujanSelberg.Form M) (Δ : Dat M), (∀ i, (ξ i).n = 1 ∧ Sph (ξ i).φ) ∧
      (Δ = fun w m => ∑ i, (c i : ℂ) * cuspFormDatum (ξ i) w m) ∧ Inv ℚ Δ ∧ (∀ b, IsVirtualSum b → EqAtAlmostAllPlaces (Δ * b) 0 → EqAtAlmostAllPlaces b 0) ∧
      IsVirtualSum (Δ * res M (ind K (cuspFormDatum σ))))
    (bad : Finset ℕ)
    (s3 : ∀ Sg : Finset ℕ, (∀ l ∈ Sg, l.Prime ∧ l ∉ bad) → ∃ χ : RamanujanSelberg.Form K, χ.n = 1 ∧ Sph χ.φ ∧
      (∀ (g : M ≃ₐ[ℚ] M) (ξ : RamanujanSelberg.Form M), (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ξ.n = 1 → Sph ξ.φ →
        ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal → ¬ Unr w ξ.φ) ∧
      ∀ (φ' : Fam K') (φ : Fam K) (φM : Fam M), OfForm r σ φ' → Ind φ' φ → Res φ φM →
        ∃ (S : RamanujanSelberg.RealIsobaricSum M) (X : Fam M), IsSum S ∧ OfSum r S X ∧
          EqAtAlmostAllPlaces (isobaricSumDatum S * res M (cuspFormDatum χ)) (res M (ind ℚ (cuspFormDatum χ * ind K (cuspFormDatum σ)))) ∧
          ∀ l ∈ Sg, ∀ u : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ u.asIdeal → (φM.fin u).Unr ∧
            ∀ μ : (lf u).W →* ℂˣ, (∀ w, LocalCorrespondence.LF.deg w = 0 → μ w = 1) → mult (X.fin u) μ = mult (φM.fin u) μ) :
    Auto (res M (ind K (cuspFormDatum σ))) := by
  obtain ⟨φ', hφ'⟩ := fam H σ hs
  obtain ⟨φ, hφ⟩ := (H.ops.1 a ε r H.isl K K').2.1 φ'
  obtain ⟨φM, hφM⟩ := ((H.ops.1 a ε r H.isl K M).1 φ φ).2.2.2.2
  have hd' : HasDat φ' (cuspFormDatum σ) := by
    have h := ((H.main.comp a ε r H.isl K' (single σ) fun _ => hs).2 φ'
      (((H.ops.1 a ε r H.isl K' K').2.2.2.2.2 σ φ').2 hφ')).2.1
    rwa [show isobaricSumDatum (single σ) = cuspFormDatum σ from funext fun v => funext (isobaricDatum_single_apply σ v)] at h
  have hd : HasDat φM (res M (ind K (cuspFormDatum σ))) :=
    ((H.ops.2.1 a ε r H.isl K M).2.1 φ φM hφM).2.2.2 _ (((H.ops.2.1 a ε r H.isl K K').1 φ' φ hφ).2.2.2 _ hd')
  obtain ⟨k, cc, ξ, Δ, hξ, hΔ, hinv, hcancel, rA, gA, nA, hgs, hA⟩ := s1
  choose cj cjs cjn cjd using fun (γ : M ≃ₐ[ℚ] M) j => conj_form H.main.one H.base.dict γ (gA j) (hgs j)
  let D : Frame M K :=
    { c := ind K (cuspFormDatum σ), nb := φM.n, rk := hasDat_rk H.main.llc φM hd, k := k, cc := cc, ξ := ξ,
      ξ1 := fun i => (hξ i).1, ξs := fun i => (hξ i).2, Δ := Δ, hΔ := hΔ, inv := hinv, cancel := hcancel,
      rA := rA, gA := gA, nA := nA, gs := hgs, hA := hA, cj := cj, cjs := cjs, cjd := cjd }
  obtain ⟨bad2, hbad2⟩ := bad_primes ((eventually_all.2 fun i => unr_ev H (ξ i) (hξ i).2).and
    (eventually_all.2 fun γ => eventually_all.2 fun j => unr_ev H (cj γ j) (cjs γ j)))
  have step : ∀ u : RamanujanSelberg.Pl M, (∀ l : ℕ, l.Prime → (l : 𝓞 M) ∈ u.asIdeal → l ∉ bad ∪ bad2) →
      ∃ U : RamanujanSelberg.RealIsobaricSum M, IsSum U ∧ EqAtAlmostAllPlaces (Δ * isobaricSumDatum U) (Δ * res M D.c) ∧ U.rank = φM.n ∧
        ∀ Φ : (lf u).W, LocalCorrespondence.LF.deg Φ = -1 → ∀ m : ℕ, ∑ j, trAt r (U.f j) u (Φ ^ m) = (φM.fin u).tr (Φ ^ m) := by
    intro u hu
    obtain ⟨l, hl, hlu⟩ := prime_mem u
    obtain ⟨hb, hb2⟩ : l ∉ bad ∧ l ∉ bad2 := by simpa using hu l hl hlu
    obtain ⟨χ, h1, hχ, hram, hsum⟩ := s3 {l} fun l' h => by rw [Finset.mem_singleton.1 h]; exact ⟨hl, hb⟩
    obtain ⟨S, X, hS, hX, hE, hloc⟩ := hsum φ' φ φM hφ' hφ hφM
    have hc := core D H χ h1 hχ S hS hE {w | (l : 𝓞 M) ∈ w.asIdeal} (fun i w hw => (hbad2 l hl hb2 w hw).1 i)
      (fun γ j w hw => (hbad2 l hl hb2 w hw).2 γ j)
      fun γ hγ x hx1 hxs hconj => ⟨u, hlu, hram γ x hγ hx1 hxs hconj l (Finset.mem_singleton_self l) u hlu⟩
    refine ⟨_, part_isSum hS _, hc.1, hc.2, fun Φ hΦ m => ?_⟩
    obtain ⟨θ, hθ, hθsum, -, -⟩ := hX
    obtain ⟨hMu, hmult⟩ := hloc l (Finset.mem_singleton_self l) u hlu
    rw [part_sum S _ (fun g => trAt r g u (Φ ^ m)),
      Finset.sum_congr rfl fun i _ => trAt_eq H (hS.2 i) (hθ i) u (Φ ^ m)]
    refine eigs_le (fun i => by simp [hS.1 i]) (hθsum u) hMu.2 hΦ _ (fun i hi => ?_)
      (fun z => hmult _ fun w hw => unramifiedQuasiCharacter_eq_one_of_deg_eq_zero z w hw) ?_ m
    · exact ((fam_unr H (hθ i) u).2 ((Finset.mem_filter.1 hi).2 u hlu)).2
    · rw [Finset.sum_congr rfl fun i _ => form_n H (hθ i), ← part_sum S _ fun g => g.n]
      exact hc.2
  have : Infinite (RamanujanSelberg.Pl M) := SymplecticTransfer.infPl
  obtain ⟨u0, hu0⟩ := (avoid_ae (F := M) (bad ∪ bad2)).exists
  obtain ⟨U0, hU0, hU0e, hU0r, -⟩ := step u0 hu0
  refine ⟨U0, hU0, (((avoid_ae (F := M) (bad ∪ bad2)).and (ArtinGaloisProofs.WeakTransferDataEquality.sph_all hU0.2)).and hd).mono
    fun u ⟨⟨hu, hsat⟩, hdu⟩ m hm => ?_⟩
  obtain ⟨U, hU, hUe, -, htr⟩ := step u hu
  have h0 : EqAtAlmostAllPlaces (isobaricSumDatum U - isobaricSumDatum U0) 0 := hcancel _ (virtual_sub (virtual_datS_of_isSum hU) (virtual_datS_of_isSum hU0))
    ((hUe.and hU0e).mono fun w ⟨e1, e2⟩ m hm => by
      have e1' := e1 m hm
      have e2' := e2 m hm
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply] at e1' e2' ⊢
      rw [mul_sub, e1', e2', sub_self])
  obtain ⟨Φ, hΦ⟩ := (H.main.llc.2.1.1 (lf u)).2.2
  rw [← hdu (Φ ^ m) m (by rw [deg_pow, hΦ]; ring) hm, ← htr Φ hΦ m,
    sum_eq_of_ae_eq_of_near_invariant H.base.smo U.f U0.f hU.2 hU0.2 (h0.mono fun w hw m hm => by
      have e := hw m hm
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, isobaricDatum_apply_eq_sum_of_unitary hU.1, isobaricDatum_apply_eq_sum_of_unitary hU0.1] at e
      exact e) (fun g => trAt r g u (Φ ^ m)) (fun g g' hg hg' hn => trAt_near H hg hg' hn u _),
    isobaricDatum_apply_eq_sum_of_unitary hU0.1]
  exact Finset.sum_congr rfl fun j _ => by
    obtain ⟨t, ht⟩ := hsat j
    exact trAt_sat H (hU0.2 j) ht hΦ m

end ArtinGaloisProofs.UnramifiedTensorGaloisPlaces

namespace ArtinGalois.EN
open ArtinGaloisProofs.UnramifiedTensorGaloisPlaces

theorem restrictedInductionSumReduction_holds : RestrictedInductionSumReduction := by
  intro hM hB hO h1 h3 K K' M _ _ _ h h' hK hg hMi hbK hbM hsol
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  letI := ArtinGalois.Top.alg h
  letI := ArtinGalois.Top.alg h'
  intro σ hs hgd
  haveI : IsGalois ℚ M := galois_of M hg
  obtain ⟨bad, hbad⟩ := h3 a ε r hL K K' M h h' hK hg hMi hbK hbM hsol σ hs hgd
  exact main ⟨hM, hB, hO, hL⟩ σ hs (h1 K K' M h h' hK hg hMi hbK hbM hsol σ hs hgd) bad fun Sg hSg => by
    obtain ⟨χ, c1, c2, c3, c4⟩ := hbad Sg hSg
    exact ⟨χ, c1, c2, c3, fun φ' φ φM e1 e2 e3 => (c4 φ' φ φM e1 e2 e3).2⟩

end ArtinGalois.EN
