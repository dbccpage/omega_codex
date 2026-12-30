import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisClosureBaseChange.RankLowerBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FiniteCandidateSelection
open ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
open ArtinGalois.Aut (Sph Unr)
open LocalCorrespondence (lf)

theorem main {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] {K K' : Type} [Field K] [NumberField K]
    [Algebra K M] [Field K'] [NumberField K'] [Algebra K K'] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : CorrespondenceInputs a ε r)
    (σ : RamanujanSelberg.Form K') (hs : Sph σ.φ) (hU : Auto (res M (ind K (cuspFormDatum σ))))
    (exists_place_above₆ : ∀ P : RamanujanSelberg.Form M, Sph P.φ → ∃ (k : ℕ) (g : Fin k → RamanujanSelberg.Form K), ∀ π : RamanujanSelberg.Form K, Sph π.φ →
      ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum P) 0 → ∃ i, Near π (g i))
    (hA : ∀ π : RamanujanSelberg.Form K, Sph π.φ → ∃ (k : ℕ) (f : Fin k → RamanujanSelberg.Form M), (∀ i, Sph (f i).φ) ∧
      EqAtAlmostAllPlaces (ArtinGaloisProofs.BaseChangeFibres.formFamilySum f) (res M (cuspFormDatum π)))
    (bad : Finset ℕ)
    (s3 : ∀ Sg : Finset ℕ, (∀ l ∈ Sg, l.Prime ∧ l ∉ bad) → ∃ χ : RamanujanSelberg.Form K, χ.n = 1 ∧ Sph χ.φ ∧
      (∀ (g : M ≃ₐ[ℚ] M) (ξ : RamanujanSelberg.Form M), (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ξ.n = 1 → Sph ξ.φ →
        ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal → ¬ Unr w ξ.φ) ∧
      ∀ (φ' : Fam K') (φ : Fam K) (φM : Fam M), OfForm r σ φ' → Ind φ' φ → Res φ φM →
        (∃ (S : RamanujanSelberg.RealIsobaricSum K) (X : Fam K), IsSum S ∧ OfSum r S X ∧
          EqAtAlmostAllPlaces (isobaricSumDatum S * cuspFormDatum χ) (res K (ind ℚ (cuspFormDatum χ * ind K (cuspFormDatum σ)))) ∧
          ∀ l ∈ Sg, ∀ u : RamanujanSelberg.Pl K, (l : 𝓞 K) ∈ u.asIdeal → (φ.fin u).Unr ∧
            ∀ μ : (lf u).W →* ℂˣ, (∀ w, LocalCorrespondence.LF.deg w = 0 → μ w = 1) → mult (X.fin u) μ = mult (φ.fin u) μ) ∧
        ∃ (S : RamanujanSelberg.RealIsobaricSum M) (X : Fam M), IsSum S ∧ OfSum r S X ∧
          EqAtAlmostAllPlaces (isobaricSumDatum S * res M (cuspFormDatum χ)) (res M (ind ℚ (cuspFormDatum χ * ind K (cuspFormDatum σ)))) ∧
          ∀ l ∈ Sg, ∀ u : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ u.asIdeal → (φM.fin u).Unr ∧
            ∀ μ : (lf u).W →* ℂˣ, (∀ w, LocalCorrespondence.LF.deg w = 0 → μ w = 1) → mult (X.fin u) μ = mult (φM.fin u) μ) :
    ∃ S : RamanujanSelberg.RealIsobaricSum K, ArtinGalois.Aut.WeakInd σ S := by
  obtain ⟨U, hUs, hUe⟩ := hU
  obtain ⟨φ', hφ'⟩ := fam H σ hs
  obtain ⟨φ, hφ⟩ := (H.ops.1 a ε r H.isl K K').2.1 φ'
  obtain ⟨φM, hφM⟩ := ((H.ops.1 a ε r H.isl K M).1 φ φ).2.2.2.2
  have hd' : HasDat φ' (cuspFormDatum σ) := by
    have h := ((H.main.comp a ε r H.isl K' (single σ) fun _ => hs).2 φ'
      (((H.ops.1 a ε r H.isl K' K').2.2.2.2.2 σ φ').2 hφ')).2.1
    rwa [show isobaricSumDatum (single σ) = cuspFormDatum σ from funext fun v => funext (isobaricDatum_single_apply σ v)] at h
  have hd : HasDat φ (ind K (cuspFormDatum σ)) := ((H.ops.2.1 a ε r H.isl K K').1 φ' φ hφ).2.2.2 _ hd'
  have hrk : IsPowerSumDatum (res M (ind K (cuspFormDatum σ))) φ.n := rk_res (hasDat_rk H.main.llc φ hd)
  obtain ⟨-, -, o, ⟨o1, os, -⟩, hod⟩ := H.base.tw M
  choose cj cjs cjn cjd using fun (γ : M ≃ₐ[ℚ] M) (j : Fin U.r) =>
    conj_form H.main.one H.base.dict γ (U.f j) (hUs.2 j)
  obtain ⟨D, hDc, hDn, hDΔ⟩ : ∃ D : Frame M K, D.c = ind K (cuspFormDatum σ) ∧ D.nb = φ.n ∧ EqAtAlmostAllPlaces D.Δ 1 := ⟨
    { c := ind K (cuspFormDatum σ), nb := φ.n, rk := hrk, k := 1, cc := fun _ => 1, ξ := fun _ => o,
      ξ1 := fun _ => o1, ξs := fun _ => os, Δ := cuspFormDatum o,
      hΔ := funext fun w => funext fun m => by simp
      inv := fun γ => (hod.and (eventually_cofinite_ratGaloisPlace γ hod)).mono fun w ⟨e1, e2⟩ w' hw' m hm => by
        obtain rfl : w' = gpl γ w := HeightOneSpectrum.ext hw'
        simp [e1 m hm, e2 m hm]
      cancel := fun b _ hb => (hb.and hod).mono fun w ⟨e1, e2⟩ m hm => by simpa [e2 m hm] using e1 m hm
      rA := U.r, gA := U.f, nA := fun _ => 1, gs := hUs.2,
      hA := (hUe.and hod).mono fun w ⟨e1, e2⟩ m hm => by simp [e1 m hm, e2 m hm, isobaricDatum_apply_eq_sum_of_unitary hUs.1]
      cj := cj, cjs := cjs, cjd := cjd }, rfl, rfl, hod⟩
  choose kk gg hgg using fun k : Fin U.r => exists_place_above₆ (U.f k) (hUs.2 k)
  obtain ⟨J, _, g, gs, hG⟩ : ∃ (J : Type) (_ : Fintype J) (g : J → RamanujanSelberg.Form K), (∀ j, Sph (g j).φ) ∧
      ∀ π : RamanujanSelberg.Form K, Sph π.φ → ∀ k, ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum (U.f k)) 0 → ∃ j, Near π (g j) := by
    refine ⟨{p : Σ k : Fin U.r, Fin (kk k) // ∃ π : RamanujanSelberg.Form K, Sph π.φ ∧ Near π (gg p.1 p.2)}, inferInstance,
      fun p => p.2.choose, fun p => p.2.choose_spec.1, fun π hπ k hne => ?_⟩
    obtain ⟨i, hi⟩ := hgg k π hπ hne
    exact ⟨⟨⟨k, i⟩, π, hπ, hi⟩, ae_trans hi (ae_symm (Exists.choose_spec (p := fun ρ : RamanujanSelberg.Form K =>
      Sph ρ.φ ∧ Near ρ (gg k i)) ⟨π, hπ, hi⟩).2)⟩
  obtain ⟨bad2, hbad2⟩ := bad_primes ((eventually_all.2 fun i => unr_ev H (D.ξ i) (D.ξs i)).and
    (eventually_all.2 fun γ => eventually_all.2 fun j => unr_ev H (D.cj γ j) (D.cjs γ j)))
  obtain ⟨bad3, hbad3⟩ := bad_primes (eventually_all.2 fun j => unr_ev H (g j) (gs j))
  let Good : ℕ → Prop := fun l => l.Prime ∧ l ∉ bad ∪ bad2 ∪ bad3
  let Q : (J → Fin (φ.n + 1)) → ℕ → Prop := fun c l => ∀ u : RamanujanSelberg.Pl K, (l : 𝓞 K) ∈ u.asIdeal →
    ∀ Φ : (lf u).W, LocalCorrespondence.LF.deg Φ = -1 → ∀ m : ℕ,
      ∑ j, ((c j : ℕ) : ℂ) * trAt r (g j) u (Φ ^ m) = (φ.fin u).tr (Φ ^ m)
  have step : ∀ Sg : Finset ℕ, (∀ l ∈ Sg, Good l) → ∃ c, ∀ l ∈ Sg, Q c l := by
    intro Sg hSg
    rcases Sg.eq_empty_or_nonempty with rfl | ⟨l0, hl0⟩
    · exact ⟨fun _ => 0, by simp⟩
    have hgd : ∀ l ∈ Sg, l.Prime ∧ l ∉ bad ∧ l ∉ bad2 ∧ l ∉ bad3 := fun l hl => by
      simpa [Good, and_assoc] using hSg l hl
    obtain ⟨χ, h1, hχ, hram, hsum⟩ := s3 Sg fun l hl => ⟨(hgd l hl).1, (hgd l hl).2.1⟩
    obtain ⟨⟨S, X, hS, hX, hE, hloc⟩, SM, XM, hSM, -, hEM, -⟩ := hsum φ' φ φM hφ' hφ hφM
    obtain ⟨θ, hθ, hθsum, -, -⟩ := hX
    obtain ⟨w0, hw0⟩ := exists_place_above_prime (F := M) (hgd l0 hl0).1
    rw [← hDc] at hE hEM
    have hge := rank_ge H D hDΔ U hUs (hDc ▸ hUe) g hG hA χ h1 hχ S hS hE SM hSM hEM {w | (l0 : 𝓞 M) ∈ w.asIdeal}
        (fun i w hw => (hbad2 l0 (hgd l0 hl0).1 (hgd l0 hl0).2.2.1 w hw).1 i)
        (fun γ j w hw => (hbad2 l0 (hgd l0 hl0).1 (hgd l0 hl0).2.2.1 w hw).2 γ j)
        fun γ hγ x hx1 hxs hconj => ⟨w0, hw0, hram γ x hγ hx1 hxs hconj l0 hl0 w0 hw0⟩
    rw [hDn] at hge
    obtain ⟨I, hI⟩ : ∃ I : Finset (Fin S.r), I = Finset.univ.filter fun i => ∃ j, Near (S.f i) (g j) := ⟨_, rfl⟩
    replace hge : φ.n ≤ ∑ i ∈ I, (θ i).n := by
      rw [hI, Finset.sum_congr rfl fun i _ => form_n H (hθ i)]
      refine hge.trans_eq (Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl)
      simp
    choose h hh using fun i : I => (Finset.mem_filter.1 ((Finset.ext_iff.1 hI i.1).1 i.2)).2
    have hunr : ∀ l ∈ Sg, ∀ u : RamanujanSelberg.Pl K, (l : 𝓞 K) ∈ u.asIdeal → ∀ i ∈ I, ((θ i).fin u).inv = ⊤ :=
      fun l hl u hu i hi => ((fam_unr H (hθ i) u).2 ((unr_near H (hS.2 i) (gs _) (hh ⟨i, hi⟩) u).2
        (hbad3 l (hgd l hl).1 (hgd l hl).2.2.2 u hu _))).2
    have hsum_eq : ∑ i ∈ I, (θ i).n = φ.n := by
      obtain ⟨u0, hu0⟩ := exists_place_above_prime (F := K) (hgd l0 hl0).1
      obtain ⟨Φ, hΦ⟩ := (H.main.llc.2.1.1 (lf u0)).2.2
      obtain ⟨hφu, hmult⟩ := hloc l0 hl0 u0 hu0
      exact eigs_ge (fun i => by simp [hS.1 i]) (hθsum u0) hφu.2 hΦ I (hunr l0 hl0 u0 hu0)
        (fun z => hmult _ fun w hw => unramifiedQuasiCharacter_eq_one_of_deg_eq_zero z w hw)
        hge
    have hcard : I.card ≤ φ.n := by
      rw [← hsum_eq, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i _ => form_n H (hθ i) ▸ (S.f i).pos
    refine ⟨fun j => ⟨(Finset.univ.filter fun i : I => h i = j).card, Nat.lt_succ_of_le
      ((Finset.card_le_univ _).trans ((Fintype.card_coe I).trans_le hcard))⟩, fun l hl u hu Φ hΦ m => ?_⟩
    obtain ⟨hφu, hmult⟩ := hloc l hl u hu
    rw [← eigs_le (fun i => by simp [hS.1 i]) (hθsum u) hφu.2 hΦ I (hunr l hl u hu)
      (fun z => hmult _ fun w hw => unramifiedQuasiCharacter_eq_one_of_deg_eq_zero z w hw) hsum_eq m, ← Finset.sum_coe_sort I,
      ← Finset.sum_fiberwise (Finset.univ : Finset I) h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← trAt_eq H (hS.2 i.1) (hθ i.1) u, ← (Finset.mem_filter.1 hi).2]
    exact (trAt_near H (hS.2 i.1) (gs _) (hh i) u _).symm
  obtain ⟨c, hc⟩ : ∃ c, ∀ l, Good l → Q c l := by
    by_contra hno
    push Not at hno
    choose lb hlb hnQ using hno
    obtain ⟨c, hc⟩ := step (Finset.univ.image lb) fun l hl => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hl
      exact hlb c
    exact hnQ c (hc _ (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩))
  let e := (Fintype.equivFin (Σ j : J, Fin (c j : ℕ))).symm
  let B : RamanujanSelberg.RealIsobaricSum K := ⟨Fintype.card (Σ j : J, Fin (c j : ℕ)), fun i => g (e i).1, fun _ => 0⟩
  have hB : IsSum B := ⟨fun _ => rfl, fun _ => gs _⟩
  refine ⟨B, ((H.base.dict K K').1 σ B hs hB).2 ?_⟩
  refine (((avoid_ae (F := K) (bad ∪ bad2 ∪ bad3)).and (eventually_all.2 fun j => gs j)).and hd).mono
    fun u ⟨⟨hu, hsat⟩, hdu⟩ m hm => ?_
  obtain ⟨l, hl, hlu⟩ := prime_mem u
  obtain ⟨Φ, hΦ⟩ := (H.main.llc.2.1.1 (lf u)).2.2
  rw [← hdu (Φ ^ m) m (by rw [deg_pow, hΦ]; ring) hm, ← hc l ⟨hl, hu l hl hlu⟩ u hlu Φ hΦ m, isobaricDatum_apply_eq_sum_of_unitary hB.1]
  rw [show ∑ i, cuspFormDatum (B.f i) u m = ∑ p : (Σ j : J, Fin (c j : ℕ)), cuspFormDatum (g p.1) u m from
    e.sum_comp fun p => cuspFormDatum (g p.1) u m, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨t, ht⟩ := hsat j
  show ∑ _y : Fin (c j : ℕ), cuspFormDatum (g j) u m = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, trAt_sat H (gs j) ht hΦ m]

end ArtinGaloisProofs.FiniteCandidateSelection

namespace ArtinGalois.LocalConstantInductionReductions
open ArtinGaloisProofs.UnramifiedTensorGaloisPlaces (CorrespondenceInputs galois_of)
open ArtinGalois.Pair ArtinGalois.E

theorem weakInductionExistsReduction_holds : ArtinGalois.LocalConstantInductionReductions.WeakInductionExistsReduction := by
  intro _ hM hB hO h53 h3 h4 K K' M _ _ _ h h' hK hg hMi hbK hbM hsol
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  let _ := ArtinGalois.Top.alg h
  let _ := ArtinGalois.Top.alg h'
  intro σ hs hgd
  have : IsGalois ℚ M := galois_of M hg
  obtain ⟨bad, hbad⟩ := h53 a ε r hL K K' M h h' hK hg hMi hbK hbM hsol σ hs hgd
  refine ArtinGaloisProofs.FiniteCandidateSelection.main ⟨hM, hB, hO, hL⟩ σ hs (h3 K K' M h h' hK hg hMi hbK hbM hsol σ hs hgd)
    (fun P hP => (h4 K K' M h h' hK hg hMi hbK hbM hsol P hP).1) (fun π hπ => ?_) bad hbad
  have hid : ∀ x : K, @algebraMap K K _ _ (ArtinGalois.Top.alg (le_refl K)) x = x := fun x => Subtype.ext rfl
  obtain ⟨S, hS, hSe⟩ := h3 K K M le_rfl h' hK hg hMi hbK hbM hsol π hπ (hsol π hπ)
  refine ⟨S.r, S.f, hS.2, ?_⟩
  rw [← ArtinGaloisProofs.BaseChangeFibres.datS_formFamilySum hS]
  refine ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hSe) (ArtinGaloisProofs.BaseChangeFibres.res_ae' ?_)
  exact Filter.Eventually.of_forall fun v m _ =>
    @ArtinGaloisProofs.BaseChangeFibres.ind_self _ _ _ (ArtinGalois.Top.alg (le_refl K)) hid (cuspFormDatum π) v m

end ArtinGalois.LocalConstantInductionReductions
