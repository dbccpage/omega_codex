import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.RestrictionMembers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.LocalMultiplicities
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFibres
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Par ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

section gen
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem norm_char (hn : NormChar) (hd : WeakTransferIffDataEq) (χ : RamanujanSelberg.Form F) (h1 : χ.n = 1) (hs : Sph χ.φ) :
    ∃ g : RamanujanSelberg.Form K, g.n = 1 ∧ Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (res K (cuspFormDatum χ)) := by
  obtain ⟨g, hg⟩ := hn F K χ h1 hs
  obtain ⟨-, hd2, -, hd4⟩ := hd F K
  have hS := hd4 χ (single g) hg.1
  refine ⟨g, (by simpa [RamanujanSelberg.RealIsobaricSum.rank, single, h1] using hg.1.2.2.1 : _ ∧ g.n = 1).2, hS.2 (0 : Fin 1), ?_⟩
  filter_upwards [(hd2 χ (single g) hs hS).1 hg.1] with w hw m hm
  have e : isobaricSumDatum (single g) w m = cuspFormDatum g w m := by
    show ∑ i : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    simp [single]
  rw [← e, hw m hm]

theorem twist_fam (htw : InducedDatumApproximation.Tw) {ι : Type} [Fintype ι] {f : ι → RamanujanSelberg.Form F} (hf : ∀ i, Sph (f i).φ) {χ : RamanujanSelberg.Form F}
    (h1 : χ.n = 1) (hs : Sph χ.φ) : ∃ g : ι → RamanujanSelberg.Form F, (∀ i, Sph (g i).φ) ∧
      (∀ i, EqAtAlmostAllPlaces (cuspFormDatum (g i)) (cuspFormDatum (f i) * cuspFormDatum χ)) ∧ EqAtAlmostAllPlaces (formFamilySum g) (formFamilySum f * cuspFormDatum χ) := by
  choose g hg _ hge using fun i => (htw F).1 (f i) χ (hf i) hs h1
  refine ⟨g, hg, hge, ae_trans (ae_sum hge) (Eventually.of_forall fun v m _ => ?_)⟩
  simp [formFamilySum, Finset.sum_mul]

theorem exists_prime_mem (w : RamanujanSelberg.Pl F) : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 F) ∈ w.asIdeal := by
  haveI := w.isPrime
  haveI : Finite (𝓞 F ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  haveI : IsDomain (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.isDomain _
  refine ⟨ringChar (𝓞 F ⧸ w.asIdeal), CharP.char_is_prime (𝓞 F ⧸ w.asIdeal) _, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [map_natCast]
  exact ringChar.Nat.cast_ringChar

theorem good_prime (bad : Finset ℕ) :
    ∀ᶠ w : RamanujanSelberg.Pl F in cofinite, ∃ l : ℕ, l.Prime ∧ l ∉ bad ∧ (l : 𝓞 F) ∈ w.asIdeal := by
  have h : ∀ᶠ w : RamanujanSelberg.Pl F in cofinite, ∀ l ∈ bad, l.Prime → (l : 𝓞 F) ∉ w.asIdeal := by
    refine (eventually_all_finset bad).2 fun l _ => ?_
    by_cases hl : l.Prime
    · have hI : Ideal.span {(l : 𝓞 F)} ≠ ⊥ := by simpa using hl.ne_zero
      refine eventually_cofinite.2 ((Ideal.finite_factors hI).subset fun w hw => ?_)
      simp only [hl, forall_const, not_not, Set.mem_setOf_eq] at hw ⊢
      exact Ideal.dvd_span_singleton.2 hw
    · exact Eventually.of_forall fun _ h => absurd h hl
  filter_upwards [h] with w hw
  obtain ⟨l, hl, hlw⟩ := exists_prime_mem w
  exact ⟨l, hl, fun hb => hw l hb hl hlw, hlw⟩

theorem nat_mem_under {w : RamanujanSelberg.Pl K} {l : ℕ} (h : (l : 𝓞 K) ∈ w.asIdeal) :
    (l : 𝓞 F) ∈ (w.under (𝓞 F)).asIdeal :=
  (mem_under w (l : 𝓞 F) (l : 𝓞 K) (by simp)).2 h

end gen

theorem conjugate_datum_mul {M : Type} [Field M] [NumberField M] (t : M ≃ₐ[ℚ] M) (a b : Dat M) :
    conjugateDatum t (a * b) = conjugateDatum t a * conjugateDatum t b := rfl

theorem conjugate_datum_inv_cancel {M : Type} [Field M] [NumberField M] (t : M ≃ₐ[ℚ] M) (a : Dat M) : conjugateDatum t⁻¹ (conjugateDatum t a) = a := by
  funext w m
  exact congrArg (a · m) (conjPlace_conjPlace_inv w)

section galois
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem conjugate_datum_res_of_fixes (t : M ≃ₐ[ℚ] M) (ht : ∀ x : K, t (algebraMap K M x) = algebraMap K M x) (a : Dat K) :
    conjugateDatum t (res M a) = res M a := by
  have ht' : ∀ x : K, t⁻¹ (algebraMap K M x) = algebraMap K M x := fun x => t.symm_apply_eq.2 (ht x).symm
  funext w m
  have hu : (cj t w).under (𝓞 K) = w.under (𝓞 K) := by
    ext x
    show algebraMap (𝓞 K) (𝓞 M) x ∈ t • w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 M) x ∈ w.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [show t⁻¹ • algebraMap (𝓞 K) (𝓞 M) x = algebraMap (𝓞 K) (𝓞 M) x from RingOfIntegers.ext (ht' (x : K))]
  have hfd : ArtinGaloisProofs.e_adj.fd K (cj t w) = ArtinGaloisProofs.e_adj.fd K w := by
    have h : RamanujanSelberg.q (w.under (𝓞 K)) ^ ArtinGaloisProofs.e_adj.fd K (cj t w) = RamanujanSelberg.q (w.under (𝓞 K)) ^ ArtinGaloisProofs.e_adj.fd K w := by
      rw [← ArtinGaloisProofs.e_adj.q_under (F := K) w]
      conv_lhs => rw [← hu]
      rw [← ArtinGaloisProofs.e_adj.q_under (F := K) (cj t w), residueCard_conjPlace₇]
    exact pow_right_injective₀ (zero_lt_one.trans (one_lt_q _)) (one_lt_q _).ne' h
  show a _ (ArtinGaloisProofs.e_adj.fd K (cj t w) * m) = a _ (ArtinGaloisProofs.e_adj.fd K w * m)
  rw [hu, hfd]

variable [IsGalois ℚ M]

theorem conjugate {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hΦ : ∀ u : RamanujanSelberg.Pl K, ∃ Φ : (lf u).W, LocalCorrespondence.LF.deg Φ = -1) (ho : Orth) (hl : LuoRudnickSarnakExponentBound) (hone : One) (hd : WeakTransferIffDataEq)
    (htw : InducedDatumApproximation.Tw) (hnc : NormChar) (hco : Comp) (hox : OpsEx) (hct : CompTw) (hnp : NearPar)
    (hiK : ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd f S)
    (hiM : ∀ f : RamanujanSelberg.Form M, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd f S)
    (hbK : ∀ f : RamanujanSelberg.Form ℚ, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC f S)
    (hbM : ∀ f : RamanujanSelberg.Form ℚ, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum M, WeakBC f S)
    (hA : ∀ π : RamanujanSelberg.Form K, Sph π.φ → ∃ (k : ℕ) (f : Fin k → RamanujanSelberg.Form M), (∀ i, Sph (f i).φ) ∧
      EqAtAlmostAllPlaces (formFamilySum f) (res M (cuspFormDatum π)))
    (hE : ∀ π : RamanujanSelberg.Form K, Sph π.φ → ∃ bad : Finset ℕ, ∀ Sg : Finset ℕ, (∀ l ∈ Sg, l.Prime ∧ l ∉ bad) →
      ∃ χ : RamanujanSelberg.Form K, χ.n = 1 ∧ Sph χ.φ ∧ (∀ (g : M ≃ₐ[ℚ] M) (ξ : RamanujanSelberg.Form M),
        (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ξ.n = 1 → Sph ξ.φ →
        ConjTw g (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∀ l ∈ Sg, ∀ w : RamanujanSelberg.Pl M, (l : 𝓞 M) ∈ w.asIdeal →
          ¬ Unr w ξ.φ) ∧
        ∃ (S : RamanujanSelberg.RealIsobaricSum K) (X φ : Fam K), φ.n = π.n ∧ IsSum S ∧ OfSum r S X ∧
          EqAtAlmostAllPlaces (isobaricSumDatum S * cuspFormDatum χ) (res K (ind ℚ (cuspFormDatum χ * cuspFormDatum π))) ∧ ∀ l ∈ Sg, ∀ u : RamanujanSelberg.Pl K, (l : 𝓞 K) ∈ u.asIdeal →
            ∀ μ : (lf u).W →* ℂˣ, (∀ w, LocalCorrespondence.LF.deg w = 0 → μ w = 1) → mult (X.fin u) μ = mult (φ.fin u) μ)
    (P : RamanujanSelberg.Form M) (hP : Sph P.φ) (π : RamanujanSelberg.Form K) (P' : RamanujanSelberg.Form M) (hπ : Sph π.φ) (hP' : Sph P'.φ)
    (hne : ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum P) 0) (hne' : ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum P') 0) :
    ∃ s : M ≃ₐ[K] M, ConjTw s (cuspFormDatum P') (cuspFormDatum P) := by
  obtain ⟨k, fM, hfM, hfMe⟩ := hA π hπ
  have gπ := hasPowerSaving_res (K := M) (hasPowerSaving_formDatum hl π hπ)
  have hm := (mem_iff ho hl hfM gπ hfMe hP).1 hne
  have hm' := (mem_iff ho hl hfM gπ hfMe hP').1 hne'
  obtain ⟨bad, hbad⟩ := hE π hπ
  choose C hC hCe using fun t : M ≃ₐ[ℚ] M => conj_form hone hd t P hP
  obtain ⟨w, ⟨bP', hbP'⟩, hbC, ⟨bπ, hbπ⟩, l, hlp, hlb, hlw⟩ :=
    (hP'.and ((eventually_all.2 hC).and ((ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := M) hπ).and (good_prime bad)))).exists
  obtain ⟨χ, hχn, hχ, hsep, S, X, φ, hφn, hS, hX, hSe, hmult⟩ := hbad {l} (by simp [hlp, hlb])
  obtain ⟨Φ, hΦ'⟩ := hΦ (w.under (𝓞 K))
  have hone' := near_le_one hnp hL hπ hφn hS hX hbπ hΦ'
    (hmult l (Finset.mem_singleton_self l) _ (nat_mem_under hlw))
  obtain ⟨ξ₀, hξn, hξ, hξe⟩ := norm_char (K := M) hnc hd χ hχn hχ
  obtain ⟨g, hg, -, hge⟩ := (htw K).1 π χ hπ hχ hχn
  obtain ⟨h, hh, -, hhe⟩ := (htw M).1 P ξ₀ hP hξ hξn
  obtain ⟨h', hh', -, hhe'⟩ := (htw M).1 P' ξ₀ hP' hξ hξn
  obtain ⟨fg, hfg, hfge, hfgd⟩ := twist_fam htw hfM hξn hξ
  have hfgres : EqAtAlmostAllPlaces (formFamilySum fg) (res M (cuspFormDatum g)) :=
    ae_trans hfgd (ae_trans (ae_mul hfMe hξe) (ae_symm (res_ae' hge)))
  have tw_mem : ∀ {Q Q' : RamanujanSelberg.Form M}, EqAtAlmostAllPlaces (cuspFormDatum Q') (cuspFormDatum Q * cuspFormDatum ξ₀) → 0 < cnt fM Q → 0 < cnt fg Q' := by
    intro Q Q' hQ hc
    obtain ⟨i, hi⟩ := cnt_pos.1 hc
    exact cnt_pos.2 ⟨i, ae_trans (hfge i) (ae_trans (ae_mul hi (Eventually.of_forall fun _ _ _ => rfl)) (ae_symm hQ))⟩
  obtain ⟨rp, p, hp, hpe⟩ := exists_form_family_ae_eq_induced hd hiK g hg
  choose d T hT hTe using fun j => exists_formFamilySum_ae_res_of_weakBaseChange hd hbM (p j) (hp j)
  choose d' T' hT' hT'e using fun j => exists_formFamilySum_ae_res_of_weakBaseChange hd hbK (p j) (hp j)
  obtain ⟨j, hj⟩ := (members ho hl hone hd hfg hfgres hpe hT hTe hh).1 (tw_mem hhe hm)
  obtain ⟨j', hj'⟩ := (members ho hl hone hd hfg hfgres hpe hT hTe hh').1 (tw_mem hhe' hm')
  have hjj : j' = j := by
    obtain ⟨e, he, hee, hed⟩ := twist_fam htw hS.2 hχn hχ
    let U : (Σ j, Fin (d' j)) → RamanujanSelberg.Form K := fun q => T' q.1 q.2
    have hU : EqAtAlmostAllPlaces (formFamilySum e) (formFamilySum U) := by
      refine ae_trans hed ?_
      rw [← datS_formFamilySum hS]
      refine ae_trans hSe (ae_trans (res_ae' (ind_ae' ?_)) (ae_trans (ae_symm (res_ae' hpe)) ?_))
      · filter_upwards [hge] with v hv m hm
        simp only [Pi.mul_apply, hv m hm, mul_comm]
      · refine ae_trans (ae_sum fun j => ae_symm (hT'e j)) (Eventually.of_forall fun v m _ => ?_)
        simp [formFamilySum, U, Fintype.sum_sigma]
    have hle : cnt U g ≤ 1 := by
      rw [← cnt_ae ho hl he (fun q => hT' _ _) hU hg]
      refine le_trans (Finset.card_le_card fun i hi => ?_) hone'
      refine Finset.mem_filter.2 ⟨Finset.mem_univ i, mul_cancel_char hχn hχ ?_⟩
      exact ae_trans (ae_symm (hee i)) (ae_trans (Finset.mem_filter.1 hi).2 hge)
    have hex : ∀ j, ∃ l, Pair.Near (T' j l) g := fun j => cnt_pos.1 <| by
      rw [← cnt_adj ho hl hp (hT' j) hg (hp j) hpe (hT'e j)]
      exact cnt_pos.2 ⟨j, Eventually.of_forall fun _ _ _ => rfl⟩
    obtain ⟨l₁, h₁⟩ := hex j'
    obtain ⟨l₂, h₂⟩ := hex j
    have := Finset.card_le_one.1 hle ⟨j', l₁⟩ (by simpa using h₁) ⟨j, l₂⟩ (by simpa using h₂)
    exact congrArg Sigma.fst this
  subst hjj
  obtain ⟨rq, q, hq, hqe⟩ := exists_form_family_ae_eq_induced hd hiM h hh
  obtain ⟨i, hi⟩ := cnt_pos.1 ((cnt_adj ho hl hq (hT j') hh (hp j') hqe (hTe j')).symm ▸ hj)
  choose dq Tq hTq hTqe using fun i => exists_formFamilySum_ae_res_of_weakBaseChange hd hbM (q i) (hq i)
  have hqj : 0 < cnt (Tq i) h' := by
    rw [cnt_ae ho hl (hTq i) (hT j') (ae_trans (hTqe i) (ae_trans (res_ae' hi) (ae_symm (hTe j')))) hh']
    exact hj'
  have hhd : EqAtAlmostAllPlaces (formFamilySum fun _ : Unit => h) (res M (cuspFormDatum h)) := by
    rw [res_self (fun _ => rfl)]
    exact Eventually.of_forall fun v m _ => by simp [formFamilySum]
  obtain ⟨-, t, ht⟩ := (members (K := M) ho hl hone hd (fun _ : Unit => hh) hhd hqe hTq hTqe hh').2 i hqj
  have ht2 : EqAtAlmostAllPlaces (conjugateDatum t (cuspFormDatum P) * conjugateDatum t (cuspFormDatum ξ₀)) (cuspFormDatum P' * cuspFormDatum ξ₀) :=
    ae_trans (ae_symm (conjugate_datum_ae_eq (t := t) hhe)) (ae_trans ht hhe')
  by_cases hfix : ∀ x : K, t (algebraMap K M x) = algebraMap K M x
  · have e : EqAtAlmostAllPlaces (conjugateDatum t (cuspFormDatum ξ₀)) (cuspFormDatum ξ₀) := by
      refine ae_trans (conjugate_datum_ae_eq (t := t) hξe) ?_
      rw [conjugate_datum_res_of_fixes t hfix]
      exact ae_symm hξe
    have e1 : EqAtAlmostAllPlaces (conjugateDatum t (cuspFormDatum P)) (cuspFormDatum P') :=
      mul_cancel_char hξn hξ (ae_trans (ae_mul (Eventually.of_forall fun _ _ _ => rfl) (ae_symm e)) ht2)
    have e2 : EqAtAlmostAllPlaces (conjugateDatum t⁻¹ (cuspFormDatum P')) (cuspFormDatum P) := by
      have := conjugate_datum_ae_eq (t := t⁻¹) (ae_symm e1)
      rwa [conjugate_datum_inv_cancel] at this
    refine ⟨AlgEquiv.ofRingEquiv (f := (t⁻¹ : M ≃ₐ[ℚ] M).toRingEquiv) fun x => t.symm_apply_eq.2 (hfix x).symm,
      conjTw_of ?_⟩
    exact e2
  · exfalso
    push Not at hfix
    obtain ⟨ξ, hxn, hx, hxe⟩ := char_quot hone hd htw t ξ₀ hξn hξ
    have e1 : EqAtAlmostAllPlaces (cuspFormDatum P') (cuspFormDatum (C t) * cuspFormDatum ξ) := by
      refine mul_cancel_char hξn hξ (ae_trans (ae_symm ht2) (ae_trans (ae_mul (ae_symm (hCe t)) hxe) ?_))
      exact Eventually.of_forall fun v m _ => by simp only [Pi.mul_apply]; ring
    obtain ⟨b, hb⟩ := hbC t
    refine hsep t ξ hfix hxn hx ?_ l (Finset.mem_singleton_self l) w hlw (xi_unr hco hox hct hnp hL (hC t) hP' hx hxn e1 hb hbP')
    exact conjTw_of (ae_trans (conjugate_datum_ae_eq (t := t) (ae_symm hξe))
      (ae_trans hxe (ae_mul hξe (Eventually.of_forall fun _ _ _ => rfl))))

end galois
end ArtinGaloisProofs.BaseChangeFibres
