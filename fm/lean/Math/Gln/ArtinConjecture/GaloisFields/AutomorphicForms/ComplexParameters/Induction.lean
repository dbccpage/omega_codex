import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.InductionSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesAndFrobenius
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.F8B_inf
open DworkFamily.St (Fld)

theorem part2 {K K' : Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K] (h : K ≤ K') {l : ℕ}
    (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l K K') (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) {n m : ℕ}
    (φ' : RamanujanSelberg.G K' m → ℂ) (φ : RamanujanSelberg.G K n → ℂ) (hc' : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ') (hcφ : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ) (hai : ArtinGalois.Fam.IsWeakAutomorphicInduction₃ φ' φ)
    (e : K →+* ℂ) (P : (K' →+* ℂ) → Multiset (ℤ × ℂ))
    (hP : ∀ e', ArtinGalois.Fam.rs h e' = e → ArtinGalois.Fam.HasEmbeddingParameter e' φ' (P e')) :
    ArtinGalois.Fam.HasEmbeddingParameter e φ (∑ e' with ArtinGalois.Fam.rs h e' = e, P e') := by
  haveI := tc h
  have hK : ∀ e : K →+* ℂ, (InfinitePlace.mk e).IsComplex := fun e => IsTotallyComplex.isComplex _
  have hK' : ∀ e : K' →+* ℂ, (InfinitePlace.mk e).IsComplex := fun e => IsTotallyComplex.isComplex _
  letI := ArtinGalois.alg h
  let b : RamanujanSelberg.Pl K' → Multiset ℂ := fun w => if H : ∃ c, RamanujanSelberg.Sat w φ' c then H.choose else 0
  have hb : ∀ w, (∃ c, RamanujanSelberg.Sat w φ' c) → RamanujanSelberg.Sat w φ' (b w) := fun w H => by
    simp only [b, dif_pos H]
    exact H.choose_spec
  have hA : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, (∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v →
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ ∃ c, RamanujanSelberg.Sat w φ' c) ∧
      ∀ a, RamanujanSelberg.Sat v φ a → a = ∑ᶠ w ∈ {w : RamanujanSelberg.Pl K' | w.under (𝓞 K) = v},
        (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K))) := by
    filter_upwards [ArtinGaloisProofs.CyclicPrimeBaseChange₂.ev_down h ((RamanujanSelberg.CuspFormVectorClauses.e_ae (F := K) (K := K')).and hc'.2), hai] with v hv hv2
    refine ⟨hv, fun a ha => ?_⟩
    have := hv2 b (fun w => w.asIdeal.inertiaDeg (𝓞 K)) a (fun w ho =>
      ⟨(ArtinGaloisProofs.CyclicPrimeBaseChange₂.place_liesOver_degree_iff h w v _).2 ⟨(ArtinGaloisProofs.CyclicPrimeBaseChange₂.place_liesOver_iff h w v).1 ho, rfl⟩,
        hb w (hv w ((ArtinGaloisProofs.CyclicPrimeBaseChange₂.place_liesOver_iff h w v).1 ho)).2⟩) ha
    rw [this]
    refine finsum_congr fun w => ?_
    rw [ArtinGaloisProofs.CyclicPrimeBaseChange₂.place_liesOver_iff h w v]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ e', ArtinGalois.Fam.rs h e' = e → P e' = 0 := fun e' he' =>
      ((embeddingParameter_iff₂ _ (complexParameter_rank_zero_iff φ' hc'.1 hc'.2) e' (hK' _) _).1 (hP e' he')).trans (parameterAtEmbedding_zero e')
    rw [Finset.sum_eq_zero (fun e' he' => h0 e' (Finset.mem_filter.1 he').2)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [embeddingParameter_iff₂ _ (complexParameter_rank_zero_iff φ hcφ.1 hcφ.2) e (hK _), parameterAtEmbedding_zero]
    · exfalso
      obtain ⟨v, ⟨-, hv⟩, a, ha⟩ := exists_place_of_eventually_cofinite₂ (hA.and hcφ.2)
      have ha' := hv a ha
      have hb0 : ∀ w, b w = 0 := fun w => by
        simp only [b]
        split_ifs with H
        · exact Multiset.card_eq_zero.1 H.choose_spec.1
        · rfl
      simp only [hb0, Multiset.zero_bind, finsum_zero] at ha'
      have hcard := ha.1
      rw [ha'] at hcard
      simp at hcard
      omega
  obtain ⟨π', hu', hP', -, χ', hcχ', hsχ', hev', hinf'⟩ := core hm φ' hc'.1 hc'.2
  have C1 : RamanujanSelberg.C1 K K' := ((CyclicBaseChange.baseChangeC K K').1 (ArtinGaloisProofs.CyclicPrimeBaseChange₂.tower hl hc)).1
  obtain ⟨S, hSr, hSu, hSs, hSi⟩ := C1 ⟨m, hm, χ', hcχ'⟩
  change S.rank = m * Module.finrank K K' at hSr
  rw [ArtinGaloisProofs.b1_b91.finrank_cyc hc] at hSr
  have good : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v →
      ∀ c, RamanujanSelberg.Sat w φ' c ↔ RamanujanSelberg.Sat w χ' c := ArtinGaloisProofs.CyclicPrimeBaseChange₂.ev_down h hev'
  have hSv : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, S.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K' | w.under (𝓞 K) = v},
      (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))) := by
    filter_upwards [hA, good] with v hv hg
    exact hSs v b fun w hw => ⟨(hv.1 w hw).1, (hg w hw _).1 (hb w (hv.1 w hw).2)⟩
  have hae : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → S.HasIsobaricSatakeParameters v a := by
    filter_upwards [hA, hSv] with v hv hs a ha
    rw [hv.2 a ha]
    exact hs
  have hrk : 0 < S.rank := by rw [hSr]; exact Nat.mul_pos hm hl.pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    obtain ⟨v, hv, a, ha⟩ := exists_place_of_eventually_cofinite₂ (hae.and hcφ.2)
    have ha0 : a = 0 := Multiset.card_eq_zero.1 ha.1
    obtain ⟨bb, hbb, hsum⟩ := hv a ha
    rw [ha0] at hsum
    have hc0 := congrArg Multiset.card hsum
    simp only [Multiset.card_zero, Multiset.card_sum, Multiset.card_map] at hc0
    rw [Finset.sum_congr rfl (fun i _ => (hbb i).1)] at hc0
    unfold RamanujanSelberg.RealIsobaricSum.rank at hrk
    omega
  have hmem : ∀ j, ArtinGalois.Aut.Sph (S.f j).φ := by
    intro j
    filter_upwards [hSv] with v hs
    obtain ⟨bb, hbb, -⟩ := hs
    exact ⟨bb j, hbb j⟩
  have hr : S.r = 1 := by
    by_contra hne
    rcases Nat.lt_or_ge S.r 2 with h2 | h2
    · have h0 : S.r = 0 := by omega
      have hS := hrk
      rw [RamanujanSelberg.RealIsobaricSum.rank, Finset.univ_eq_empty_iff.2 (by rw [h0]; infer_instance), Finset.sum_empty] at hS
      omega
    · exact hL K ⟨n, hn, φ, hcφ.1⟩ S hcφ.2 hmem h2 hae
  have hsat1 : ∀ u b, S.HasIsobaricSatakeParameters u b → RamanujanSelberg.Sat u (S.f ⟨0, by omega⟩).φ b :=
    fun u b hb ↦ ArtinGaloisProofs.F8B_loc.satake_of_isobaric_one_member_unitary S hr hSu hb
  have hinf1 : ∀ τ l, S.HasIsobaricInfinitesimalCharacter τ l → RamanujanSelberg.HasInfinitesimalCharacter τ (S.f ⟨0, by omega⟩).φ l := by
    rintro τ l ⟨bb, hbb, rfl⟩
    rw [Fintype.sum_eq_single ⟨0, by omega⟩ (fun i hi ↦ absurd (Fin.ext (by have := i.2; omega)) hi), hSu]
    simpa using hbb ⟨0, by omega⟩
  have hs0 := hmem ⟨0, by omega⟩
  have hn0 : (S.f ⟨0, by omega⟩).n = n := by
    obtain ⟨v, hv, a, ha⟩ := exists_place_of_eventually_cofinite₂ (hae.and hcφ.2)
    exact (hsat1 v a (hv a ha)).1.symm.trans ha.1
  rcases hg : S.f ⟨0, by omega⟩ with ⟨m0, hm0, χ0, hχ0⟩
  rw [hg] at hn0 hsat1 hinf1 hs0
  dsimp only at hn0 hsat1 hinf1 hs0
  subst hn0
  have hiff : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a ↔ RamanujanSelberg.Sat u χ0 a := by
    filter_upwards [hae, hcφ.2] with u hu hc1 a
    obtain ⟨c, hc2⟩ := hc1
    refine ⟨fun ha => hsat1 u a (hu a ha), fun ha => ?_⟩
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hχ0.ne ha (hsat1 u c (hu c hc2))]
    exact hc2
  have hsp := ArtinGaloisProofs.StepInfinitesimalCharacter.sp_eq hcφ.2 hs0 hiff
  obtain ⟨π0, hu0, hP0, hl0, -⟩ := core hm0 χ0 hχ0 hs0
  have hPφ : ∀ w hw Q, ArtinGalois.Aut.HasComplexLocalParameter w hw φ Q ↔ Q = qC π0 w hw := by
    intro w hw Q
    unfold ArtinGalois.Aut.HasComplexLocalParameter
    rw [hsp]
    exact hP0 w hw Q
  rw [embeddingParameter_iff₂ _ hPφ e (hK e)]
  have hPe : ∀ e' ∈ Finset.univ.filter (fun e' : K' →+* ℂ => ArtinGalois.Fam.rs h e' = e), P e' = pE (qC π') e' :=
    fun e' he' => (embeddingParameter_iff₂ _ hP' e' (hK' _) _).1 (hP e' (Finset.mem_filter.1 he').2)
  rw [Finset.sum_congr rfl hPe]
  have hI : ∀ τ, π0.inf τ = ∑ τ' with ArtinGalois.Fam.rs h τ' = τ, π'.inf τ' := fun τ =>
    hl0 τ _ (hinf1 τ _ (hSi τ (fun τ' => π'.inf τ') (fun τ' _ => hinf' τ')))
  refine eq_of ?_ (abs_re_lt_half_of_mem_pE hm0 π0 hu0 e) ?_ ?_
  · intro x hx
    obtain ⟨e', -, hx'⟩ := Multiset.mem_sum.1 hx
    exact abs_re_lt_half_of_mem_pE hm π' hu' e' x hx'
  · rw [pExponents_sum, (infChar_parameterAtEmbedding π0 e (hK e)).1, hI e]
    exact Finset.sum_congr rfl fun e' _ => (infChar_parameterAtEmbedding π' e' (hK' e')).1
  · rw [qExponents_sum, (infChar_parameterAtEmbedding π0 e (hK e)).2, hI, sum_conj h e]
    exact Finset.sum_congr rfl fun e' _ => (infChar_parameterAtEmbedding π' e' (hK' e')).2

end ArtinGaloisProofs.F8B_inf
