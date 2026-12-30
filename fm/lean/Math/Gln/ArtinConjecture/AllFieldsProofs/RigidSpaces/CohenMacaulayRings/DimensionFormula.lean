import Mathlib
import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CohenMacaulayRings.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RCm2
open IsLocalRing RingTheory.Sequence Pointwise

theorem exists_lt_mem_associatedPrimes_quotSMulTop {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R}
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x) {p : Ideal R}
    (hp : p ∈ associatedPrimes R M) :
    ∃ p' ∈ associatedPrimes R (QuotSMulTop x M), p < p' := by
  have hpp : p.IsPrime := hp.isPrime
  have : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
  let N : Submodule R M :=
    { carrier := {n | ∀ a ∈ p, a • n = 0}
      add_mem' := fun {u v} hu hv a ha => by rw [smul_add, hu a ha, hv a ha, add_zero]
      zero_mem' := fun a _ => smul_zero a
      smul_mem' := fun c u hu a ha => by rw [smul_comm, hu a ha, smul_zero] }
  obtain ⟨hp1, m, hm⟩ := isAssociatedPrime_iff.1 hp
  have hmN : m ∈ N := fun a ha => by
    rw [hm, Submodule.mem_colon_singleton, Submodule.mem_bot] at ha
    exact ha
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hp1.ne_top
    rw [hm, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_zero]
  have hxp : x ∉ p := fun h => hm0 (hreg (by simp [hmN x h]))
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ N, u ∉ x • (⊤ : Submodule R M) := by
    by_contra hne
    push Not at hne
    have hle : N ≤ Ideal.span {x} • N := by
      intro n hn
      obtain ⟨v, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists n x ⊤).1 (hne n hn)
      refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) (fun a ha => ?_)
      exact hreg (by simp only [smul_zero]; rw [smul_comm]; exact hn a ha)
    have hN : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ N
      (IsNoetherian.noetherian N) hle
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.span_singleton_le_iff_mem]
          exact hx)
    exact hm0 (by simpa [hN] using hmN)
  have hu0 : (Submodule.Quotient.mk u : QuotSMulTop x M) ≠ 0 := fun e =>
    hu' ((Submodule.Quotient.mk_eq_zero _).1 e)
  obtain ⟨p', hp', hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hu0
  refine ⟨p', hp', lt_of_le_of_ne (fun a ha => hle ?_) (fun e => hxp (e ▸ hle ?_))⟩
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, hu a ha,
      Submodule.Quotient.mk_zero]
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul u x ⊤ trivial

theorem length_le_dim_quot {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (l : List R) : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
    (∀ a ∈ l, a ∈ maximalIdeal R) → IsWeaklyRegular M l → ∀ p ∈ associatedPrimes R M,
      (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction l with
  | nil =>
    intro M _ _ _ _ _ p hp
    have : p.IsPrime := hp.isPrime
    simpa using ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)
  | cons x t ih =>
    intro M _ _ _ hm hreg p hp
    have : p.IsPrime := hp.isPrime
    obtain ⟨h1, h2⟩ := (isWeaklyRegular_cons_iff M x t).1 hreg
    obtain ⟨p', hp', hlt⟩ := exists_lt_mem_associatedPrimes_quotSMulTop (hm x List.mem_cons_self) h1 hp
    obtain ⟨r, hr', hr⟩ := SetLike.exists_of_lt hlt
    have hs := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hlt.le)
      (Ideal.Quotient.factor_surjective hlt.le) (r := Ideal.Quotient.mk p r)
      (mem_nonZeroDivisors_of_ne_zero fun e => hr (Ideal.Quotient.eq_zero_iff_mem.1 e))
      (by rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 hr')
    refine le_trans ?_ hs
    have := ih (QuotSMulTop x M) (fun a ha => hm a (List.mem_cons_of_mem _ ha)) h2 p' hp'
    rw [List.length_cons, Nat.cast_succ]
    gcongr

theorem dim_le_dim_quot_of_min {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [ArtinAllFields.IsCM R] {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ p) := by
  obtain ⟨l, hl, hr, hh⟩ := ArtinAllFields.IsCM.out (A := R) (maximalIdeal R) inferInstance
  refine le_trans ?_ (length_le_dim_quot l R hl hr p (minimalPrimes_subset_associatedPrimes R hp))
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.2 hh

theorem dim_le_height_add {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [ArtinAllFields.IsCM R]
    (hq : ∀ l : List R, IsWeaklyRegular R l → ArtinAllFields.IsCM (R ⧸ Ideal.ofList l))
    (hl : ∀ l : List R, IsWeaklyRegular R l → l.length ≤ (Ideal.ofList l).height)
    (p : Ideal R) [p.IsPrime] :
    ringKrullDim R ≤ p.height + ringKrullDim (R ⧸ p) := by
  obtain ⟨h, hh⟩ := exists_height p
  obtain ⟨l0, hl0, hr0, hlen0⟩ := ArtinAllFields.IsCM.out (A := R) p inferInstance
  rw [hh, ENat.natCast_le_natCast] at hlen0
  set l := l0.take h with hldef
  have hr : IsWeaklyRegular R l := weaklyRegular_take hr0 h
  have hlen : l.length = h := by rw [hldef, List.length_take]; omega
  have hmem : ∀ a ∈ l, a ∈ p := fun a ha => hl0 a (List.mem_of_mem_take ha)
  have hle : Ideal.ofList l ≤ p := ofList_le_iff.2 hmem
  obtain ⟨q, hq', hqp⟩ := Ideal.exists_minimalPrimes_le hle
  have : q.IsPrime := hq'.1.1
  have hqe : q = p := Ideal.eq_of_le_of_height_le _ hqp <| by
    rw [hh]
    have := (hl l hr).trans (Ideal.height_mono hq'.1.2)
    rwa [hlen] at this
  subst hqe
  have hm : ∀ a ∈ l, a ∈ maximalIdeal R := fun a ha =>
    IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top' (hmem a ha)
  have hd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l (isRegular_of_mem hm hr)
  have : Nontrivial (R ⧸ Ideal.ofList l) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hle)
  have : IsLocalRing (R ⧸ Ideal.ofList l) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have := hq l hr
  have hmin : q.map (Ideal.Quotient.mk (Ideal.ofList l)) ∈ minimalPrimes (R ⧸ Ideal.ofList l) := by
    rw [Ideal.minimalPrimes_eq_comap] at hq'
    obtain ⟨P, hP, rfl⟩ := hq'
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have h2 := dim_le_dim_quot_of_min hmin
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)] at h2
  rw [← hd, hh, hlen, add_comm]
  exact add_le_add (by simp) h2

theorem height_head_add_length {R : Type} [CommRing R] (s : LTSeries (PrimeSpectrum R)) :
    s.head.asIdeal.height + s.length ≤ s.last.asIdeal.height := by
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  suffices ∀ i : Fin (s.length + 1), Order.height s.head + (i : ℕ) ≤ Order.height (s i) by
    simpa [RelSeries.last] using this (Fin.last _)
  intro i
  induction i using Fin.induction with
  | zero => simp [RelSeries.head]
  | succ i ih =>
    refine le_trans ?_ (Order.height_add_one_le (s.step i))
    rw [Fin.val_succ, Nat.cast_succ, ← add_assoc]
    exact add_le_add ih le_rfl

theorem height_add_dim_le {R : Type} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤) :
    I.height + ringKrullDim (R ⧸ I) ≤ ringKrullDim R := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hne : Nonempty (PrimeSpectrum (R ⧸ I)) := inferInstance
  rw [show ringKrullDim (R ⧸ I) = Order.krullDim (PrimeSpectrum (R ⧸ I)) from rfl,
    Order.krullDim_eq_iSup_length, ← WithBot.coe_add]
  rw [ENat.add_iSup, WithBot.coe_iSup (OrderTop.bddAbove _)]
  refine iSup_le fun s => ?_
  let s' := s.map (PrimeSpectrum.comap (Ideal.Quotient.mk I)) <|
    Monotone.strictMono_of_injective
      (fun a b h => Ideal.comap_mono (f := Ideal.Quotient.mk I) h)
      (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
  have h0 : I ≤ s'.head.asIdeal := by
    intro a ha
    show Ideal.Quotient.mk I a ∈ s.head.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact zero_mem _
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top s'.last.isPrime.ne_top)
  exact WithBot.coe_le_coe.2 <|
    (add_le_add (Ideal.height_mono h0) le_rfl).trans (height_head_add_length s')

theorem height_add_dim {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [ArtinAllFields.IsCM R]
    (hq : ∀ l : List R, IsWeaklyRegular R l → ArtinAllFields.IsCM (R ⧸ Ideal.ofList l))
    (hl : ∀ l : List R, IsWeaklyRegular R l → l.length ≤ (Ideal.ofList l).height)
    {I : Ideal R} (h : I ≠ ⊤) : I.height + ringKrullDim (R ⧸ I) = ringKrullDim R := by
  refine le_antisymm (height_add_dim_le h) ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top (I := I) h)
  obtain ⟨p, hp, hIp, hph⟩ := Ideal.exists_isPrime_height_eq hn.symm
  refine (dim_le_height_add hq hl p).trans ?_
  rw [hph, hn]
  exact add_le_add le_rfl (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIp))

theorem isRegular {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [ArtinAllFields.IsCM R]
    (hq : ∀ l : List R, IsWeaklyRegular R l → ArtinAllFields.IsCM (R ⧸ Ideal.ofList l))
    (hl : ∀ l : List R, IsWeaklyRegular R l → l.length ≤ (Ideal.ofList l).height)
    {l : List R} (m : ∀ a ∈ l, a ∈ maximalIdeal R) (h : l.length ≤ (Ideal.ofList l).height) :
    IsRegular R l := by
  classical
  refine isRegular_of_mem m ?_
  suffices H : ∀ i, IsWeaklyRegular R (l.take i) by simpa using H l.length
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rcases Nat.lt_or_ge i l.length with hi | hi
    swap
    · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le hi]
    rw [List.take_succ_eq_append_getElem hi, append_singleton_iff]
    refine ⟨ih, fun y hy => ?_⟩
    by_contra hy0
    have := hq _ ih
    obtain ⟨P, hP, hxP⟩ := exists_min_of_zero_div (R := R ⧸ Ideal.ofList (l.take i))
      (x := Ideal.Quotient.mk _ l[i]) (y := Ideal.Quotient.mk _ y)
      (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 hy)
      (fun e => hy0 (Ideal.Quotient.eq_zero_iff_mem.1 e))
    have hpm := comap_minimal hP
    have : (P.comap (Ideal.Quotient.mk (Ideal.ofList (l.take i)))).IsPrime := hpm.1.1
    set p := P.comap (Ideal.Quotient.mk (Ideal.ofList (l.take i))) with hpdef
    obtain ⟨a, ha⟩ := exists_height p
    have hai : a ≤ i := by
      have := height_le_length hpm
      rw [ha, ENat.natCast_le_natCast, List.length_take] at this
      omega
    have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.2 Ideal.IsPrime.ne_top'
    have : IsLocalRing (R ⧸ p) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    let s : Finset (R ⧸ p) := ((l.drop (i + 1)).map (Ideal.Quotient.mk p)).toFinset
    have hs : s.card ≤ l.length - (i + 1) :=
      (List.toFinset_card_le _).trans_eq (by simp)
    have hmax : ∀ a ∈ l, Ideal.Quotient.mk p a ∈ maximalIdeal (R ⧸ p) := fun a ha => by
      have hsurj := Ideal.Quotient.mk_surjective (I := p)
      have := IsLocalHom.of_surjective _ hsurj
      exact map_nonunit (Ideal.Quotient.mk p) a (m a ha)
    have hsj : (s : Set (R ⧸ p)) ⊆ Ring.jacobson (R ⧸ p) := by
      intro z hz
      rw [Ring.jacobson_eq_sInf_isMaximal]
      simp only [s, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map] at hz
      obtain ⟨b, hb, rfl⟩ := hz
      refine Submodule.mem_sInf.2 fun M hM => ?_
      rw [IsLocalRing.eq_maximalIdeal hM]
      exact hmax b (List.mem_of_mem_drop hb)
    have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card s hsj
    let f : R →+* (R ⧸ p) ⧸ Ideal.span (s : Set (R ⧸ p)) :=
      (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk p)
    have hf : Function.Surjective f :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker : Ideal.ofList l ≤ RingHom.ker f := by
      refine ofList_le_iff.2 fun b hb => ?_
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
      rcases Nat.lt_trichotomy j i with hji | rfl | hji
      · have : l[j] ∈ p := hpm.1.2 <| Ideal.subset_span <|
          show l[j] ∈ l.take i from List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
        rw [Ideal.Quotient.eq_zero_iff_mem.2 this]
        exact zero_mem _
      · rw [Ideal.Quotient.eq_zero_iff_mem.2 (show l[j] ∈ p from hxP)]
        exact zero_mem _
      · refine Ideal.subset_span ?_
        simp only [s, List.coe_toFinset, Set.mem_ofPred_eq]
        refine List.mem_map_of_mem (List.mem_drop_iff_getElem.2 ⟨j - (i + 1), by omega, ?_⟩)
        congr 1
        omega
    have hne : Ideal.ofList l ≠ ⊤ := fun e =>
      (maximalIdeal.isMaximal R).ne_top
        (top_le_iff.1 (e.ge.trans (ofList_le_iff.2 m)))
    have : Nontrivial (R ⧸ Ideal.ofList l) := Ideal.Quotient.nontrivial_iff.2 hne
    have : IsLocalRing (R ⧸ Ideal.ofList l) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have h2 := ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (Ideal.ofList l) f fun x hx => hker hx)
      (Ideal.Quotient.lift_surjective_of_surjective _ _ hf)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top (I := Ideal.ofList l) hne)
    have h3 := height_add_dim_le hne
    have h4 := dim_le_height_add hq hl p
    obtain ⟨D, hD⟩ := exists_dim R
    obtain ⟨E, hE⟩ := exists_dim (R ⧸ p)
    obtain ⟨F, hF⟩ := exists_dim (R ⧸ Ideal.ofList l)
    rw [← hk, ENat.natCast_le_natCast] at h
    rw [← hk, hD, hF] at h3
    rw [ha, hD, hE] at h4
    rw [hF] at h2
    rw [hE] at h1
    have h12 : (E : WithBot ℕ∞) ≤ F + s.card := h1.trans (add_le_add h2 le_rfl)
    norm_cast at h3 h4 h12
    omega

theorem height_add_height {R : Type} [CommRing R] [IsNoetherianRing R]
    {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q)
    (hdim : (P.map (algebraMap R (Localization.AtPrime Q))).height +
        ringKrullDim (Localization.AtPrime Q ⧸ P.map (algebraMap R (Localization.AtPrime Q))) =
      ringKrullDim (Localization.AtPrime Q)) :
    P.height + (Q.map (Ideal.Quotient.mk P)).height = Q.height := by
  have hsurj := Ideal.Quotient.mk_surjective (I := P)
  have hprime : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (by rwa [Ideal.mk_ker])
  have hcomap : (Q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = Q := by
    rw [Ideal.comap_map_of_surjective' _ hsurj, Ideal.mk_ker, sup_eq_left.2 h]
  apply le_antisymm
  · obtain ⟨s, hs, hlen⟩ := Ideal.exists_ltSeries_length_eq_height (Q.map (Ideal.Quotient.mk P))
    let s' := s.map (PrimeSpectrum.comap (Ideal.Quotient.mk P)) <|
      Monotone.strictMono_of_injective
        (fun a b h => Ideal.comap_mono (f := Ideal.Quotient.mk P) h)
        (PrimeSpectrum.comap_injective_of_surjective _ hsurj)
    have h0 : P ≤ s'.head.asIdeal := by
      intro a ha
      show Ideal.Quotient.mk P a ∈ s.head.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact zero_mem _
    have he : s'.last.asIdeal = Q := by
      show Ideal.comap (Ideal.Quotient.mk P) s.last.asIdeal = Q
      rw [hs]
      exact hcomap
    rw [← hlen, ← he]
    exact (add_le_add (Ideal.height_mono h0) le_rfl).trans (height_head_add_length s')
  · have hdisj : Disjoint (Q.primeCompl : Set R) (P : Set R) :=
      Set.disjoint_left.2 fun a ha ha' => ha (h ha')
    rw [IsLocalization.height_map_of_disjoint Q.primeCompl P hdisj,
      IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)] at hdim
    rw [← WithBot.coe_le_coe, ← hdim, WithBot.coe_add]
    refine add_le_add le_rfl ?_
    let P' := P.map (algebraMap R (Localization.AtPrime Q))
    let f : R →+* Localization.AtPrime Q ⧸ P' :=
      (Ideal.Quotient.mk P').comp (algebraMap R (Localization.AtPrime Q))
    let g : R ⧸ P →+* Localization.AtPrime Q ⧸ P' := Ideal.Quotient.lift P f fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
    have hfg : g.comp (Ideal.Quotient.mk P) = f := RingHom.ext fun a => rfl
    have hinj : Function.Injective (PrimeSpectrum.comap g) := by
      intro a b e
      apply PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk P')
        Ideal.Quotient.mk_surjective
      apply PrimeSpectrum.localization_comap_injective (Localization.AtPrime Q) Q.primeCompl
      have e' := congrArg (PrimeSpectrum.comap (Ideal.Quotient.mk P)) e
      rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hfg] at e'
      exact e'
    have hmono : StrictMono (PrimeSpectrum.comap g) :=
      Monotone.strictMono_of_injective (fun a b hab => Ideal.comap_mono (f := g) hab) hinj
    rw [ringKrullDim, Order.krullDim_eq_iSup_height]
    refine iSup_le fun x => WithBot.coe_le_coe.2 ?_
    refine (Order.height_le_height_apply_of_strictMono _ hmono x).trans ?_
    rw [← PrimeSpectrum.height_eq_orderHeight]
    refine Ideal.height_mono ?_
    intro a ha
    obtain ⟨a, rfl⟩ := hsurj a
    refine Ideal.mem_map_of_mem _ ?_
    by_contra haQ
    apply x.isPrime.ne_top
    refine Ideal.eq_top_of_isUnit_mem _ (show g (Ideal.Quotient.mk P a) ∈ x.asIdeal from ha) ?_
    exact (IsLocalization.map_units (Localization.AtPrime Q) (⟨a, haQ⟩ : Q.primeCompl)).map
      (Ideal.Quotient.mk P')

end ArtinAllFieldsProofs.RCm2
