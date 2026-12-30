import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompleteNoetherian

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace ArtinAllFieldsProofs.RRegular4
open IsLocalRing RingTheory.Sequence

theorem exists_dim (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ n : ℕ, ringKrullDim A = n := by
  have h : ringKrullDim A ≤ ((maximalIdeal A).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal A
  have h0 := ringKrullDim_nonneg_of_nontrivial (R := A)
  generalize ringKrullDim A = d at h h0
  induction d with
  | bot => simp at h0
  | coe a =>
    induction a with
    | top =>
      rw [show ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = (((maximalIdeal A).spanFinrank : ℕ∞) : WithBot ℕ∞) from rfl,
        WithBot.coe_le_coe] at h
      exact absurd (top_le_iff.1 h) (ENat.natCast_ne_top _)
    | coe n => exact ⟨n, rfl⟩

theorem exists_gens (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ (n : ℕ) (g : Fin n → A), n = (maximalIdeal A).spanFinrank ∧ Ideal.span (Set.range g) = maximalIdeal A := by
  have fg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  have hf := Submodule.FG.finite_generators fg
  haveI := hf.to_subtype
  let e := Finite.equivFinOfCardEq (α := (maximalIdeal A).generators)
    (by rw [Nat.card_coe_set_eq, Submodule.FG.generators_ncard fg])
  refine ⟨_, fun i => (e.symm i).1, rfl, ?_⟩
  rw [show (fun i => ((e.symm i).1 : A)) = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_coe]
  exact Submodule.span_generators _

theorem spanFinrank_le_card {A ι : Type} [CommRing A] [Fintype ι] {I : Ideal A} (g : ι → A)
    (h : Ideal.span (Set.range g) = I) : I.spanFinrank ≤ Fintype.card ι := by
  subst h
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range g)).trans ?_
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Finite.card_range_le g

theorem maximalIdeal_quotient {A : Type} [CommRing A] [IsLocalRing A] (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    maximalIdeal (A ⧸ I) = (maximalIdeal A).map (Ideal.Quotient.mk I) := by
  haveI : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  rw [← maximalIdeal_comap (Ideal.Quotient.mk I), Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem quot (A : Type) [CommRing A] [IsRegularLocalRing A] {x : A} (hx : x ∈ maximalIdeal A)
    (hx2 : x ∉ maximalIdeal A ^ 2) :
    ∃ _ : IsRegularLocalRing (A ⧸ Ideal.span {x}),
      (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal A).spanFinrank := by
  classical
  set I := Ideal.span ({x} : Set A) with hI
  have hne : I ≠ ⊤ := fun e => (maximalIdeal.isMaximal A).ne_top
    (top_le_iff.1 (e ▸ (Ideal.span_singleton_le_iff_mem _).2 hx))
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  haveI : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨n, g, hn, hg⟩ := exists_gens A
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hg.symm ▸ hx : x ∈ Ideal.span (Set.range g))
  obtain ⟨i, hi⟩ : ∃ i, IsUnit (c i) := by
    by_contra! hu
    refine hx2 (hc ▸ Submodule.sum_mem _ fun j _ => ?_)
    rw [pow_two]
    exact Ideal.mul_mem_mul ((mem_maximalIdeal _).2 (hu j)) (hg ▸ Ideal.subset_span ⟨j, rfl⟩)
  have hs : Ideal.span (Set.range fun j : {j // j ≠ i} => Ideal.Quotient.mk I (g j)) = maximalIdeal (A ⧸ I) := by
    rw [maximalIdeal_quotient, ← hg, Ideal.map_span, ← Set.range_comp]
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj
        have e : Ideal.Quotient.mk I (c j) * Ideal.Quotient.mk I (g j) +
            ∑ k ∈ Finset.univ.erase j, Ideal.Quotient.mk I (c k) * Ideal.Quotient.mk I (g k) = 0 := by
          rw [Finset.add_sum_erase _ (fun k => Ideal.Quotient.mk I (c k) * Ideal.Quotient.mk I (g k)) (Finset.mem_univ j)]
          simp only [← map_mul, ← map_sum, hc, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton_self x
        refine (Ideal.unit_mul_mem_iff_mem _ (hi.map (Ideal.Quotient.mk I))).1 ?_
        change Ideal.Quotient.mk I (c j) * Ideal.Quotient.mk I (g j) ∈ _
        rw [eq_neg_of_add_eq_zero_left e]
        refine neg_mem (Ideal.sum_mem _ fun k hk => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))
        exact ⟨⟨k, (Finset.mem_erase.1 hk).1⟩, rfl⟩
      · exact Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩
  have h1 : (maximalIdeal (A ⧸ I)).spanFinrank + 1 ≤ (maximalIdeal A).spanFinrank := by
    have := spanFinrank_le_card _ hs
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin] at this
    have := i.2
    rw [← hn]
    omega
  obtain ⟨e, he⟩ := exists_dim (A ⧸ I)
  have h2 : (maximalIdeal A).spanFinrank ≤ e + 1 := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_card ({x} : Finset A)
      (by rw [Finset.coe_singleton, Set.singleton_subset_iff, IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hx)
    rw [Finset.coe_singleton, ← hI, he, ← IsRegularLocalRing.spanFinrank_maximalIdeal, Finset.card_singleton] at this
    exact_mod_cast this
  have h3 : (maximalIdeal (A ⧸ I)).spanFinrank ≤ e := by omega
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (he ▸ by exact_mod_cast h3), ?_⟩
  have h4 : e ≤ (maximalIdeal (A ⧸ I)).spanFinrank := by
    have := ringKrullDim_le_spanFinrank_maximalIdeal (A ⧸ I)
    rw [he] at this
    exact_mod_cast this
  omega

theorem exists_elem (A : Type) [CommRing A] [IsRegularLocalRing A] (h : (maximalIdeal A).spanFinrank ≠ 0) :
    ∃ x ∈ maximalIdeal A, x ∉ maximalIdeal A ^ 2 ∧ ∀ P ∈ minimalPrimes A, x ∉ P := by
  classical
  by_contra! hh
  have fin := minimalPrimes.finite_of_isNoetherianRing (R := A)
  have hsub : (maximalIdeal A : Set A) ⊆ ⋃ J ∈ (↑(insert (maximalIdeal A ^ 2) fin.toFinset) : Set (Ideal A)), (J : Set A) := by
    intro x hx
    by_cases h2 : x ∈ maximalIdeal A ^ 2
    · exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) h2
    · obtain ⟨P, hP, hxP⟩ := hh x hx h2
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_insert_of_mem (fin.mem_toFinset.2 hP))) hxP
  obtain ⟨J, hJ, hle⟩ := (Ideal.subset_union_prime (f := fun J : Ideal A => J)
    (maximalIdeal A ^ 2) (maximalIdeal A ^ 2) (fun J hJ h1 _ => by
      rcases Finset.mem_insert.1 hJ with rfl | hJ
      · exact absurd rfl h1
      · exact (fin.mem_toFinset.1 hJ).1.1)).1 hsub
  apply h
  rcases Finset.mem_insert.1 hJ with rfl | hJ
  · rw [pow_two] at hle
    rw [Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) hle
      (maximalIdeal_le_jacobson _)]
    exact Submodule.spanFinrank_bot
  · have hP := fin.mem_toFinset.1 hJ
    haveI := hP.1.1
    have h0 : J.height = 0 := by
      exact Ideal.height_eq_zero_iff.2 hP
    have h1 : (maximalIdeal A).height = 0 := le_antisymm (h0 ▸ Ideal.height_mono hle) zero_le
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
    rw [← maximalIdeal_height_eq_ringKrullDim, h1] at this
    exact_mod_cast this

theorem maximalIdeal_eq_bot_of_rank {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h : (maximalIdeal A).spanFinrank = 0) : maximalIdeal A = ⊥ := by
  obtain ⟨n, g, hn, hg⟩ := exists_gens A
  rw [← hg, Ideal.span_eq_bot]
  rintro _ ⟨i, rfl⟩
  exact absurd i.2 (by omega)

theorem isDomain_aux : ∀ (d : ℕ) (A : Type) [CommRing A] [IsRegularLocalRing A],
    (maximalIdeal A).spanFinrank = d → IsDomain A := by
  intro d
  induction d with
  | zero =>
    intro A _ _ h
    exact (IsLocalRing.isField_iff_maximalIdeal_eq.2 (maximalIdeal_eq_bot_of_rank h)).isDomain
  | succ d ih =>
    intro A _ _ h
    obtain ⟨x, hx, hx2, hxP⟩ := exists_elem A (by omega)
    obtain ⟨hQ, hd⟩ := quot A hx hx2
    haveI := ih (A ⧸ Ideal.span {x}) (by omega)
    haveI hp : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := Ideal.span {x}) bot_le
    haveI := hP.1.1
    have hle : P ≤ Ideal.span {x} • P := fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 (hPx ha)
      rw [mul_comm]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x)
        ((‹P.IsPrime›.mem_or_mem ha).resolve_right (hxP P hP))
    have h0 : P = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) hle
      (((Ideal.span_singleton_le_iff_mem _).2 hx).trans (maximalIdeal_le_jacobson _))
    haveI : (⊥ : Ideal A).IsPrime := h0 ▸ ‹P.IsPrime›
    exact IsDomain.of_bot_isPrime A

theorem isDomain (A : Type) [CommRing A] [IsRegularLocalRing A] : IsDomain A := isDomain_aux _ A rfl

theorem isCohenMacaulay_of_regular_of_spanFinrank_eq : ∀ (d : ℕ) (A : Type) [CommRing A] [IsRegularLocalRing A],
    (maximalIdeal A).spanFinrank = d → ArtinAllFields.IsCM A := by
  intro d
  induction d with
  | zero =>
    intro A _ _ h
    letI := (IsLocalRing.isField_iff_maximalIdeal_eq.2 (maximalIdeal_eq_bot_of_rank h)).toField
    exact ArtinAllFields.IsCM.of_artinian
  | succ d ih =>
    intro A _ _ h
    haveI := isDomain A
    obtain ⟨x, hx, hx2, -⟩ := exists_elem A (by omega)
    obtain ⟨hQ, hd⟩ := quot A hx hx2
    haveI : ArtinAllFields.IsCM (A ⧸ Ideal.ofList [x]) := by
      rw [Ideal.ofList_singleton]
      exact ih _ (by omega)
    have hx0 : x ≠ 0 := fun e => hx2 (e ▸ zero_mem _)
    refine ArtinAllFields.IsCM.of_quotient (l := [x]) (RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A
      (by simpa using hx) ?_)
    exact (isWeaklyRegular_singleton_iff _ _).2 (isSMulRegular_iff_right_eq_zero_of_smul.2
      fun a ha => (mul_eq_zero.1 (smul_eq_mul x a ▸ ha)).resolve_left hx0)

theorem isCohenMacaulay_of_isRegularLocalRing (A : Type) [CommRing A] [IsRegularLocalRing A] : ArtinAllFields.IsCM A := isCohenMacaulay_of_regular_of_spanFinrank_eq _ A rfl

theorem of_quotient {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {l : List A}
    (h : IsWeaklyRegular A l) [IsRegularLocalRing (A ⧸ Ideal.ofList l)] : IsRegularLocalRing A := by
  classical
  have hne : Ideal.ofList l ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have hreg : RingTheory.Sequence.IsRegular A l := ⟨h, by simpa using hne.symm⟩
  have hdim := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l hreg
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hdim
  obtain ⟨n, g, hn, hg⟩ := exists_gens (A ⧸ Ideal.ofList l)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (g i)
  have hs : Ideal.span (Set.range (Sum.elim a fun i : Fin l.length => l.get i)) = maximalIdeal A := by
    have e : Set.range (fun i : Fin l.length => l.get i) = {r | r ∈ l} := Set.range_list_get l
    rw [Set.Sum.elim_range, Ideal.span_union, e]
    have : (Ideal.span (Set.range a)).map (Ideal.Quotient.mk (Ideal.ofList l)) = maximalIdeal _ := by
      rw [Ideal.map_span, ← Set.range_comp, show (Ideal.Quotient.mk _) ∘ a = g from funext ha, hg]
    rw [maximalIdeal_quotient] at this
    have := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.ofList l))) this
    simp only [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at this
    rw [show Ideal.span {r | r ∈ l} = Ideal.ofList l from rfl, this, sup_eq_left.2 (le_maximalIdeal hne)]
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A ?_
  rw [← hdim]
  have := spanFinrank_le_card _ hs
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hn] at this
  exact_mod_cast this

theorem of_flat_unramified (A B : Type) [CommRing A] [IsRegularLocalRing A] [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [Algebra A B] [Module.Flat A B] (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    IsRegularLocalRing B := by
  obtain ⟨n, g, hn, hg⟩ := exists_gens A
  subst hn
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le B ?_
  have hs : Ideal.span (Set.range (algebraMap A B ∘ g)) = maximalIdeal B := by
    rw [Set.range_comp, ← Ideal.map_span, hg, h]
  have h1 := spanFinrank_le_card _ hs
  rw [Fintype.card_fin] at h1
  refine le_trans (Nat.cast_le.2 h1) ?_
  rw [IsRegularLocalRing.spanFinrank_maximalIdeal, ← maximalIdeal_height_eq_ringKrullDim,
    ← maximalIdeal_height_eq_ringKrullDim, WithBot.coe_le_coe]
  haveI : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨((maximalIdeal.isMaximal A).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal B).ne_top)
      (Ideal.map_le_iff_le_comap.1 h.le))⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (P := maximalIdeal B)]
  exact le_self_add

theorem powerSeries (A : Type) [CommRing A] [IsRegularLocalRing A] : IsRegularLocalRing (PowerSeries A) := by
  have hk : RingHom.ker (PowerSeries.constantCoeff (R := A)) = Ideal.ofList [PowerSeries.X] := by
    ext f
    rw [Ideal.ofList_singleton, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  haveI : IsRegularLocalRing (PowerSeries A ⧸ Ideal.ofList [(PowerSeries.X : PowerSeries A)]) :=
    IsRegularLocalRing.of_ringEquiv ((RingHom.quotientKerEquivOfSurjective
      (f := PowerSeries.constantCoeff (R := A)) PowerSeries.constantCoeff_surj).symm.trans (Ideal.quotEquivOfEq hk))
  refine of_quotient (l := [(PowerSeries.X : PowerSeries A)]) ((isWeaklyRegular_singleton_iff _ _).2 ?_)
  intro f g hfg
  exact PowerSeries.X_mul_cancel hfg

theorem mvPowerSeries (A : Type) [CommRing A] [IsRegularLocalRing A] (σ : Type) [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ A) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  suffices H : ∀ n, IsRegularLocalRing (MvPowerSeries (Fin n) A) by
    haveI := H n
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.renameEquiv (R := A) e.symm).toRingEquiv
  intro n
  induction n with
  | zero => exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (σ := Fin 0) (R := A)).toRingEquiv.symm
  | succ n ih =>
    haveI := ih
    haveI := powerSeries (MvPowerSeries (Fin n) A)
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv A n).toRingEquiv.symm

theorem adicCompletion {A : Type} [CommRing A] [IsRegularLocalRing A] {I : Ideal A} (h : I ≠ ⊤) :
    IsRegularLocalRing (AdicCompletion I A) := by
  have fg : I.FG := IsNoetherian.noetherian I
  haveI := AdicCompletion.isAdicComplete_self I fg
  have hk : RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom = I.map (algebraMap A (AdicCompletion I A)) :=
    AdicCompletion.ker_evalOneₐ_eq_map I fg
  have hsurj : Function.Surjective (AdicCompletion.evalOneₐ I).toRingHom := AdicCompletion.evalOneₐ_surjective I
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 h
  haveI : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (AdicCompletion.evalOneₐ I).toRingHom := ⟨fun x hx => by
    obtain ⟨y, hy⟩ := hsurj (hx.unit⁻¹ : _)
    have hm : x * y - 1 ∈ I.map (algebraMap A (AdicCompletion I A)) := by
      rw [← hk, RingHom.mem_ker, map_sub, map_mul, hy, map_one, IsUnit.mul_val_inv, sub_self]
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ hm) 1
    rw [mul_one, sub_add_cancel] at this
    exact isUnit_of_mul_isUnit_left this⟩
  haveI : IsLocalRing (AdicCompletion I A) := RingHom.domain_isLocalRing (AdicCompletion.evalOneₐ I).toRingHom
  haveI : IsNoetherianRing (AdicCompletion I A ⧸ I.map (algebraMap A (AdicCompletion I A))) :=
    isNoetherianRing_of_ringEquiv (A ⧸ I) (((Ideal.quotEquivOfEq hk.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)).symm)
  haveI : IsNoetherianRing (AdicCompletion I A) :=
    ArtinSoluble.CA.isNoetherianRing_of_isAdicComplete (I.map (algebraMap A (AdicCompletion I A))) (fg.map _)
  exact of_flat_unramified A (AdicCompletion I A)
    (IsLocalRing.eq_maximalIdeal (AdicCompletion.isMaximal_map_of_le I _ (le_maximalIdeal h) fg))

theorem ultraRing (A : Type) [CommRing A] [IsRegularLocalRing A] : IsRegularLocalRing (ArtinSoluble.UltraRing A) :=
  of_flat_unramified A (ArtinSoluble.UltraRing A) ArtinSoluble.UltraRing.maximalIdeal_eq.symm

theorem iwasawa (A : Type) [CommRing A] [IsRegularLocalRing A] {p : ℕ} (Γ : Type) [CommGroup Γ]
    [TopologicalSpace Γ] [ArtinSoluble.IsFiniteZpModule p Γ] [IsMulTorsionFree Γ] [ArtinSoluble.PComplete p A] :
    IsRegularLocalRing (ArtinSoluble.Iwasawa A Γ) := by
  haveI : Fact p.Prime := ⟨ArtinSoluble.IsFiniteZpModule.prime Γ⟩
  obtain ⟨n, ⟨e⟩⟩ := ArtinSoluble.IsFiniteZpModule.exists_basis (p := p) Γ
  haveI := mvPowerSeries A (Fin n)
  exact IsRegularLocalRing.of_ringEquiv (ArtinSoluble.Iwasawa.coords A e).toRingEquiv.symm

end ArtinAllFieldsProofs.RRegular4
