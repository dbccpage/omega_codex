import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.RegularLocalization.Main
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.Main
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.RegularityDescent.FlatDescent
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.RegularityAscent.Main
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CotangentAndFlatness.CotangentIndependence
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CotangentAndFlatness.FibreDimension
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CotangentAndFlatness.FlatnessCriterion
namespace ArtinAllFields.RegularLocalRings
open IsLocalRing RingTheory.Sequence ArtinSoluble

variable (A : Type) [CommRing A]

theorem isDomain [IsRegularLocalRing A] : IsDomain A := ArtinAllFieldsProofs.RRegular4.isDomain A

theorem isCohenMacaulay_of_isRegularLocalRing₂ [IsRegularLocalRing A] : IsCM A := ArtinAllFieldsProofs.RRegular4.isCohenMacaulay_of_isRegularLocalRing A

theorem isRegularRing [IsRegularLocalRing A] : IsRegularRing A :=
  ArtinAllFieldsProofs.RRegular1.isRegularRing_of_isRegularLocalRing (fun B _ _ => isDomain B) A

theorem ufd [IsRegularLocalRing A] : UniqueFactorizationMonoid A :=
  ArtinAllFieldsProofs.RRegular2.ufd_of (fun R _ _ => isDomain R) (fun R _ _ => isRegularRing R) (fun R _ _ => isCohenMacaulay_of_isRegularLocalRing₂ R) A

instance mvPowerSeries [IsRegularLocalRing A] (σ : Type) [Finite σ] : IsRegularLocalRing (MvPowerSeries σ A) := ArtinAllFieldsProofs.RRegular4.mvPowerSeries A σ

instance ultraRing [IsRegularLocalRing A] : IsRegularLocalRing (UltraRing A) := ArtinAllFieldsProofs.RRegular4.ultraRing A

instance iwasawa [IsRegularLocalRing A] {p : ℕ} (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [IsMulTorsionFree Γ]
    [PComplete p A] : IsRegularLocalRing (Iwasawa A Γ) := ArtinAllFieldsProofs.RRegular4.iwasawa A Γ

variable {A}

theorem adicCompletion [IsRegularLocalRing A] {I : Ideal A} (h : I ≠ ⊤) : IsRegularLocalRing (AdicCompletion I A) := ArtinAllFieldsProofs.RRegular4.adicCompletion h

theorem of_quotient [IsNoetherianRing A] [IsLocalRing A] {l : List A} (h : IsWeaklyRegular A l)
    [IsRegularLocalRing (A ⧸ Ideal.ofList l)] : IsRegularLocalRing A := ArtinAllFieldsProofs.RRegular4.of_quotient h

structure Indep [IsLocalRing A] {ι : Type} [Fintype ι] (x : ι → A) : Prop where
  mem : ∀ i, x i ∈ maximalIdeal A
  indep : ∀ c : ι → A, ∑ i, c i * x i ∈ maximalIdeal A ^ 2 → ∀ i, c i ∈ maximalIdeal A

variable {ι : Type} [Fintype ι] {x : ι → A}

theorem indep_of_derivation [IsLocalRing A] {K J : Type} [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]
    (m : ∀ i, x i ∈ maximalIdeal A) (D : J → Derivation ℤ A K) (h : LinearIndependent K fun i j => D j (x i)) : Indep x :=
  ⟨m, ArtinAllFieldsProofs.RRegular5.indep_of_derivation m D h⟩

theorem Indep.quotient [IsRegularLocalRing A] (h : Indep x) : IsRegularLocalRing (A ⧸ Ideal.span (Set.range x)) := by
  have hne : Ideal.span (Set.range x) ≠ ⊤ := fun e =>
    (maximalIdeal.isMaximal A).ne_top (eq_top_iff.2 (e ▸ Ideal.span_le.2 (Set.range_subset_iff.2 h.mem)))
  have : Nontrivial (A ⧸ Ideal.span (Set.range x)) := Ideal.Quotient.nontrivial_iff.2 hne
  have : IsLocalRing (A ⧸ Ideal.span (Set.range x)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨e, he⟩ := ArtinAllFieldsProofs.RRegular5.exists_dim (A ⧸ Ideal.span (Set.range x))
  have h1 := ArtinAllFieldsProofs.RRegular5.spanFinrank_quot x h.mem h.indep
  have h2 : (Ideal.span (Set.range x)).spanFinrank ≤ Fintype.card ι := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range x)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have h3 := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (Ideal.span (Set.range x))
    ((IsLocalRing.le_maximalIdeal hne).trans (ringJacobson_eq_maximalIdeal A).ge)
  rw [he, ← IsRegularLocalRing.spanFinrank_maximalIdeal, ← Nat.cast_add, Nat.cast_le] at h3
  refine .of_spanFinrank_maximalIdeal_le _ ?_
  rw [he, Nat.cast_le]
  omega

theorem Indep.height [IsRegularLocalRing A] (h : Indep x) : (Ideal.span (Set.range x)).height = Fintype.card ι := by
  have := isCohenMacaulay_of_isRegularLocalRing₂ A
  have := h.quotient
  have hne : Ideal.span (Set.range x) ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have h0 := IsCM.height_add_dim hne
  have h1 := ArtinAllFieldsProofs.RRegular5.spanFinrank_quot x h.mem h.indep
  have h2 : (Ideal.span (Set.range x)).spanFinrank ≤ Fintype.card ι := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range x)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have h3 := (Ideal.height_le_spanFinrank _ hne).trans (Nat.cast_le.2 h2)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (h3.trans_lt (ENat.natCast_lt_top _)).ne
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, ← IsRegularLocalRing.spanFinrank_maximalIdeal, ← hk] at h0
  norm_cast at h0
  rw [← hk, Nat.cast_le] at h3
  rw [← hk, Nat.cast_inj]
  omega

theorem Indep.isRegular [IsRegularLocalRing A] {n : ℕ} {x : Fin n → A} (h : Indep x) : IsRegular A (List.ofFn x) := by
  have := isCohenMacaulay_of_isRegularLocalRing₂ A
  refine IsCM.isRegular (fun a ha => ?_) ?_
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    exact h.mem i
  · have e : Ideal.ofList (List.ofFn x) = Ideal.span (Set.range x) :=
      congrArg Ideal.span (Set.ext fun a => List.mem_ofFn' x a)
    rw [e, h.height, List.length_ofFn, Fintype.card_fin]

theorem exists_indep [IsRegularLocalRing A] (I : Ideal A) [IsRegularLocalRing (A ⧸ I)] :
    ∃ (n : ℕ) (x : Fin n → A), Indep x ∧ I = Ideal.span (Set.range x) := by
  have hne : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  obtain ⟨n, x, hxI, hind, hle⟩ := ArtinAllFieldsProofs.RRegular5.exists_indep_family I (IsLocalRing.le_maximalIdeal hne)
  have h : Indep x := ⟨fun i => IsLocalRing.le_maximalIdeal hne (hxI i), hind⟩
  refine ⟨n, x, h, ?_⟩
  have := h.quotient
  have hJ : (Ideal.span (Set.range x)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).1 (isDomain _)
  have hI : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 (isDomain _)
  by_contra hc
  have hlt : Ideal.span (Set.range x) < I :=
    lt_of_le_of_ne (Ideal.span_le.2 (Set.range_subset_iff.2 hxI)) (Ne.symm hc)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [h.height, Fintype.card_fin] at h1
  have := isCohenMacaulay_of_isRegularLocalRing₂ A
  have h0 := IsCM.height_add_dim hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (((I.height_le_spanFinrank hne)).trans_lt (ENat.natCast_lt_top _)).ne
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, ← IsRegularLocalRing.spanFinrank_maximalIdeal, ← hk] at h0
  norm_cast at h0
  rw [← hk] at h1
  norm_cast at h1
  omega

variable (A) (B : Type) [CommRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]

theorem of_fibre [IsRegularLocalRing A] [IsNoetherianRing B] [IsLocalRing B] [Module.Flat A B]
    [IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))] : IsRegularLocalRing B := by
  obtain ⟨y, hy⟩ := ArtinAllFieldsProofs.RRegular5.exists_gen_mod ((maximalIdeal A).map (algebraMap A B))
  refine .of_spanFinrank_maximalIdeal_le _ ?_
  rw [← ArtinAllFieldsProofs.RRegular5.dim_add_fibre (A := A) (B := B), ← IsRegularLocalRing.spanFinrank_maximalIdeal,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal, ← Nat.cast_add, Nat.cast_le]
  have fg := (maximalIdeal A).fg_of_isNoetherianRing
  have fin := Submodule.FG.finite_generators fg
  have e : (maximalIdeal A).map (algebraMap A B) = Ideal.span (algebraMap A B '' (maximalIdeal A).generators) := by
    rw [← Ideal.map_span]
    exact congrArg (Ideal.map (algebraMap A B)) (maximalIdeal A).span_generators.symm
  refine le_of_eq_of_le (congrArg Submodule.spanFinrank
    (hy.trans ((congrArg (· ⊔ Ideal.span (Set.range y)) e).trans (Ideal.span_union _ _).symm))) ?_
  refine (Submodule.spanFinrank_span_le_ncard_of_finite ((fin.image _).union (Set.finite_range y))).trans ?_
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (Set.ncard_image_le fin).trans (Submodule.FG.generators_ncard fg).le
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]

theorem of_flat [IsNoetherianRing A] [IsLocalRing A] [IsRegularLocalRing B] [Module.Flat A B] : IsRegularLocalRing A :=
  ArtinAllFieldsProofs.RRegular3.isRegularLocalRing_of_flat_of_finiteFreeResolution A B fun M _ _ _ =>
    ⟨_, ArtinAllFieldsProofs.RRegular1.finiteFreeResolution_of_isRegularLocalRing (fun C _ _ => isDomain C) _ B
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm M⟩

theorem flat [IsRegularLocalRing A] [IsNoetherianRing B] [IsLocalRing B] [IsCM B]
    (h : ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) ≤ ringKrullDim B) : Module.Flat A B := by
  have fg := (maximalIdeal A).fg_of_isNoetherianRing
  have fin := Submodule.FG.finite_generators fg
  have el : Ideal.ofList fin.toFinset.toList = maximalIdeal A := by
    refine Eq.trans (congrArg Ideal.span ?_) (maximalIdeal A).span_generators
    ext a
    simp
  have hlen : fin.toFinset.toList.length = (maximalIdeal A).spanFinrank := by
    rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card _ fin, Submodule.FG.generators_ncard fg]
  generalize fin.toFinset.toList = l at el hlen
  have hm : ∀ b ∈ l.map (algebraMap A B), b ∈ maximalIdeal B := by
    intro b hb
    apply ArtinAllFieldsProofs.RRegular5.map_le (A := A)
    rw [← el, Ideal.map_ofList]
    exact Ideal.subset_span hb
  have hh : (l.map (algebraMap A B)).length ≤ (Ideal.ofList (l.map (algebraMap A B))).height := by
    rw [← Ideal.map_ofList, el, List.length_map, hlen]
    have hne := ArtinAllFieldsProofs.RRegular5.map_ne_top (A := A) (B := B)
    have : Nontrivial (B ⧸ (maximalIdeal A).map (algebraMap A B)) := Ideal.Quotient.nontrivial_iff.2 hne
    have : IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) := .of_surjective' _ Ideal.Quotient.mk_surjective
    obtain ⟨f, hf⟩ := ArtinAllFieldsProofs.RRegular5.exists_dim (B ⧸ (maximalIdeal A).map (algebraMap A B))
    rw [← IsCM.height_add_dim hne, hf, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at h
    rcases eq_or_ne ((maximalIdeal A).map (algebraMap A B)).height ⊤ with ht | ht
    · rw [ht]; exact le_top
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 ht
    rw [← hk] at h ⊢
    norm_cast at h ⊢
    omega
  have hr := IsCM.isRegular hm hh
  refine ArtinAllFieldsProofs.RRegular5.flat_of_regular l (el.symm ▸ maximalIdeal.isMaximal A) (fun a ha => ?_)
    ((isWeaklyRegular_map_algebraMap_iff B B l).1 hr.toIsWeaklyRegular)
  rw [ringJacobson_eq_maximalIdeal]
  exact hm _ (List.mem_map_of_mem ha)

end ArtinAllFields.RegularLocalRings
