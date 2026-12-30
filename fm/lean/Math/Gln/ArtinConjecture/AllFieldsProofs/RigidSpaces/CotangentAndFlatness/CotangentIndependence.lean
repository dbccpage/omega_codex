import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RRegular5
open IsLocalRing

variable {A : Type} [CommRing A]

theorem exists_gen_mod [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A)
    [IsLocalRing (A ⧸ I)] :
    ∃ y : Fin (maximalIdeal (A ⧸ I)).spanFinrank → A,
      maximalIdeal A = I ⊔ Ideal.span (Set.range y) := by
  have fg := (maximalIdeal (A ⧸ I)).fg_of_isNoetherianRing
  have fin := Submodule.FG.finite_generators fg
  obtain ⟨g, hg⟩ : ∃ g : Fin (maximalIdeal (A ⧸ I)).spanFinrank → A ⧸ I,
      Ideal.span (Set.range g) = maximalIdeal (A ⧸ I) := by
    obtain ⟨k, g, hg⟩ := fin.fin_param
    have hk : k = (maximalIdeal (A ⧸ I)).spanFinrank := by
      rw [← Submodule.FG.generators_ncard fg, ← hg.2, Set.ncard_range_of_injective hg.1]
      simp
    subst hk
    exact ⟨g, by rw [hg.2]; exact (maximalIdeal (A ⧸ I)).span_generators⟩
  choose y hy using fun i => Ideal.Quotient.mk_surjective (g i)
  refine ⟨y, ?_⟩
  have e : maximalIdeal (A ⧸ I) = (Ideal.span (Set.range y)).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact hg.symm.trans (congrArg (fun f => Ideal.span (Set.range f)) (funext fun i => (hy i).symm))
  have h := congrArg (Ideal.comap (Ideal.Quotient.mk I)) e
  rw [Ideal.comap_map_quotientMk] at h
  rw [← h]
  have hmax : ((maximalIdeal (A ⧸ I)).comap (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

variable [IsLocalRing A] [IsNoetherianRing A]

def cot {κ : Type} (z : κ → A) (hz : ∀ i, z i ∈ maximalIdeal A) (i : κ) : CotangentSpace A :=
  (maximalIdeal A).toCotangent ⟨z i, hz i⟩

omit [IsNoetherianRing A] in
theorem residue_smul (c : A) (v : CotangentSpace A) : residue A c • v = c • v :=
  algebraMap_smul (ResidueField A) c v

omit [IsNoetherianRing A] in
theorem sum_cot {κ : Type} [Fintype κ] (z : κ → A) (hz : ∀ i, z i ∈ maximalIdeal A) (c : κ → A)
    (h : ∑ i, c i * z i ∈ maximalIdeal A) :
    ∑ i, residue A (c i) • cot z hz i = (maximalIdeal A).toCotangent ⟨_, h⟩ := by
  have e : (⟨_, h⟩ : maximalIdeal A) = ∑ i, c i • ⟨z i, hz i⟩ := Subtype.ext (by simp)
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, residue_smul]
  rfl

omit [IsNoetherianRing A] in
theorem sum_mem {κ : Type} [Fintype κ] (z : κ → A) (hz : ∀ i, z i ∈ maximalIdeal A) (c : κ → A) :
    ∑ i, c i * z i ∈ maximalIdeal A :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hz i)

omit [IsNoetherianRing A] in
theorem linearIndependent_cotangent_classes {κ : Type} [Fintype κ] (z : κ → A) (hz : ∀ i, z i ∈ maximalIdeal A)
    (hi : ∀ c : κ → A, ∑ i, c i * z i ∈ maximalIdeal A ^ 2 → ∀ i, c i ∈ maximalIdeal A) :
    LinearIndependent (ResidueField A) (cot z hz) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose c hc using fun i => residue_surjective (g i)
  simp only [← hc] at hg ⊢
  rw [sum_cot z hz c (sum_mem z hz c), Ideal.toCotangent_eq_zero] at hg
  exact (residue_eq_zero_iff _).2 (hi c hg i)

omit [IsNoetherianRing A] in
theorem indep_cot {κ : Type} [Fintype κ] (z : κ → A) (hz : ∀ i, z i ∈ maximalIdeal A)
    (hl : LinearIndependent (ResidueField A) (cot z hz)) (c : κ → A)
    (h : ∑ i, c i * z i ∈ maximalIdeal A ^ 2) (i : κ) : c i ∈ maximalIdeal A := by
  rw [Fintype.linearIndependent_iff] at hl
  refine (residue_eq_zero_iff _).1 (hl (fun i => residue A (c i)) ?_ i)
  rw [sum_cot z hz c (sum_mem z hz c), Ideal.toCotangent_eq_zero]
  exact h

omit [IsNoetherianRing A] in
theorem mem_of_cot {κ : Type} [Fintype κ] (z : κ → A) (hz : ∀ i, z i ∈ maximalIdeal A)
    {a : A} (ha : a ∈ maximalIdeal A)
    (h : (maximalIdeal A).toCotangent ⟨a, ha⟩ ∈ Submodule.span (ResidueField A) (Set.range (cot z hz))) :
    a ∈ Ideal.span (Set.range z) ⊔ maximalIdeal A ^ 2 := by
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  choose c hc using fun i => residue_surjective (g i)
  simp only [← hc] at hg
  rw [sum_cot z hz c (sum_mem z hz c), Ideal.toCotangent_eq] at hg
  have h1 : ∑ i, c i * z i ∈ Ideal.span (Set.range z) :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  have e : a = (∑ i, c i * z i) + -((∑ i, c i * z i) - a) := by ring
  rw [e]
  exact Submodule.add_mem_sup h1 ((maximalIdeal A ^ 2).neg_mem hg)

theorem eq_of_sup_sq {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (h : maximalIdeal A ≤ I ⊔ maximalIdeal A ^ 2) : maximalIdeal A = I := by
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge ?_) hI
  rwa [smul_eq_mul, ← pow_two]

theorem spanFinrank_quot {ι : Type} [Fintype ι] (x : ι → A) (hx : ∀ i, x i ∈ maximalIdeal A)
    (hi : ∀ c : ι → A, ∑ i, c i * x i ∈ maximalIdeal A ^ 2 → ∀ i, c i ∈ maximalIdeal A)
    [IsLocalRing (A ⧸ Ideal.span (Set.range x))] :
    Fintype.card ι + (maximalIdeal (A ⧸ Ideal.span (Set.range x))).spanFinrank
      ≤ (maximalIdeal A).spanFinrank := by
  let W := Submodule.span (ResidueField A) (Set.range (cot x hx))
  have hW : Module.finrank (ResidueField A) W = Fintype.card ι :=
    finrank_span_eq_card (linearIndependent_cotangent_classes x hx hi)
  have hq := W.finrank_quotient_add_finrank
  let r := Module.finrank (ResidueField A) (CotangentSpace A ⧸ W)
  let b := Module.finBasis (ResidueField A) (CotangentSpace A ⧸ W)
  choose v hv using fun i => W.mkQ_surjective (b i)
  choose y hy using fun i => (maximalIdeal A).toCotangent_surjective (v i)
  have hym : ∀ i, (y i : A) ∈ maximalIdeal A := fun i => (y i).2
  have hz : ∀ i, Sum.elim x (fun i => (y i : A)) i ∈ maximalIdeal A := by
    rintro (i | i)
    · exact hx i
    · exact hym i
  have hspan : Submodule.span (ResidueField A) (Set.range (cot (Sum.elim x fun i => (y i : A)) hz)) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu := b.sum_repr (W.mkQ u)
    simp only [← hv, ← map_smul, ← map_sum] at hu
    have hu' : u - ∑ i, b.repr (W.mkQ u) i • v i ∈ W := (Submodule.Quotient.eq W).1 hu.symm
    have e : u = (u - ∑ i, b.repr (W.mkQ u) i • v i) + ∑ i, b.repr (W.mkQ u) i • v i :=
      (sub_add_cancel _ _).symm
    rw [e]
    refine Submodule.add_mem _ (Submodule.span_mono ?_ hu') (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr i, hy i⟩
  have hgen : maximalIdeal A = Ideal.span (Set.range (Sum.elim x fun i => (y i : A))) := by
    refine eq_of_sup_sq (Ideal.span_le.2 ?_) fun a ha => ?_
    · rintro _ ⟨i, rfl⟩
      exact hz i
    · exact mem_of_cot _ hz ha (by rw [hspan]; trivial)
  have hcard : r + Fintype.card ι = (maximalIdeal A).spanFinrank := by
    rw [← hW, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact hq
  have hle : (maximalIdeal (A ⧸ Ideal.span (Set.range x))).spanFinrank ≤ r := by
    have e : maximalIdeal (A ⧸ Ideal.span (Set.range x)) =
        Ideal.span (Ideal.Quotient.mk (Ideal.span (Set.range x)) '' Set.range fun i => (y i : A)) := by
      have : ((maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span (Set.range x)))).IsMaximal := by
        refine Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_
        rw [Ideal.mk_ker, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hx i
      rw [← IsLocalRing.eq_maximalIdeal this, ← Ideal.map_span]
      conv_lhs => rw [hgen, Set.Sum.elim_range, Ideal.span_union, Ideal.map_sup,
        Ideal.map_quotient_self, bot_sup_eq]
    rw [e]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_range _).image _)).trans ?_
    refine (Set.ncard_image_le (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]
  omega

theorem exists_indep_family (I : Ideal A) (hI : I ≤ maximalIdeal A) [IsLocalRing (A ⧸ I)] :
    ∃ (n : ℕ) (x : Fin n → A), (∀ i, x i ∈ I) ∧
      (∀ c : Fin n → A, ∑ i, c i * x i ∈ maximalIdeal A ^ 2 → ∀ i, c i ∈ maximalIdeal A) ∧
      (maximalIdeal A).spanFinrank ≤ n + (maximalIdeal (A ⧸ I)).spanFinrank := by
  let S : Set (CotangentSpace A) := Set.range (cot (fun a : I => (a : A)) fun a => hI a.2)
  obtain ⟨t, htS, hts, htl⟩ := exists_linearIndependent (ResidueField A) S
  have : Fintype t := htl.setFinite.fintype
  choose a ha using fun i : t => htS i.2
  let x : Fin (Fintype.card t) → A := fun j => (a ((Fintype.equivFin t).symm j) : A)
  have hx : ∀ j, x j ∈ maximalIdeal A := fun j => hI (a _).2
  have hcot : cot x hx = (fun i : t => (i : CotangentSpace A)) ∘ (Fintype.equivFin t).symm :=
    funext fun j => ha _
  refine ⟨Fintype.card t, x, fun j => (a _).2, fun c h i => indep_cot x hx ?_ c h i, ?_⟩
  · rw [hcot]
    exact htl.comp _ (Equiv.injective _)
  obtain ⟨y, hy⟩ := exists_gen_mod I
  have hle : Ideal.span (Set.range x) ⊔ Ideal.span (Set.range y) ≤ maximalIdeal A := by
    refine sup_le (Ideal.span_le.2 ?_) (hy.ge.trans' le_sup_right)
    rintro _ ⟨j, rfl⟩
    exact hx j
  have hgen : maximalIdeal A = Ideal.span (Set.range x) ⊔ Ideal.span (Set.range y) := by
    refine eq_of_sup_sq hle ?_
    conv_lhs => rw [hy]
    refine sup_le (fun b hb => ?_) (le_sup_of_le_left le_sup_right)
    refine SetLike.le_def.1 (sup_le_sup_right le_sup_left (maximalIdeal A ^ 2) :
      Ideal.span (Set.range x) ⊔ maximalIdeal A ^ 2 ≤ _) (mem_of_cot x hx (hI hb) ?_)
    rw [hcot, (Fintype.equivFin t).symm.surjective.range_comp, Subtype.range_coe, hts]
    exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
  rw [hgen, ← Ideal.span_union]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_range _).union (Set.finite_range _))).trans ?_
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]

omit [IsNoetherianRing A] in
theorem indep_of_derivation {ι : Type} [Fintype ι] {x : ι → A} {K J : Type} [Field K] [Algebra A K]
    [IsLocalHom (algebraMap A K)] (m : ∀ i, x i ∈ maximalIdeal A) (D : J → Derivation ℤ A K)
    (h : LinearIndependent K fun i j => D j (x i)) (c : ι → A)
    (hc : ∑ i, c i * x i ∈ maximalIdeal A ^ 2) (i : ι) : c i ∈ maximalIdeal A := by
  have h0 : ∀ a ∈ maximalIdeal A, algebraMap A K a = 0 := fun a ha => by
    by_contra hne
    exact ha (IsUnit.of_map (algebraMap A K) a (isUnit_iff_ne_zero.2 hne))
  have hsq : ∀ j, ∀ a ∈ maximalIdeal A ^ 2, D j a = 0 := fun j a ha => by
    rw [pow_two] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      rw [(D j).leibniz, Algebra.smul_def, Algebra.smul_def, h0 u hu, h0 v hv, zero_mul, zero_mul, add_zero]
    | add u _ v _ hu hv => rw [map_add, hu, hv, add_zero]
  have key : ∑ i, algebraMap A K (c i) • (fun j => D j (x i)) = 0 := by
    funext j
    rw [Finset.sum_apply, Pi.zero_apply, ← hsq j _ hc, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, (D j).leibniz, Algebra.smul_def (x k), h0 _ (m k), zero_mul, add_zero,
      smul_eq_mul, Algebra.smul_def]
  rw [Fintype.linearIndependent_iff] at h
  intro hu
  exact (hu.map (algebraMap A K)).ne_zero (h _ key i)

end ArtinAllFieldsProofs.RRegular5
