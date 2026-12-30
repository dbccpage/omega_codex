import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.Points

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingSubstitution
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

abbrev Gen (L : ∀ v : WildPrime F, LocBasis v.1) : Type := ↥{a : LCo F n | IsGen L a}

def genOf (L : ∀ v : WildPrime F, LocBasis v.1) :
    Unit ⊕ Fin n ⊕ (Σ _ : WildPrime F, ElementCoordinate n) ⊕ (Σ v : WildPrime F, Fin (v.1.place.locDeg F.G + 1) × ElementCoordinate n) ⊕
      (Σ v : WildPrime F, Fin (v.1.place.locDeg F.G + 1) × Fin (n + 1)) → LCo F n
  | .inl _ => .par .w
  | .inr (.inl j) => .t j
  | .inr (.inr (.inl ⟨v, a⟩)) => .c v (L v).s a
  | .inr (.inr (.inr (.inl ⟨v, i, a⟩))) => .c v ((L v).g i) a
  | .inr (.inr (.inr (.inr ⟨v, i, k⟩))) => .par (.δ v ((L v).g i) k)

theorem finite_gen (L : ∀ v : WildPrime F, LocBasis v.1) : {a : LCo F n | IsGen L a}.Finite := by
  refine (Set.finite_range (genOf L)).subset fun a ha => ?_
  rcases a with (_ | ⟨v, g, k⟩) | j | ⟨v, g, a⟩
  · exact ⟨.inl (), rfl⟩
  · obtain ⟨i, rfl⟩ := ha; exact ⟨.inr (.inr (.inr (.inr ⟨v, i, k⟩))), rfl⟩
  · exact ⟨.inr (.inl j), rfl⟩
  · rcases ha with rfl | ⟨i, rfl⟩
    · exact ⟨.inr (.inr (.inl ⟨v, a⟩)), rfl⟩
    · exact ⟨.inr (.inr (.inr (.inl ⟨v, i, a⟩))), rfl⟩

instance (L : ∀ v : WildPrime F, LocBasis v.1) : Finite (Gen (n := n) L) := (finite_gen L).to_subtype

section
open scoped ArtinAllFields.EF.RankInduction₂.Rep
variable {O : Type} [CommRing O] [IsScal p O]

variable (O) in
def variableInclusion (T : Set (LCo F n)) : Ser O T →ₐ[O] 𝕃 O F n := Ser.ev O fun a => Ser.X O a.1

theorem variableInclusion_X (T : Set (LCo F n)) (a : T) : variableInclusion O T (Ser.X O a) = Ser.X O a.1 :=
  Ser.ev_X (fun _ => Ser.X_mem _) a

variable (O) in
abbrev incl (L : ∀ v : WildPrime F, LocBasis v.1) : Ser O (Gen (n := n) L) →ₐ[O] 𝕃 O F n := variableInclusion O {a | IsGen L a}

theorem incl_X (L : ∀ v : WildPrime F, LocBasis v.1) (a : Gen (n := n) L) : incl O L (Ser.X O a) = Ser.X O a.1 := variableInclusion_X _ a

omit [Fact p.Prime] in
theorem hausdorff_of_sq {Q : Type} [CommRing Q] [IsLocalRing Q] (h : maximalIdeal Q ^ 2 = ⊥) : IsHausdorff (maximalIdeal Q) Q :=
  ⟨fun x k => by
    have := k 2
    rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, h] at this
    simpa using this⟩

theorem surjective_of_set (L : ∀ v : WildPrime F, LocBasis v.1) {I : Ideal (𝕃 O F n)} (hI : locs O F n ≤ I) [IsCNL (𝕃 O F n ⧸ I)]
    (T : Set (LCo F n)) [Finite T] (hT : ∀ a, IsGen L a → a ∈ T ∨ Ser.X O a ∈ I) :
    Function.Surjective ((Ideal.Quotient.mkₐ O I).comp (variableInclusion O T)) := by
  have := Rep.isCompleteNoetherianLocal_series_of_finite (p := p) (O := O) (σ := T)
  have hIt : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have : Fact (I ≠ ⊤) := ⟨hIt⟩
  set A := Ser O T
  set C := 𝕃 O F n ⧸ I
  set φ := (Ideal.Quotient.mkₐ O I).comp (variableInclusion O T) with hφ
  have lφ : IsLocalHom φ := Rep.local_comp _ _
  set J : Ideal C := (maximalIdeal A).map φ.toRingHom with hJdef
  have hJ : J ≤ maximalIdeal C := by
    have : IsLocalHom φ.toRingHom := ⟨lφ.1⟩
    exact Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit φ.toRingHom x hx
  have co (c : O) (hc : c ∈ maximalIdeal O) : algebraMap O C c ∈ J := by
    rw [← φ.commutes]
    exact Ideal.mem_map_of_mem φ.toRingHom fun u => hc ((AnalyticLocalRing.loc (O := O) (B := A)).1 c u)
  have gJ (a : LCo F n) (ha : IsGen L a) : Ideal.Quotient.mk I (Ser.X O a) ∈ J := by
    rcases hT a ha with ha | ha
    · have : φ (Ser.X O ⟨a, ha⟩) = Ideal.Quotient.mk I (Ser.X O a) := by
        simp [φ, variableInclusion_X]
      rw [← this]; exact Ideal.mem_map_of_mem φ.toRingHom (Ser.X_mem _)
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact zero_mem _
  have spanm : Ideal.span (Set.range (Ser.X O (σ := LCo F n))) ≤ maximalIdeal (𝕃 O F n) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun a => Ser.X_mem a)
  have dec (r : 𝕃 O F n) : Ideal.Quotient.mk I r - algebraMap O C (Ser.const O r) =
      Ideal.Quotient.mk I (r - algebraMap O (𝕃 O F n) (Ser.const O r)) := by
    rw [map_sub]; rfl
  set K : Ideal C := J ⊔ maximalIdeal C ^ 2
  have hK : K ≤ maximalIdeal C := sup_le hJ (Ideal.pow_le_self two_ne_zero)
  have : Fact (K ≠ ⊤) := ⟨ne_top_of_le_ne_top (maximalIdeal.isMaximal C).ne_top hK⟩
  set f : 𝕃 O F n →ₐ[O] C ⧸ K := (Ideal.Quotient.mkₐ O K).comp (Ideal.Quotient.mkₐ O I)
  have lf : IsLocalHom f := ⟨fun x u => (Rep.localMk (K := I)).1 _ ((Rep.localMk (K := K)).1 _ u)⟩
  have loc : IsLoc ((uL O F n).map f) := by
    refine (Rep.problem_loc n F O).of_le f ?_
    rw [← Rep.locs_eq_ideal_isLoc]
    intro x hx
    show Ideal.Quotient.mk K (Ideal.Quotient.mk I x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hI hx), map_zero]
  have p0 : (p : C ⧸ K) = 0 := by
    rw [← map_natCast (algebraMap O (C ⧸ K))]
    show Ideal.Quotient.mk K (algebraMap O C p) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (by simpa using co p IsScal.p_mem))
  have E := Loc.eq_of_gens (p0 ▸ zero_mem _) (hausdorff_of_sq (Rep.nil_quot le_sup_right)) L loc Rep.loc_zero
    (fun a => by rw [coord_map_universalLocal]; exact Rep.X_mem f a) (fun a => by rw [Rep.loc_co_of]; exact zero_mem _)
    (fun a ha => by
      rw [coord_map_universalLocal, Rep.loc_co_of]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (gJ a ha)))
  have vK (a : LCo F n) : Ideal.Quotient.mk I (Ser.X O a) ∈ K := by
    have := congrArg (fun P : Loc F n (C ⧸ K) => P.co a) E
    simp only [coord_map_universalLocal, Rep.loc_co_of] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  have spanK : Ideal.span (Set.range (Ser.X O (σ := LCo F n))) ≤ K.comap (Ideal.Quotient.mk I) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 vK)
  have step2 : maximalIdeal C ≤ J ⊔ maximalIdeal C ^ 2 := by
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have d := spanK (Ser.sub_const_mem r)
    rw [Ideal.mem_comap, ← dec] at d
    have hc : Ser.const O r ∈ maximalIdeal O := fun u => by
      have : algebraMap O C (Ser.const O r) ∈ maximalIdeal C := by
        have := (maximalIdeal C).sub_mem hy (hK d)
        simpa using this
      exact this (u.map _)
    simpa using K.add_mem d (Ideal.mem_sup_left (co _ hc))
  have eJ : J = maximalIdeal C := by
    refine le_antisymm hJ (Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal C) (IsNoetherian.noetherian _) ?_ ?_)
    · rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · rw [Ideal.smul_eq_mul, ← pow_two]; exact step2
  have : IsHausdorff J C := eJ ▸ inferInstance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal A) φ.toRingHom (fun y => ?_)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨algebraMap O A (Ser.const O r), ?_⟩
  have m : Ideal.Quotient.mk I r - algebraMap O C (Ser.const O r) ∈ maximalIdeal C := by
    rw [dec]; exact map_nonunit (Ideal.Quotient.mk I) _ (spanm (Ser.sub_const_mem r))
  rw [RingHom.comp_apply]
  show Ideal.Quotient.mk J (φ (algebraMap O A (Ser.const O r))) = _
  rw [φ.commutes]
  exact Ideal.Quotient.eq.2 (by rw [eJ, ← neg_sub]; exact neg_mem m)

theorem surjective_gens (L : ∀ v : WildPrime F, LocBasis v.1) {I : Ideal (𝕃 O F n)} (hI : locs O F n ≤ I) [IsCNL (𝕃 O F n ⧸ I)] :
    Function.Surjective ((Ideal.Quotient.mkₐ O I).comp (incl O L)) :=
  surjective_of_set L hI {a | IsGen L a} fun _ ha => .inl ha

theorem surjective_pattern (L : ∀ v : WildPrime F, LocBasis v.1) {I : Ideal (𝕃 O F n)} (hI : locs O F n ≤ I) [IsCNL (𝕃 O F n ⧸ I)]
    (free : WildPrime F → Fin (n + 1) → Fin (n + 1) → Prop)
    (hz : ∀ v g (i k : Fin (n + 1)), i ≠ k → ¬ free v i k → Ser.X O (.c v g (.y i k)) ∈ I) :
    Function.Surjective ((Ideal.Quotient.mkₐ O I).comp (variableInclusion O
      {a | IsGen L a ∧ ∀ v g (i k : Fin (n + 1)), a = .c v g (.y i k) → i = k ∨ free v i k})) := by
  have : Finite ↥{a : LCo F n | IsGen L a ∧ ∀ v g (i k : Fin (n + 1)), a = .c v g (.y i k) → i = k ∨ free v i k} :=
    ((finite_gen L).subset fun _ ha => ha.1).to_subtype
  refine surjective_of_set L hI _ fun a ha => ?_
  by_cases H : ∀ v g (i k : Fin (n + 1)), a = .c v g (.y i k) → i = k ∨ free v i k
  · exact .inl ⟨ha, H⟩
  · simp only [not_forall, not_or] at H
    obtain ⟨v, g, i, k, rfl, ne, nf⟩ := H
    exact .inr (hz v g i k ne nf)

theorem tan_eq_of_gens (L : ∀ v : WildPrime F, LocBasis v.1) {I : Ideal (𝕃 O F n)} (hI : locs O F n ≤ I) [IsCNL (𝕃 O F n ⧸ I)]
    {B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] [AnalyticLocalRing O B] (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f]
    {d d' : 𝕃 O F n →ₗ[O] B} (hd : d ∈ Tan f (I : Set (𝕃 O F n))) (hd' : d' ∈ Tan f (I : Set (𝕃 O F n)))
    (h : ∀ a, IsGen L a → d (Ser.X O a) = d' (Ser.X O a)) : d = d' := by
  have : IsLocalHom (f.comp (incl O L)) := Rep.local_comp f (incl O L)
  have e : d ∘ₗ (incl O L).toLinearMap = d' ∘ₗ (incl O L).toLinearMap :=
    Ser.tan_ext (f.comp (incl O L)) (SerAux.tan_comp hd _) (SerAux.tan_comp hd' _) fun a => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, incl_X]
      exact h a.1 a.2
  refine LinearMap.ext fun x => ?_
  obtain ⟨r, hr⟩ := surjective_gens L hI (Ideal.Quotient.mk I x)
  have hx : x - incl O L r ∈ I := Ideal.Quotient.eq.1 hr.symm
  have k (δ : 𝕃 O F n →ₗ[O] B) (hδ : δ ∈ Tan f (I : Set (𝕃 O F n))) : δ x = δ (incl O L r) := by
    rw [← sub_eq_zero, ← map_sub]; exact hδ.2 _ hx
  rw [k d hd, k d' hd']
  exact LinearMap.congr_fun e r

end

end ArtinAllFieldsProofs.ErasingSubstitution
