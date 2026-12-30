import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.SubspaceCounting.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Count

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_mem_forall_notMem_of_finite [Infinite K] (W : Submodule K V)
    (S : Set (Submodule K V)) (hS : S.Finite) (h : ∀ p ∈ S, ¬ W ≤ p) :
    ∃ x ∈ W, ∀ p ∈ S, x ∉ p := by
  have : Finite S := hS.to_subtype
  obtain ⟨y, hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (K := K) (M := W) (fun p : S => (p.1).comap W.subtype) (by
      intro p hp
      apply h p.1 p.2
      intro z hz
      have : (⟨z, hz⟩ : W) ∈ (p.1).comap W.subtype := hp ▸ Submodule.mem_top
      exact this)
  exact ⟨y.1, y.2, fun p hp => hy ⟨p, hp⟩⟩

theorem natCard_subtype_eq_sum {ι α : Type*} [Finite ι] [DecidableEq α] (f : ι → α)
    (P : α → Prop) [DecidablePred P] (R : Finset α) (hR : ∀ e, f e ∈ R) :
    Nat.card {e // P (f e)} = ∑ a ∈ R.filter P, Nat.card {e // f e = a} := by
  classical
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (t := R.filter P) (f := f)
      (by intro e he; simpa [hR e] using he)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ ha.2, h⟩

theorem memCount_le_card {κ : Type*} [Finite κ] (A : κ → Submodule K V) (x : V) :
    memCount A x ≤ Nat.card κ := by
  unfold memCount
  exact Finite.card_subtype_le _

theorem memCount_eq_card_iff {κ : Type*} [Finite κ] (A : κ → Submodule K V) (x : V) :
    memCount A x = Nat.card κ ↔ ∀ v, x ∈ A v := by
  classical
  have := Fintype.ofFinite κ
  unfold memCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · intro h v
    have h2 : Finset.univ.filter (fun v => x ∈ A v) = Finset.univ :=
      Finset.eq_univ_of_card _ h
    exact Finset.filter_eq_self.mp h2 v (Finset.mem_univ v)
  · intro h
    rw [Finset.filter_true_of_mem (fun v _ => h v), Finset.card_univ]

theorem ne_top_of_codim_two [FiniteDimensional K V] {p : Submodule K V}
    (h : finrank K p + 2 ≤ finrank K V) : p ≠ ⊤ := by
  rintro rfl
  rw [finrank_top] at h
  omega

theorem ne_top_of_hyperplane [FiniteDimensional K V] {p : Submodule K V}
    (h : finrank K p + 1 = finrank K V) : p ≠ ⊤ := by
  rintro rfl
  rw [finrank_top] at h
  omega

theorem bot_ne_top_of_two_le [FiniteDimensional K V] (hV : 2 ≤ finrank K V) :
    (⊥ : Submodule K V) ≠ ⊤ := by
  intro h
  have := congrArg (fun p : Submodule K V => finrank K p) h
  simp only [finrank_bot, finrank_top] at this
  omega

theorem natCard_eq_zero_of_forall_notMem {κ : Type*} (A : κ → Submodule K V) (x : V)
    (h : ∀ v, x ∉ A v) : memCount A x = 0 := by
  unfold memCount
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun y => h y.1 y.2⟩)

theorem memCount_eq_add {ι : Type*} [Finite ι] (B : ι → Submodule K V) (x : V)
    (T W : Submodule K V) (hTW : T ≠ W) (hk : ∀ e, x ∈ B e ↔ (B e = T ∨ B e = W)) :
    memCount B x = Nat.card {e // B e = T} + Nat.card {e // B e = W} := by
  unfold memCount
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun e => e ∈ ({e | B e = T} ∪ {e | B e = W} : Set ι)) hk)]
  change ({e | B e = T} ∪ {e | B e = W} : Set ι).ncard =
    ({e | B e = T} : Set ι).ncard + ({e | B e = W} : Set ι).ncard
  exact Set.ncard_union_eq
    (Set.disjoint_left.mpr fun e h1 h2 => hTW ((h1 : B e = T).symm.trans h2))
    (Set.toFinite _) (Set.toFinite _)

theorem mem_iff_of_range_subset {ι : Type*} (B : ι → Submodule K V) (x : V)
    (S : Set (Submodule K V)) (W : Submodule K V) (hx : ∀ p ∈ S, x ∉ p) (hxW : x ∈ W)
    (hsub : Set.range B ⊆ S ∪ {⊤, W}) (e : ι) : x ∈ B e ↔ (B e = ⊤ ∨ B e = W) := by
  constructor
  · intro hm
    by_contra hne
    rcases hsub ⟨e, rfl⟩ with hin | hin
    · exact hx _ hin hm
    · exact hne hin
  · rintro (he | he)
    · exact he ▸ Submodule.mem_top
    · exact he ▸ hxW

theorem card_top_eq [Infinite K] [FiniteDimensional K V] (hV : 2 ≤ finrank K V)
    {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    (B : ι → Submodule K V) (A : κ → Submodule K V)
    (B' : ι' → Submodule K V) (A' : κ' → Submodule K V)
    (h : IsEdgeVertexFamily B A) (h' : IsEdgeVertexFamily B' A')
    (hf : ∀ x : V, x ≠ 0 → signedCount B A x = signedCount B' A' x) :
    Nat.card {e // B e = ⊤} = Nat.card {e // B' e = ⊤} := by
  set S : Set (Submodule K V) :=
    (Set.range B ∪ Set.range B' ∪ Set.range A ∪ Set.range A' ∪ {⊥}) \ {⊤} with hS
  have hSf : S.Finite :=
    ((((Set.finite_range B).union (Set.finite_range B')).union (Set.finite_range A)).union
      (Set.finite_range A') |>.union (Set.finite_singleton _)).sdiff
  obtain ⟨x, -, hx⟩ := exists_mem_forall_notMem_of_finite (⊤ : Submodule K V) S hSf
    (fun p hp hle => hp.2 (top_le_iff.mp hle))
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ⊥ ⟨Or.inr rfl, bot_ne_top_of_two_le hV⟩ (Submodule.zero_mem _)
  have kB : ∀ e, x ∈ B e ↔ B e = ⊤ := fun e =>
    ⟨fun hm => by_contra fun hne => hx (B e) ⟨Or.inl (Or.inl (Or.inl (Or.inl ⟨e, rfl⟩))), hne⟩ hm,
     fun he => he ▸ Submodule.mem_top⟩
  have kB' : ∀ e, x ∈ B' e ↔ B' e = ⊤ := fun e =>
    ⟨fun hm => by_contra fun hne => hx (B' e) ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨e, rfl⟩))), hne⟩ hm,
     fun he => he ▸ Submodule.mem_top⟩
  have kA : memCount A x = 0 := natCard_eq_zero_of_forall_notMem A x fun v =>
    hx (A v) ⟨Or.inl (Or.inl (Or.inr ⟨v, rfl⟩)), ne_top_of_codim_two (h.2 v)⟩
  have kA' : memCount A' x = 0 := natCard_eq_zero_of_forall_notMem A' x fun v =>
    hx (A' v) ⟨Or.inl (Or.inr ⟨v, rfl⟩), ne_top_of_codim_two (h'.2 v)⟩
  have e1 : memCount B x = Nat.card {e // B e = ⊤} :=
    Nat.card_congr (Equiv.subtypeEquivRight kB)
  have e2 : memCount B' x = Nat.card {e // B' e = ⊤} :=
    Nat.card_congr (Equiv.subtypeEquivRight kB')
  have := hf x hx0
  unfold signedCount at this
  rw [e1, e2, kA, kA'] at this
  omega

theorem card_hyperplane_eq [Infinite K] [FiniteDimensional K V] (hV : 2 ≤ finrank K V)
    {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    (B : ι → Submodule K V) (A : κ → Submodule K V)
    (B' : ι' → Submodule K V) (A' : κ' → Submodule K V)
    (h : IsEdgeVertexFamily B A) (h' : IsEdgeVertexFamily B' A')
    (hf : ∀ x : V, x ≠ 0 → signedCount B A x = signedCount B' A' x)
    (W : Submodule K V) (hW : finrank K W + 1 = finrank K V) :
    Nat.card {e // B e = W} = Nat.card {e // B' e = W} := by
  have hT := card_top_eq hV B A B' A' h h' hf
  have hWt : W ≠ ⊤ := ne_top_of_hyperplane hW
  set S : Set (Submodule K V) :=
    (Set.range B ∪ Set.range B' ∪ Set.range A ∪ Set.range A' ∪ {⊥}) \ {⊤, W} with hS
  have hSf : S.Finite :=
    ((((Set.finite_range B).union (Set.finite_range B')).union (Set.finite_range A)).union
      (Set.finite_range A') |>.union (Set.finite_singleton _)).sdiff
  have hyp : ∀ p : Submodule K V, (p = ⊤ ∨ finrank K p + 1 = finrank K V) →
      p ∉ ({⊤, W} : Set (Submodule K V)) → ¬ W ≤ p := by
    intro p hp hpn hle
    have hpt : p ≠ ⊤ := fun hh => hpn (Or.inl hh)
    have hpW : p ≠ W := fun hh => hpn (Or.inr hh)
    have hr := hp.resolve_left hpt
    exact hpW (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hcod : ∀ p : Submodule K V, finrank K p + 2 ≤ finrank K V → ¬ W ≤ p := by
    intro p hp hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨x, hxW, hx⟩ := exists_mem_forall_notMem_of_finite W S hSf (by
    rintro p ⟨hp, hpn⟩
    rcases hp with (((⟨e, rfl⟩ | ⟨e, rfl⟩) | ⟨v, rfl⟩) | ⟨v, rfl⟩) | hp
    · exact hyp _ (h.1 e) hpn
    · exact hyp _ (h'.1 e) hpn
    · exact hcod _ (h.2 v)
    · exact hcod _ (h'.2 v)
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      intro hle
      have := Submodule.finrank_mono hle
      rw [finrank_bot] at this
      omega)
  have hx0 : x ≠ 0 := by
    rintro rfl
    refine hx ⊥ ⟨Or.inr rfl, ?_⟩ (Submodule.zero_mem _)
    rintro (hh | hh)
    · exact bot_ne_top_of_two_le hV hh
    · have := congrArg (fun p : Submodule K V => finrank K p) hh
      simp only [finrank_bot] at this
      omega
  have sub : ∀ p, p ∉ ({⊤, W} : Set (Submodule K V)) → p ∈ Set.range B ∪ Set.range B' ∪
      Set.range A ∪ Set.range A' ∪ {⊥} → p ∈ S ∪ {⊤, W} := fun p hpn hp => Or.inl ⟨hp, hpn⟩
  have rB : Set.range B ⊆ S ∪ {⊤, W} := by
    rintro p ⟨e, rfl⟩
    by_cases hpn : B e ∈ ({⊤, W} : Set (Submodule K V))
    · exact Or.inr hpn
    · exact sub _ hpn (Or.inl (Or.inl (Or.inl (Or.inl ⟨e, rfl⟩))))
  have rB' : Set.range B' ⊆ S ∪ {⊤, W} := by
    rintro p ⟨e, rfl⟩
    by_cases hpn : B' e ∈ ({⊤, W} : Set (Submodule K V))
    · exact Or.inr hpn
    · exact sub _ hpn (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, rfl⟩))))
  have kA : memCount A x = 0 := natCard_eq_zero_of_forall_notMem A x fun v =>
    hx (A v) ⟨Or.inl (Or.inl (Or.inr ⟨v, rfl⟩)), fun hh => hcod _ (h.2 v)
      (by rcases hh with hh | hh
          · rw [hh]; exact le_top
          · rw [hh])⟩
  have kA' : memCount A' x = 0 := natCard_eq_zero_of_forall_notMem A' x fun v =>
    hx (A' v) ⟨Or.inl (Or.inr ⟨v, rfl⟩), fun hh => hcod _ (h'.2 v)
      (by rcases hh with hh | hh
          · rw [hh]; exact le_top
          · rw [hh])⟩
  have e1 := memCount_eq_add B x ⊤ W hWt.symm (mem_iff_of_range_subset B x S W hx hxW rB)
  have e2 := memCount_eq_add B' x ⊤ W hWt.symm (mem_iff_of_range_subset B' x S W hx hxW rB')
  have := hf x hx0
  unfold signedCount at this
  rw [e1, e2, kA, kA'] at this
  omega

theorem signedCount_determines_thm [Infinite K] [FiniteDimensional K V] (hV : 2 ≤ finrank K V)
    {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    (B : ι → Submodule K V) (A : κ → Submodule K V)
    (B' : ι' → Submodule K V) (A' : κ' → Submodule K V)
    (h : IsEdgeVertexFamily B A) (h' : IsEdgeVertexFamily B' A')
    (hf : ∀ x : V, x ≠ 0 → signedCount B A x = signedCount B' A' x) :
    Nat.card {e // B e = ⊤} = Nat.card {e // B' e = ⊤} ∧
      (∀ W : Submodule K V, finrank K W + 1 = finrank K V →
        Nat.card {e // B e = W} = Nat.card {e // B' e = W}) ∧
      (∀ x : V, x ≠ 0 → memCount A x = memCount A' x) := by
  classical
  refine ⟨card_top_eq hV B A B' A' h h' hf, card_hyperplane_eq hV B A B' A' h h' hf, ?_⟩
  intro x hx
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  set R : Finset (Submodule K V) := Finset.univ.image B ∪ Finset.univ.image B' with hR
  have hRB : ∀ e, B e ∈ R := fun e => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hRB' : ∀ e, B' e ∈ R := fun e => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hcB : memCount B x = memCount B' x := by
    unfold memCount
    rw [natCard_subtype_eq_sum B (fun p => x ∈ p) R hRB,
      natCard_subtype_eq_sum B' (fun p => x ∈ p) R hRB']
    refine Finset.sum_congr rfl fun a ha => ?_
    have hat : a = ⊤ ∨ finrank K a + 1 = finrank K V := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with hh | hh
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hh
        exact h.1 e
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hh
        exact h'.1 e
    rcases hat with rfl | hat
    · exact card_top_eq hV B A B' A' h h' hf
    · exact card_hyperplane_eq hV B A B' A' h h' hf a hat
  have := hf x hx
  unfold signedCount at this
  rw [hcB] at this
  omega

theorem mem_iInf_iff_isMax_thm {κ : Type*} [Finite κ] (A : κ → Submodule K V)
    (hA : (⨅ v, A v) ≠ ⊥) (x : V) (hx : x ≠ 0) :
    x ∈ (⨅ v, A v) ↔ ∀ y : V, y ≠ 0 → memCount A y ≤ memCount A x := by
  have _ := hx
  constructor
  · intro hm y _
    rw [(memCount_eq_card_iff A x).mpr (Submodule.mem_iInf _ |>.mp hm)]
    exact memCount_le_card A y
  · intro hmax
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hA
    have h1 := (memCount_eq_card_iff A y).mpr (Submodule.mem_iInf _ |>.mp hy)
    have h2 := hmax y hy0
    have h3 := memCount_le_card A x
    exact (Submodule.mem_iInf _).mpr ((memCount_eq_card_iff A x).mp (by omega))

theorem iInf_eq_of_signedCount_eq_thm [Infinite K] [FiniteDimensional K V]
    (hV : 2 ≤ finrank K V)
    {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
    (B : ι → Submodule K V) (A : κ → Submodule K V)
    (B' : ι' → Submodule K V) (A' : κ' → Submodule K V)
    (h : IsEdgeVertexFamily B A) (h' : IsEdgeVertexFamily B' A')
    (hf : ∀ x : V, x ≠ 0 → signedCount B A x = signedCount B' A' x)
    (hA : (⨅ v, A v) ≠ ⊥) (hA' : (⨅ v, A' v) ≠ ⊥) :
    (⨅ v, A v) = (⨅ v, A' v) := by
  have hc := (signedCount_determines_thm hV B A B' A' h h' hf).2.2
  ext x
  by_cases hx : x = 0
  · subst hx
    simp only [Submodule.zero_mem]
  · rw [mem_iInf_iff_isMax_thm A hA x hx, mem_iInf_iff_isMax_thm A' hA' x hx]
    constructor
    · intro hm y hy
      rw [← hc y hy, ← hc x hx]
      exact hm y hy
    · intro hm y hy
      rw [hc y hy, hc x hx]
      exact hm y hy

theorem witness_thm :
    let Bw : Fin 2 → Submodule ℚ (Fin 3 → ℚ) :=
      ![⊤, LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0)]
    let Aw : Fin 1 → Submodule ℚ (Fin 3 → ℚ) := ![ℚ ∙ (Pi.single 0 1 : Fin 3 → ℚ)]
    2 ≤ finrank ℚ (Fin 3 → ℚ) ∧ IsEdgeVertexFamily Bw Aw ∧ Bw 1 ≠ ⊤ ∧
      (⨅ v, Aw v) ≠ ⊥ := by
  intro Bw Aw
  have hd : finrank ℚ (Fin 3 → ℚ) = 3 := by simp
  have hv : (Pi.single 0 1 : Fin 3 → ℚ) ≠ 0 := by
    intro hh
    have := congrFun hh 0
    simp at this
  have hker : finrank ℚ (LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0)) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0)
    have hrange : LinearMap.range (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      exact ⟨fun _ => c, rfl⟩
    rw [hrange, finrank_top, hd] at hrn
    simp at hrn
    omega
  refine ⟨by omega, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e
    fin_cases e
    · exact Or.inl rfl
    · right
      show finrank ℚ (LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0)) + 1 = _
      rw [hker, hd]
  · intro v
    fin_cases v
    show finrank ℚ (ℚ ∙ (Pi.single 0 1 : Fin 3 → ℚ)) + 2 ≤ _
    rw [finrank_span_singleton hv, hd]
  · show LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0) ≠ ⊤
    intro hh
    have : (Pi.single 0 1 : Fin 3 → ℚ) ∈
        LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0) := hh ▸ Submodule.mem_top
    simp at this
  · rw [Submodule.ne_bot_iff]
    refine ⟨Pi.single 0 1, ?_, hv⟩
    rw [Submodule.mem_iInf]
    intro v
    fin_cases v
    exact Submodule.mem_span_singleton_self _

end AbsoluteGrothendieck.ResiduesAndForms.C.Count
