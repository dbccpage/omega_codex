import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Induction
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.rk_l3
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open ArtinGalois.Data (CycExt Ground)

theorem gal_iff {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem gal_anti {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A :=
  IntermediateField.fixingSubgroup_antitone h

theorem le_of_gal {A B : Fld} (h : Gal B ≤ Gal A) : A ≤ B := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup A, ← InfiniteGalois.fixedField_fixingSubgroup B]
  exact IntermediateField.fixedField_le h

theorem gal_fixed {M : Subgroup AbsGaloisRat} (h : IsOpen (M : Set AbsGaloisRat)) : Gal (IntermediateField.fixedField M) = M :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨M, Subgroup.isClosed_of_isOpen M h⟩

theorem fd_of_open {A : Fld} (h : IsOpen (Gal A : Set AbsGaloisRat)) : FiniteDimensional ℚ A :=
  (InfiniteGalois.isOpen_iff_finite A).1 h

theorem fd_of_le {A B : Fld} (h : A ≤ B) (hB : FiniteDimensional ℚ B) : FiniteDimensional ℚ A :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem open_of_fd {A : Fld} (h : FiniteDimensional ℚ A) : IsOpen (Gal A : Set AbsGaloisRat) := by
  have := h
  exact IntermediateField.fixingSubgroup_isOpen A

theorem finrank_gal {A B : Fld} (hA : FiniteDimensional ℚ A) (hB : FiniteDimensional ℚ B) (h : A ≤ B) :
    Module.finrank ℚ B = (Gal B).relIndex (Gal A) * Module.finrank ℚ A := by
  have : NumberField A := ⟨⟩
  have : NumberField B := ⟨⟩
  rw [show (Gal B).relIndex (Gal A) = A.relfinrank B from (TotallyRealFunctoriality.QuadraticStepLifting.rf h).symm, mul_comm]
  exact (IntermediateField.finrank_bot_mul_relfinrank h).symm

theorem cyc_of_hom {L : Fld} [FiniteDimensional ℚ L] {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (ψ : Gal L →* C) {F1 : Fld} (hF1 : FiniteDimensional ℚ F1)
    (hker : ∀ g : Gal L, (g : AbsGaloisRat) ∈ Gal F1 → ψ g = 1) :
    ∃ L' : Fld, CycExt (Nat.card ψ.range) L L' ∧ (∀ g : AbsGaloisRat, g ∈ Gal L' ↔ ∃ h : g ∈ Gal L, ψ ⟨g, h⟩ = 1) ∧
      L' ≤ L ⊔ F1 := by
  have := hF1
  let M : Subgroup AbsGaloisRat := ψ.ker.map (Gal L).subtype
  have hle : Gal (L ⊔ F1) ≤ M := fun g hg =>
    ⟨⟨g, gal_anti le_sup_left hg⟩, hker _ (gal_anti le_sup_right hg), rfl⟩
  have hopen : IsOpen (M : Set AbsGaloisRat) := Subgroup.isOpen_mono hle (open_of_fd inferInstance)
  let L' : Fld := IntermediateField.fixedField M
  have hG : Gal L' = M := gal_fixed hopen
  have hM : M ≤ Gal L := Subgroup.map_subtype_le _
  have h12 : L ≤ L' := le_of_gal (hG.le.trans hM)
  refine ⟨L', ⟨h12, fd_of_open (hG ▸ hopen), ?_, ?_, ?_⟩, fun g => ?_, le_of_gal (hle.trans hG.ge)⟩
  · rw [finrank_gal inferInstance (fd_of_open (hG ▸ hopen)) h12, hG]
    congr 1
    show (M.subgroupOf (Gal L)).index = _
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (Gal L).subtype_injective,
      Subgroup.index_ker]
  · intro g hg x hx
    refine (IntermediateField.mem_fixedField_iff _ _).2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have hc := (MonoidHom.normal_ker ψ).conj_mem a ha ⟨g, hg⟩⁻¹
    rw [inv_inv] at hc
    have e : (g⁻¹ * a.1 * g) x = x := (IntermediateField.mem_fixedField_iff _ _).1 hx _ ⟨_, hc, rfl⟩
    show a.1 (g x) = g x
    conv_rhs => rw [← e]
    exact (g.apply_symm_apply _).symm
  · obtain ⟨⟨r, s, hs⟩, hgen⟩ := IsCyclic.exists_generator (α := ψ.range)
    refine ⟨s.1, s.2, fun g hg => ?_⟩
    have hm := hgen ⟨ψ ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩
    rw [← mem_powers_iff_mem_zpowers] at hm
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, fun x hx => ?_⟩
    have hh : (s ^ m)⁻¹ * ⟨g, hg⟩ ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hs]
      exact inv_mul_eq_one.2 (congrArg Subtype.val hm)
    have e : ((s.1 ^ m)⁻¹ * g) x = x := (IntermediateField.mem_fixedField_iff _ _).1 hx _ ⟨_, hh, rfl⟩
    conv_rhs => rw [← e]
    exact ((s.1 ^ m).apply_symm_apply _).symm
  · rw [hG]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, ha⟩
    · rintro ⟨h, e⟩
      exact ⟨⟨g, h⟩, e, rfl⟩

theorem ground_le {F Ω F' : Fld} (h : Ground F Ω F') : F ≤ F' := by
  obtain ⟨m, t, h0, hm, h⟩ := h
  have : ∀ i ≤ m, F ≤ t i := fun i => by
    induction i with
    | zero => exact fun _ => h0.ge
    | succ i ih =>
      intro hi
      obtain ⟨-, e, he⟩ := h i (by omega)
      exact (ih (by omega)).trans he.1
  exact hm ▸ this m le_rfl

theorem ground_snoc {F Ω L L' : Fld} (h : Ground F Ω L) {e : ℕ} (hc : CycExt e L L') (hΩ : L' ≤ Ω) :
    Ground F Ω L' := by
  obtain ⟨m, t, h0, hm, h⟩ := h
  refine ⟨m + 1, Function.update t (m + 1) L', ?_, by simp, fun i hi => ?_⟩
  · rw [Function.update_of_ne (by omega), h0]
  · rw [Function.update_of_ne (show i ≠ m + 1 by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [Function.update_of_ne (by omega)]
      exact h i hi'
    · rw [Function.update_self, hm]
      exact ⟨hΩ, e, hc⟩

theorem reach_le {K K' : Fld} (h : ArtinGalois.Fam.Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨e, he⟩ := hs; exact ih.trans he.1

theorem reach_ground {F Ω L L' : Fld} (h : Ground F Ω L) (hr : ArtinGalois.Fam.Reach L L') (hΩ : L' ≤ Ω) :
    Ground F Ω L' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih =>
    obtain ⟨e, he⟩ := hs
    exact ground_snoc (ih (he.1.trans hΩ)) he hΩ

theorem reach_sol {K : Fld} [NumberField K] : ∀ (n : ℕ) (K1 : Fld) [NumberField K1], K1 ≤ K →
    (∀ g ∈ Gal K1, ∀ x ∈ K, g x ∈ K) → ArtinGalois.Fam.Sol K1 K → (Gal K).relIndex (Gal K1) = n → ArtinGalois.Fam.Reach K1 K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K1 _ h hn hs e
    by_cases hne : K1 = K
    · subst hne; exact Relation.ReflTransGen.refl
    · obtain ⟨l, K2, _, -, h12, h2, hc, hs2, hlt⟩ := ArtinGaloisProofs.F13_join.exists_step K1 K h hne hn hs
      exact Relation.ReflTransGen.head ⟨l, hc⟩
        (ih _ (e ▸ hlt) K2 h2 (fun g hg => hn g (gal_anti h12 hg)) hs2 rfl)

variable {p : ℕ} [Fact p.Prime] {F KM Ω : Fld}

theorem ground_closure (hΩ : ArtinGalois.Data.OmegaP (p := p) F KM Ω) (hF : FiniteDimensional ℚ F) {L L' : Fld}
    (hL : Ground F Ω L) (hfL : FiniteDimensional ℚ L) (h : L ≤ L') (hfL' : FiniteDimensional ℚ L')
    (hL' : L' ≤ Ω) :
    ∃ L'' : Fld, L' ≤ L'' ∧ Ground F Ω L'' ∧ ArtinGalois.Fam.Reach L L'' ∧
      ∀ g ∈ Gal L, ∀ x ∈ Gal L'', g * x * g⁻¹ ∈ Gal L'' := by
  have hFL' : F ≤ L' := (ground_le hL).trans h
  let M : Subgroup AbsGaloisRat := ((Gal L').subgroupOf (Gal F)).normalCore.map (Gal F).subtype
  have hMle : M ≤ Gal L' := by
    rintro _ ⟨a, ha, rfl⟩
    exact Subgroup.normalCore_le ((Gal L').subgroupOf (Gal F)) ha
  have hMo : IsOpen (M : Set AbsGaloisRat) := by
    have ho : IsOpen (((Gal L').subgroupOf (Gal F) : Subgroup (Gal F)) : Set (Gal F)) :=
      (open_of_fd hfL').preimage continuous_subtype_val
    have : CompactSpace (Gal F) :=
      isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (open_of_fd hF)).isCompact
    have := Subgroup.quotient_finite_of_isOpen _ ho
    have := Subgroup.finiteIndex_of_finite_quotient (H := (Gal L').subgroupOf (Gal F))
    have hc := Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ ho)
    have ho' := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc
    exact (open_of_fd hF).isOpenMap_subtype_val _ ho'
  let L'' : Fld := IntermediateField.fixedField M
  have hG : Gal L'' = M := gal_fixed hMo
  have hnorm : ∀ g ∈ Gal F, ∀ x ∈ Gal L'', g * x * g⁻¹ ∈ Gal L'' := by
    rw [hG]
    rintro g hg _ ⟨a, ha, rfl⟩
    exact ⟨_, (Subgroup.normalCore_normal _).conj_mem a ha ⟨g, hg⟩, rfl⟩
  have hΩ'' : L'' ≤ Ω := le_of_gal <| hG.symm ▸ fun g hg =>
    ⟨⟨g, gal_anti hΩ.1 hg⟩, fun a => gal_iff.2 fun x hx => by
      have hi : a.1⁻¹ x ∈ Ω := hΩ.2.1 _ (inv_mem a.2) x (hL' hx)
      show a.1 (g (a.1⁻¹ x)) = x
      rw [gal_iff.1 hg _ hi]
      exact a.1.apply_symm_apply x, rfl⟩
  have hle : L' ≤ L'' := le_of_gal (hG.le.trans hMle)
  have hF'' : F ≤ L'' := hFL'.trans hle
  have hfd : FiniteDimensional ℚ L'' := fd_of_open (hG ▸ hMo)
  have hst : ∀ g ∈ Gal F, ∀ x ∈ L'', g x ∈ L'' := by
    intro g hg x hx
    refine (IntermediateField.mem_fixedField_iff _ _).2 fun m hm => ?_
    have := hnorm g⁻¹ (inv_mem hg) m (hG.ge hm)
    rw [inv_inv] at this
    have e := gal_iff.1 this x hx
    show m (g x) = g x
    conv_rhs => rw [← e]
    exact (g.apply_symm_apply _).symm
  obtain ⟨m, hm⟩ := hΩ.2.2.2.1 L'' hF'' hΩ'' hfd hst
  have : NumberField L := ⟨⟩
  have : NumberField L'' := ⟨⟩
  have hsol : ArtinGalois.Fam.Sol L L'' := by
    refine ⟨m, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hm ⟨Subgroup.inclusion (gal_anti (ground_le hL)) a,
      map_derivedSeries_le_derivedSeries (Subgroup.inclusion (gal_anti (ground_le hL))) m
        (Subgroup.mem_map_of_mem _ ha), rfl⟩
  have hr : ArtinGalois.Fam.Reach L L'' :=
    reach_sol _ L (h.trans hle) (fun g hg => hst g (gal_anti (ground_le hL) hg)) hsol rfl
  exact ⟨L'', hle, reach_ground hL hr hΩ'', hr, fun g hg => hnorm g (gal_anti (ground_le hL) hg)⟩

end ArtinGaloisProofs.rk_l3
