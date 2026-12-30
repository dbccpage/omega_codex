import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
set_option autoImplicit false
open NumberField IntermediateField
open scoped Classical commutatorElement
noncomputable section
namespace ArtinGaloisProofs.F13_join
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)

theorem exists_prime {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : N ≠ ⊤)
    {m : ℕ} (hm : derivedSeries G m ≤ N) :
    ∃ H : Subgroup G, N ≤ H ∧ H.Normal ∧ H.index.Prime := by
  have hs : Group.IsSolvable (G ⧸ N) := ⟨m, by
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N) m, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hm⟩
  have hnt : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.2 hN
  let C : Subgroup (G ⧸ N) := commutator (G ⧸ N)
  have hC : C ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ N)).ne
  obtain ⟨M, hM, hCM⟩ := (eq_top_or_exists_le_coatom C).resolve_left hC
  have hMn : M.Normal := ⟨fun a ha g => by
    have e : g * a * g⁻¹ = ⁅g, a⁆ * a := by simp [commutatorElement_def]
    rw [e]
    exact mul_mem (hCM (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top a))) ha⟩
  let f := QuotientGroup.mk' M
  have hker : f.ker = M := QuotientGroup.ker_mk' M
  letI : CommGroup ((G ⧸ N) ⧸ M) :=
    { (inferInstance : Group ((G ⧸ N) ⧸ M)) with
      mul_comm := fun x y => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        refine (QuotientGroup.eq (s := M)).2 ?_
        have e : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
        rw [e]
        exact hCM (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) }
  have : Nontrivial ((G ⧸ N) ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
  have : IsSimpleGroup ((G ⧸ N) ⧸ M) := ⟨fun X _ => by
    have hle : M ≤ X.comap f := hker.symm.le.trans (Subgroup.ker_le_comap f X)
    rw [← Subgroup.map_comap_eq_self_of_surjective (f := f) (QuotientGroup.mk'_surjective M) X]
    rcases hle.lt_or_eq with h | h
    · right
      rw [hM.2 _ h, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
    · left
      rw [← h, Subgroup.map_eq_bot_iff, hker]⟩
  refine ⟨M.comap (QuotientGroup.mk' N), ?_, hMn.comap _, ?_⟩
  · exact (QuotientGroup.ker_mk' N).symm.le.trans (Subgroup.ker_le_comap _ _)
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), Subgroup.index_eq_card]
    exact IsSimpleGroup.prime_card

theorem gal_anti {A E : Fld} (h : A ≤ E) : Gal E ≤ Gal A := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem exists_step (K1 K : Fld) [NumberField K1] [NumberField K] (h : K1 ≤ K) (hne : K1 ≠ K)
    (hn : ∀ g ∈ Gal K1, ∀ x ∈ K, g x ∈ K) (hs : Sol K1 K) :
    ∃ (l : ℕ) (K2 : Fld) (_ : NumberField K2), l.Prime ∧ K1 ≤ K2 ∧ K2 ≤ K ∧ ArtinGalois.Data.CycExt l K1 K2 ∧ Sol K2 K ∧
      (Gal K).relIndex (Gal K2) < (Gal K).relIndex (Gal K1) := by
  let N : Subgroup (Gal K1) := (Gal K).subgroupOf (Gal K1)
  have hNn : N.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    show g.1 (a.1 ((g.1)⁻¹ x)) = x
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 ha _ (hn _ (inv_mem g.2) x hx)]
    exact g.1.apply_symm_apply x⟩
  have hpos : 0 < (Gal K).relIndex (Gal K1) := by
    rw [show (Gal K).relIndex (Gal K1) = K1.relfinrank K from (TotallyRealFunctoriality.QuadraticStepLifting.rf h).symm]
    apply Nat.pos_of_ne_zero
    intro e
    have e1 := IntermediateField.finrank_bot_mul_relfinrank h
    rw [e, mul_zero] at e1
    exact (Module.finrank_pos (R := ℚ) (M := K)).ne e1
  have : N.FiniteIndex := ⟨hpos.ne'⟩
  have hN : N ≠ ⊤ := fun e => hne <| le_antisymm h <| by
    have hh : Gal K1 ≤ Gal K := Subgroup.subgroupOf_eq_top.1 e
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, ← InfiniteGalois.fixedField_fixingSubgroup K1]
    exact IntermediateField.fixedField_le hh
  obtain ⟨m, hm⟩ := hs
  obtain ⟨H, hNH, hHn, hl⟩ := exists_prime N hN (m := m) fun g hg => hm ⟨g, hg, rfl⟩
  let M : Subgroup AbsGaloisRat := H.map (Gal K1).subtype
  have hM1 : M ≤ Gal K1 := Subgroup.map_subtype_le H
  have hKM : Gal K ≤ M := fun g hg => ⟨⟨g, gal_anti h hg⟩, hNH hg, rfl⟩
  have hopen : IsOpen (M : Set AbsGaloisRat) := Subgroup.isOpen_mono hKM (IntermediateField.fixingSubgroup_isOpen K)
  let K2 : Fld := IntermediateField.fixedField M
  have hG2 : Gal K2 = M := InfiniteGalois.fixingSubgroup_fixedField ⟨M, Subgroup.isClosed_of_isOpen M hopen⟩
  have h12 : K1 ≤ K2 := (IntermediateField.le_iff_le _ _).2 hM1
  have h2 : K2 ≤ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact IntermediateField.fixedField_le hKM
  have fd : FiniteDimensional ℚ K2 := FiniteDimensional.of_injective (IntermediateField.inclusion h2).toLinearMap
    (IntermediateField.inclusion h2).injective
  have nf : NumberField K2 := ⟨⟩
  have hrel : (Gal K2).relIndex (Gal K1) = H.index := by
    rw [hG2]
    show (M.subgroupOf (Gal K1)).index = _
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (Gal K1).subtype_injective]
  have hmem : ∀ g : Gal K1, g ∈ H → ∀ x ∈ K2, g.1 x = x := fun g hg x hx =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx g.1 ⟨g, hg, rfl⟩
  refine ⟨H.index, K2, nf, hl, h12, h2, ⟨h12, fd, ?_, ?_, ?_⟩, ⟨m, ?_⟩, ?_⟩
  · rw [← hrel, show (Gal K2).relIndex (Gal K1) = K1.relfinrank K2 from (TotallyRealFunctoriality.QuadraticStepLifting.rf h12).symm, mul_comm,
      IntermediateField.finrank_bot_mul_relfinrank h12]
  · intro g hg x hx
    refine (IntermediateField.mem_fixedField_iff _ _).2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have hc := hHn.conj_mem a ha ⟨g, hg⟩⁻¹
    rw [inv_inv] at hc
    have e : (g⁻¹ * a.1 * g) x = x := hmem _ hc x hx
    show a.1 (g x) = g x
    conv_rhs => rw [← e]
    exact (g.apply_symm_apply _).symm
  · have : Fact H.index.Prime := ⟨hl⟩
    obtain ⟨s, hsH⟩ : ∃ s : Gal K1, s ∉ H := by
      by_contra hh
      push Not at hh
      exact hl.ne_one (Subgroup.index_eq_one.2 ((Subgroup.eq_top_iff' H).2 hh))
    refine ⟨s.1, s.2, fun g hg => ?_⟩
    have hs1 : (s : Gal K1 ⧸ H) ≠ 1 := fun e => hsH ((QuotientGroup.eq_one_iff s).1 e)
    obtain ⟨n, hn'⟩ := mem_powers_of_prime_card (p := H.index) (g' := ((⟨g, hg⟩ : Gal K1) : Gal K1 ⧸ H))
      H.index_eq_card.symm hs1
    refine ⟨n, fun x hx => ?_⟩
    have hh : (s ^ n)⁻¹ * ⟨g, hg⟩ ∈ H := QuotientGroup.eq.1 (by rw [QuotientGroup.mk_pow]; exact hn')
    have e : ((s.1 ^ n)⁻¹ * g) x = x := hmem _ hh x hx
    conv_rhs => rw [← e]
    exact ((s.1 ^ n).apply_symm_apply _).symm
  · rintro _ ⟨a, ha, rfl⟩
    have hle : Gal K2 ≤ Gal K1 := gal_anti h12
    exact hm ⟨Subgroup.inclusion hle a,
      map_derivedSeries_le_derivedSeries (Subgroup.inclusion hle) m (Subgroup.mem_map_of_mem _ ha), rfl⟩
  · have e := Subgroup.relIndex_mul_relIndex (Gal K) (Gal K2) (Gal K1) (gal_anti h2) (gal_anti h12)
    rw [hrel] at e
    rw [← e] at hpos ⊢
    exact lt_mul_of_one_lt_right (Nat.pos_of_mul_pos_right hpos) hl.one_lt

theorem main [CanP] (hb : FamilyInductionBase) (hst : FamilyInductionStep) : SolubleDescentTheorem := by
  intro B D c 𝔊 φ0 𝓕 A hA
  suffices H : ∀ (n : ℕ) (K1 : Fld) [NumberField K1] (h : D.kF ≤ K1) (h' : K1 ≤ D.K), Sol K1 D.K →
      (Gal D.K).relIndex (Gal K1) = n → SubfieldDescentAt 𝓕 A K1 h h' from
    fun K1 _ h h' hs => H _ K1 h h' hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K1 _ h h' hs hn
    by_cases e : K1 = D.K
    · subst e
      exact hb B D c 𝔊 φ0 𝓕 A hA h
    · have hgal : ∀ g ∈ Gal K1, ∀ x ∈ D.K, g x ∈ D.K := fun g hg =>
        A.gal g (gal_anti (le_sup_right.trans h) hg)
      obtain ⟨l, K2, nf, hl, h12, h2, hcyc, hs2, hlt⟩ := exists_step K1 D.K h' e hgal hs
      exact hst B D c 𝔊 φ0 𝓕 A hA K1 K2 h h12 h2 l hl hcyc hs2
        (ih _ (hn ▸ hlt) K2 (h.trans h12) h2 hs2 rfl)

end ArtinGaloisProofs.F13_join

theorem ArtinGalois.Fam.solubleDescent_holds : ArtinGalois.Fam.N_F13_1 := by
  unfold ArtinGalois.Fam.N_F13_1
  intro _ hb hst
  exact ArtinGaloisProofs.F13_join.main hb hst
