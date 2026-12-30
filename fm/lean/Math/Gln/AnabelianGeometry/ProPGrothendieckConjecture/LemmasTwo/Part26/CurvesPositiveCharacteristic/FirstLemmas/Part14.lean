import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)

theorem isGalois_intermediateField_of_le {K F : Type} [Field K] [Field F] [Algebra K F] {L L' : IntermediateField K F} (h : L ≤ L') [IsGalois L F] :
    IsGalois L' F := by
  let _ : Algebra L L' := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower L L' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact IsGalois.tower_top_of_isGalois L L' F

section
variable {p : ℕ} [Fact p.Prime] {k F E E' : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] [Field E'] [Algebra k E']
  {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {ρ : Qb p → k}
  {d : Derivation k E E} {r : F → E} {d' : Derivation k E' E'} {r' : F → E'}

theorem finiteDimensional_extendScalars_of_genus {n : ℕ} (g : IsFunctionFieldOfGenus (Qb p) L' n) (h : L ≤ L') [IsGalois L F] : FiniteDimensional L (extendScalars h) := by
  have fg : L'.FG := by
    obtain ⟨_, _, _, -⟩ := g
    have : Algebra.EssFiniteType (Qb p) (RatFunc (Qb p)) :=
      fg_top_iff.1 (RatFunc.adjoin_X (K := Qb p) ▸ fg_adjoin_of_finite (Set.finite_singleton _))
    exact essFiniteType_iff.1 (.comp (Qb p) (RatFunc (Qb p)) L')
  obtain ⟨S, hS⟩ := fg
  have e : extendScalars h = adjoin L (S : Set F) := by
    apply le_antisymm
    · have l : adjoin (Qb p) (S : Set F) ≤ (adjoin L (S : Set F)).restrictScalars (Qb p) :=
        adjoin_le_iff.2 (subset_adjoin L _)
      intro a ha
      have ha' : a ∈ L' := ha
      rw [← hS] at ha'
      exact l ha'
    · refine adjoin_le_iff.2 fun a ha => ?_
      show a ∈ L'
      rw [← hS]
      exact subset_adjoin (Qb p) _ ha
  rw [e]
  exact finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a

theorem rank_residue_le_finrank_extendScalars (na : IsNonarchimedean v) (h' : IsResidueFieldOf v D L' ρ d' r') (le : L ≤ L') [FiniteDimensional L (extendScalars le)]
    (ψ : E →ₐ[k] E') (hψ : ∀ a ∈ L, v a ≤ 1 → ψ (r a) = r' a) :
    Module.rank ψ.fieldRange E' ≤ (Module.finrank L (extendScalars le) : ℕ) := by
  refine rank_le fun s hs => ?_
  choose! a a1 a2 a3 using h'.2.2
  have li : LinearIndependent L (fun z : s => a z.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨i1, hi1⟩ := hne
    obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (c i : F)) ⟨i1, Finset.mem_univ _⟩
    have c0 : (c i0 : F) ≠ 0 := by
      intro e
      have h1 := hmax i1 (Finset.mem_univ _)
      simp only [e, map_zero] at h1
      exact hi1 (Subtype.ext (v.eq_zero.1 (le_antisymm h1 (v.nonneg _))))
    have bL : ∀ i, (c i : F) / (c i0 : F) ∈ L := fun i => div_mem (c i).2 (c i0).2
    have bv : ∀ i, v ((c i : F) / (c i0 : F)) ≤ 1 := fun i => by
      rw [map_div₀]; exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) (v.nonneg _)
    have sum0 : ∑ i : s, (c i : F) / (c i0 : F) * a i.1 = 0 := by
      have h1 : ∑ i : s, (c i : F) * a i.1 = 0 := hc
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, h1, zero_div]
    have sum1 : ∑ i : s, (⟨(c i : F) / (c i0 : F), le (bL i), bv i⟩ : absValueIntegerSubring v na L') * ⟨a i.1, a1 i.1, a2 i.1⟩ = 0 :=
      Subtype.ext (by push_cast; exact sum0)
    have sum2 := congrArg (absValueResidueHom na h') sum1
    simp only [map_sum, map_mul, map_zero, absValueResidueHom_apply, a3] at sum2
    have sum3 : ∑ i : s, (⟨ψ (r ((c i : F) / (c i0 : F))), ⟨_, rfl⟩⟩ : ψ.fieldRange) • i.1 = 0 := by
      rw [← sum2]
      exact Finset.sum_congr rfl fun i _ => by rw [← hψ _ (bL i) (bv i)]; rfl
    have z0 := congrArg Subtype.val (Fintype.linearIndependent_iff.1 hs _ sum3 i0)
    simp only [div_self c0] at z0
    rw [hψ 1 (one_mem _) (map_one v).le] at z0
    exact one_ne_zero ((map_one (absValueResidueHom na h')).symm.trans z0)
  have li2 : LinearIndependent L (fun z : s => (⟨a z.1, a1 z.1⟩ : extendScalars le)) :=
    LinearIndependent.of_comp (extendScalars le).val.toLinearMap li
  simpa using li2.fintype_card_le_finrank
end

theorem deckGroupsReduce_of_pointsAndForms (_rc : ReductionBasicStatement) (rp : ReductionPointsAndForms) : DeckGroupsReduce := by
  intro p _ F _ _ v D L hp na hv g x gn gal Dx gd k _ _ ρ Y d r K hρ hR hK L' T d' r' K' g' gn' gd' fe hR' hK'
  have le := fe.1
  have gal' : IsGalois L' F := isGalois_intermediateField_of_le le
  have fd := finiteDimensional_extendScalars_of_genus gn' le
  obtain ⟨-, rp2, -⟩ := rp p F v D L' hp na hv g' x gn' gal' Dx gd' k ρ T d' r' K' hρ hR' hK'
  obtain ⟨ψ, hψ⟩ := exists_algHom_residueField_induced na hv hρ hR hR' (RingHom.id F) (fun a ha => ⟨le ha, rfl⟩) (fun _ => rfl)
  simp only [RingHom.id_apply] at hψ
  have cs : ∀ (τ : F ≃ₐ[L] F) (c : Qb p), τ (algebraMap _ F c) = algebraMap _ F c :=
    fun τ c => τ.commutes ⟨_, L.algebraMap_mem c⟩
  have ex : ∀ σ : F ≃ₐ[L] F, ∃ δ : T.F ≃ₐ[k] T.F, ∀ a ∈ L', v a ≤ 1 → δ (r' a) = r' (σ a) := by
    intro σ
    obtain ⟨f, hf⟩ := exists_algHom_residueField_induced na hv hρ hR' hR' (σ : F →+* F) (fun a ha => (fe.2 σ).1 a ha) (cs σ)
    obtain ⟨f', hf'⟩ := exists_algHom_residueField_induced na hv hρ hR' hR' (σ.symm : F →+* F) (fun a ha => (fe.2 σ.symm).1 a ha) (cs σ.symm)
    replace hf : ∀ a ∈ L', v a ≤ 1 → f (r' a) = r' (σ a) := hf
    replace hf' : ∀ a ∈ L', v a ≤ 1 → f' (r' a) = r' (σ.symm a) := hf'
    refine ⟨AlgEquiv.ofAlgHom f f' ?_ ?_, hf⟩
    · refine AlgHom.ext fun z => ?_
      obtain ⟨a, a1, a2, rfl⟩ := hR'.2.2 z
      have b := (fe.2 σ.symm).1 a a1
      show f (f' (r' a)) = r' a
      rw [hf' a a1 a2, hf _ b.1 (b.2.le.trans a2)]
      exact congrArg r' (σ.apply_symm_apply a)
    · refine AlgHom.ext fun z => ?_
      obtain ⟨a, a1, a2, rfl⟩ := hR'.2.2 z
      have b := (fe.2 σ).1 a a1
      show f' (f (r' a)) = r' a
      rw [hf a a1 a2, hf' _ b.1 (b.2.le.trans a2)]
      exact congrArg r' (σ.symm_apply_apply a)
  choose γ0 hγ0 using ex
  have uniq : ∀ δ δ' : T.F ≃ₐ[k] T.F, (∀ a ∈ L', v a ≤ 1 → δ (r' a) = δ' (r' a)) → δ = δ' := fun δ δ' h =>
    AlgEquiv.ext fun z => by
      obtain ⟨a, a1, a2, rfl⟩ := hR'.2.2 z
      exact h a a1 a2
  let γ : (F ≃ₐ[L] F) →* (T.F ≃ₐ[k] T.F) := MonoidHom.mk' γ0 fun σ τ => uniq _ _ fun a a1 a2 => by
    have b := (fe.2 τ).1 a a1
    show γ0 (σ * τ) (r' a) = γ0 σ (γ0 τ (r' a))
    rw [hγ0 _ a a1 a2, hγ0 τ a a1 a2, hγ0 σ _ b.1 (b.2.le.trans a2)]
    rfl
  have hγ : ∀ σ, ∀ a ∈ L', v a ≤ 1 → γ σ (r' a) = r' (σ a) := fun σ a => hγ0 σ a
  have keep : ∀ (τ : F ≃ₐ[L] F) (V : Place k T.F), (∀ z, γ τ z ∈ V.1 ↔ z ∈ V.1) → ∀ a ∈ L', τ a = a := by
    intro τ V hV
    obtain ⟨W, pt, ov⟩ := rp2 V
    refine (fe.2 τ).2 W pt fun a ha => ?_
    have b := (fe.2 τ).1 a ha
    by_cases h1 : v a ≤ 1
    · rw [ov a ha h1, ov _ b.1 (b.2.le.trans h1), ← hγ τ a ha h1]
      exact hV _
    · exact ⟨fun m => absurd (b.2 ▸ pt.1 _ m) h1, fun m => absurd (pt.1 _ m) h1⟩
  have one_iff : ∀ σ, γ σ = 1 ↔ ∀ a ∈ L', σ a = a := by
    intro σ
    constructor
    · intro e
      obtain ⟨V⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_place (k := k) (F := T.F)
      exact keep σ V fun z => by rw [e]; rfl
    · intro h
      exact uniq _ _ fun a a1 a2 => by rw [hγ σ a a1 a2, h a a1]; rfl
  have fixψ : ∀ σ z, γ σ (ψ z) = ψ z := by
    intro σ z
    obtain ⟨a, a1, a2, rfl⟩ := hR.2.2 z
    rw [hψ a a1 a2, hγ σ a (le a1) a2]
    exact congrArg r' (σ.commutes ⟨a, a1⟩)
  have kerE : γ.ker = (extendScalars le).fixingSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, one_iff, IntermediateField.mem_fixingSubgroup_iff]
    rfl
  have n1 : Nat.card γ.range = Module.finrank L (extendScalars le) := by
    rw [← Subgroup.index_ker, kerE, ← finrank_eq_fixingSubgroup_index]
  have rk := rank_residue_le_finrank_extendScalars (r := r) na hR' le ψ hψ
  have fdP : FiniteDimensional ψ.fieldRange T.F := Module.rank_lt_aleph0_iff.1 (rk.trans_lt (Cardinal.natCast_lt_aleph0))
  have n2 : Module.finrank ψ.fieldRange T.F ≤ Module.finrank L (extendScalars le) := Module.finrank_le_of_rank_le rk
  let j2 : {δ : T.F ≃ₐ[k] T.F // ∀ a, δ (ψ a) = ψ a} → (T.F ≃ₐ[ψ.fieldRange] T.F) := fun δ =>
    AlgEquiv.ofRingEquiv (f := δ.1.toRingEquiv) fun z => by
      obtain ⟨w, hw⟩ := z.2
      show δ.1 z.1 = z.1
      rw [← hw]
      exact δ.2 w
  have j2i : Function.Injective j2 := fun δ δ' e => Subtype.ext (AlgEquiv.ext fun z => DFunLike.congr_fun e z)
  have finA : Finite {δ : T.F ≃ₐ[k] T.F // ∀ a, δ (ψ a) = ψ a} := Finite.of_injective j2 j2i
  have n3 : Nat.card {δ : T.F ≃ₐ[k] T.F // ∀ a, δ (ψ a) = ψ a} ≤ Module.finrank ψ.fieldRange T.F :=
    (Nat.card_le_card_of_injective j2 j2i).trans (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
  let j1 : γ.range → {δ : T.F ≃ₐ[k] T.F // ∀ a, δ (ψ a) = ψ a} := fun δ => ⟨δ.1, by
    obtain ⟨σ, e⟩ := δ.2
    rw [← e]
    exact fixψ σ⟩
  have j1i : Function.Injective j1 := fun δ δ' e => Subtype.ext (congrArg (fun w => w.1) e)
  have n4 : Nat.card γ.range ≤ Nat.card {δ : T.F ≃ₐ[k] T.F // ∀ a, δ (ψ a) = ψ a} := Nat.card_le_card_of_injective j1 j1i
  have bij := j1i.bijective_of_nat_card_le (by omega)
  refine ⟨ψ, γ, hψ, ⟨fun z => ?_, hK'⟩, le_antisymm n3 (by omega), fun δ => ⟨?_, fun h => ?_⟩, fun σ =>
    ⟨fun i V hV => ?_, one_iff σ, hγ σ⟩⟩
  · obtain ⟨a, a1, a2, rfl⟩ := hR.2.2 z
    have s := gd.1.2.2.2.2 a a1
    have s2 : v (D a) ≤ 1 := by
      have := s.2
      rw [Dx, map_one, mul_one] at this
      exact this.trans a2
    rw [hψ a a1 a2, (hR.1 a a1 a a1 a2 a2).2.2.2, hψ _ s.1 s2]
    exact (hR'.1 a (le a1) a (le a1) a2 a2).2.2.2
  · rintro ⟨σ, rfl⟩
    exact fixψ σ
  · obtain ⟨δ', e⟩ := bij.2 ⟨δ, h⟩
    have : δ'.1 = δ := congrArg (fun w => w.1) e
    exact this ▸ δ'.2
  · rw [← map_pow] at hV ⊢
    exact (one_iff _).2 (keep _ V hV)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
