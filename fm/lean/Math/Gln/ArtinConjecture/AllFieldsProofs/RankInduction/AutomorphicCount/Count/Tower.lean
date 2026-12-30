import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.FieldTower.Weight
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem towerY_holds : TowerY := by
  classical
  intro p _ C k _ _ w ι P hg _ _ hw hP
  have hr := ArtinAllFieldsProofs.TowerWeightPlaces.root_mem C k hg
  let r : k := ⟨C.B.root, hr⟩
  let δ : (k →+* ℂ) → Prop := ArtinAllFieldsProofs.TowerWeightPlaces.Shift ι C P.g₁ P.w₁ r
  have hκ : 0 < C.κ := C.κ_pos
  obtain ⟨l, hl⟩ := ArtinAllFieldsProofs.TowerWeightPlaces.ex_l (k := k) C.b (a := ArtinAllFieldsProofs.TowerWeightPlaces.wt C.b C.κ w δ)
    (ArtinAllFieldsProofs.TowerWeightPlaces.wt_good C.b C.κ w δ hκ)
  have hne : UnitaryLift.cP P.w₁ ≠ P.w₁ := (hP.pw P.w₁ hP.pw₁).1
  have huniq : ∀ v, IsPlaceInducedBy C k P.g₁ v → v = P.w₁ := by
    intro v hv
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext x
    exact (hv x).trans (hP.w₁ x).symm
  have hcc : ∀ τ, δ (NumberField.ComplexEmbedding.conjugate τ) → EmbeddingLiesOver ι (UnitaryLift.cP P.w₁) τ := by
    intro τ h
    simpa [ArtinAllFieldsProofs.TowerWeightPlaces.conj_conj] using ArtinAllFieldsProofs.TowerWeightPlaces.overPl_conj ι h.1
  have hκ2 : 2 ≤ C.κ := by
    have h1 := Nat.le_of_dvd hκ C.dvd_κ
    have h2 : 49 ≤ p ^ 2 := by nlinarith [C.B.seven_le]
    omega
  let L : (k →+* ℂ) → Multiset ℤ := ArtinAllFieldsProofs.TowerWeightPlaces.towerWeight₂ C.b (ArtinAllFieldsProofs.TowerWeightPlaces.wt C.b C.κ w δ)
  have hSd : ∀ v ∈ ({P.w₁, UnitaryLift.cP P.w₁} : Finset (RamanujanSelberg.Pl k)), ArtinGalois.FieldTowers.IsSplitPlace k v ∧
      ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → v' ∈ ({P.w₁, UnitaryLift.cP P.w₁} : Finset (RamanujanSelberg.Pl k)) := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨fun v' h => ArtinAllFieldsProofs.TowerWeightPlaces.conjPl_eq h ▸ hne, fun v' h => by simp [ArtinAllFieldsProofs.TowerWeightPlaces.conjPl_eq h]⟩
    · rw [Finset.mem_singleton] at hv
      subst hv
      refine ⟨fun v' h => ?_, fun v' h => ?_⟩
      · rw [ArtinAllFieldsProofs.TowerWeightPlaces.conjPl_eq h, ArtinAllFieldsProofs.TowerWeightPlaces.conjPlace_conjPlace₈]; exact hne.symm
      · rw [ArtinAllFieldsProofs.TowerWeightPlaces.conjPl_eq h, ArtinAllFieldsProofs.TowerWeightPlaces.conjPlace_conjPlace₈]; simp
  let Tw : ArtinGalois.FieldTowers.Tower2 k :=
    { N := C.N
      odd := ⟨C.b, rfl⟩
      l := L
      card := fun τ => by simp [L, ArtinAllFieldsProofs.TowerWeightPlaces.towerWeight₂]
      nodup := fun τ => ArtinAllFieldsProofs.TowerWeightPlaces.shiftedWeights_nodup C.b C.κ w δ hκ τ
      conj := fun τ => ArtinAllFieldsProofs.TowerWeightPlaces.shiftedWeights_conjugate C.b C.κ w δ τ
      Sd := {P.w₁, UnitaryLift.cP P.w₁}
      Sf := ∅
      e₀ := C.N
      ne := Finset.insert_nonempty _ _
      disj := Finset.disjoint_empty_right _
      splitD := hSd
      splitF := by simp
      prime := C.prime
      gap2 := fun τ x hx y hy h => le_trans (by exact_mod_cast hκ2) (ArtinAllFieldsProofs.TowerWeightPlaces.shiftedWeights_gap C.b C.κ w δ hκ τ x hx y hy h)
      e0 := le_rfl }
  refine ⟨⟨l, Tw⟩, ⟨?_, rfl, fun τ => ?_, fun τ j => ?_, fun τ j hτ => ?_⟩⟩
  · refine ⟨rfl, ?_, hP.g₁, rfl, fun v => ?_, fun τ hτ => ?_, fun τ v γ hv hτ hγ => ?_⟩
    · obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
      have hb := C.two_le
      have hbd : BddAbove {g | ArtinGalois.FieldTowers.GapGe L g} := by
        refine ArtinAllFieldsProofs.TowerWeightPlaces.gap_bdd (τ := τ) (Multiset.mem_map_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * C.b + 1))))
          (Multiset.mem_map_of_mem _ (Finset.mem_univ (⟨1, by omega⟩ : Fin (2 * C.b + 1)))) ?_
        intro h
        simpa using ArtinAllFieldsProofs.TowerWeightPlaces.injective_neg_weight_add_shift C.b C.κ w δ hκ τ h
      have := le_csSup hbd (fun τ => ArtinAllFieldsProofs.TowerWeightPlaces.shiftedWeights_gap C.b C.κ w δ hκ τ : ArtinGalois.FieldTowers.GapGe L C.κ)
      exact le_trans this (Nat.le_succ _)
    · show v ∈ ({P.w₁, UnitaryLift.cP P.w₁} : Finset (RamanujanSelberg.Pl k)) ↔ _
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl hP.w₁
        · exact Or.inr ⟨_, hP.w₁, ArtinAllFieldsProofs.TowerWeightPlaces.isConjugatePlace_cP _⟩
      · rintro (h | ⟨v', h, h'⟩)
        · exact Or.inl (huniq v h)
        · exact Or.inr (huniq v' h ▸ ArtinAllFieldsProofs.TowerWeightPlaces.conjPl_eq h')
    · exact ArtinAllFieldsProofs.TowerWeightPlaces.shiftedWeights_eq_stepWeights C.b C.κ w δ τ (fun h => hτ _ (Finset.mem_insert_self _ _) h.1)
        (fun h => hτ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hcc τ h))
    · obtain rfl := huniq v hv
      refine ArtinAllFieldsProofs.TowerWeightPlaces.shiftedWeights_eq_local_weights w C γ δ τ (fun h => hne (ArtinAllFieldsProofs.TowerWeightPlaces.overPl_unique ι (hcc τ h) hτ)) ?_
      rw [← ArtinAllFieldsProofs.TowerWeightPlaces.fix_iff C P.g₁ γ]
      constructor
      · intro h; exact (hγ r).symm.trans h.2
      · intro h; exact ⟨hτ, (hγ r).trans h⟩
  · show L τ = _
    rw [hl]
    rfl
  · rw [hl]
    refine ArtinAllFieldsProofs.TowerWeightPlaces.wt_cong C.b C.κ w δ ?_ ?_ τ j
    all_goals
      have hp : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      have e : ((p : ℤ) ^ 2 - 1) = ((p ^ 2 - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hp]; ring
      rw [e, Int.natCast_dvd_natCast]
      first
        | exact (dvd_mul_left _ _).trans C.dvd_κ
        | exact (dvd_mul_left _ _).trans hw
  · obtain ⟨v, hv, hvτ⟩ := hτ
    have h1 : ¬ δ τ := fun h => hP.w₁W.1 (ArtinAllFieldsProofs.TowerWeightPlaces.overPl_unique ι h.1 hvτ ▸ hv)
    have h2 : ¬ δ (NumberField.ComplexEmbedding.conjugate τ) := fun h =>
      hP.w₁W.2 (ArtinAllFieldsProofs.TowerWeightPlaces.overPl_unique ι (hcc τ h) hvτ ▸ hv)
    rw [hl]
    simp [ArtinAllFieldsProofs.TowerWeightPlaces.wt, h1, h2]

end ArtinAllFieldsProofs.EligibleFormCount.Count
