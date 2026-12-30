import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Defs
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.PerfModel
open CategoryTheory

theorem split_of_rankAt {R : Type} [CommRing R] {P : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ}
    (h : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id R) (𝟙 P) j 0) (i k : ℤ) (hi : i + 1 = j) (hk : j + 1 = k) :
    ∃ (a : P.X j ⟶ P.X i) (b : P.X k ⟶ P.X j), a ≫ P.d i j + P.d j k ≫ b = 𝟙 (P.X j) := by
  obtain rfl : i = j - 1 := by omega
  subst hk
  obtain ⟨c, hc, a, b, s, t, e⟩ := h
  obtain ⟨v, hv⟩ : ∃ v : R, v * c = 1 := IsUnit.exists_left_inv hc
  have st : s ≫ t = 0 := by
    ext y
    have : s.hom y = 0 := funext fun q => Fin.elim0 q
    change t.hom (s.hom y) = 0
    rw [this, map_zero]
  have kb : RingHom.ker (RingHom.id R) = ⊥ := by
    ext y
    simp
  simp only [kb, Submodule.bot_smul, Submodule.mem_bot, st, sub_zero, HomologicalComplex.id_f, sub_sub, sub_eq_zero] at e
  refine ⟨v • a, v • b, ?_⟩
  rw [Linear.smul_comp, Linear.comp_smul, ← smul_add, ← e, smul_smul, hv, one_smul]

theorem truncate {R : Type} [CommRing R] (P : ArtinAllFields.OperatorCalculus.Cx R) (m : ℤ)
    (h : ∀ i < m, ArtinAllFields.OperatorCalculus.RankAt (RingHom.id R) (𝟙 P) i 0) :
    ∃ (Q : ArtinAllFields.OperatorCalculus.Cx R) (ι : Q ⟶ P) (π : P ⟶ Q), ι ≫ π = 𝟙 Q ∧ ArtinAllFields.OperatorCalculus.Htpy (π ≫ ι) (𝟙 P) ∧
      ∀ i < m, Subsingleton (Q.X i) := by
  have ex : ∀ j k : ℤ, j + 1 = k → ∃ b : P.X k ⟶ P.X j,
      (j < m → ∀ i, i + 1 = j → ∃ a : P.X j ⟶ P.X i, a ≫ P.d i j + P.d j k ≫ b = 𝟙 (P.X j)) ∧ (¬ j < m → b = 0) := by
    intro j k hjk
    by_cases hj : j < m
    · obtain ⟨a, b, e⟩ := split_of_rankAt (h j hj) (j - 1) k (by omega) hjk
      refine ⟨b, fun _ i hi => ?_, fun n => absurd hj n⟩
      obtain rfl : i = j - 1 := by omega
      exact ⟨a, e⟩
    · exact ⟨0, fun n => absurd n hj, fun _ => rfl⟩
  choose B hB hB0 using ex
  let hom : ∀ i j, (ComplexShape.up ℤ).Rel j i → (P.X i ⟶ P.X j) := fun i j r =>
    (𝟙 (P.X i) - P.d i (i + 1) ≫ B i (i + 1) rfl) ≫ B j i r
  let N : P ⟶ P := Homotopy.nullHomotopicMap' hom
  have dBd : ∀ i j (r : i + 1 = j), P.d i j ≫ B i j r ≫ P.d i j = if i < m then P.d i j else 0 := by
    intro i j r
    split_ifs with hi
    · obtain ⟨a, e⟩ := hB i j r hi (i - 1) (by omega)
      have := congrArg (fun f => f ≫ P.d i j) e
      simpa using this
    · simp [hB0 i j r hi]
  have Nf : ∀ i j (r : i + 1 = j),
      N.f j = P.d j (j + 1) ≫ B j (j + 1) rfl + (𝟙 (P.X j) - P.d j (j + 1) ≫ B j (j + 1) rfl) ≫ B i j r ≫ P.d i j := by
    intro i j r
    refine (Homotopy.nullHomotopicMap'_f (k₂ := i) (k₁ := j) (k₀ := j + 1) r rfl hom).trans ?_
    simp [hom]
  have low : ∀ j < m, N.f j = 𝟙 (P.X j) := by
    intro j hj
    obtain ⟨a, e⟩ := hB j (j + 1) rfl hj (j - 1) (by omega)
    have e' : 𝟙 (P.X j) - P.d j (j + 1) ≫ B j (j + 1) rfl = a ≫ P.d (j - 1) j := sub_eq_iff_eq_add.2 e.symm
    rw [Nf (j - 1) j (by omega), e', Category.assoc, dBd, if_pos (by omega), add_comm, e]
  have idem : ∀ j, N.f j ≫ N.f j = N.f j := by
    intro j
    by_cases hj : j < m
    · simp [low j hj]
    · rw [Nf (j - 1) j (by omega), hB0 j (j + 1) rfl hj]
      simp only [Limits.comp_zero, zero_add, sub_zero, Category.id_comp, Category.assoc]
      rw [dBd]
      split_ifs with hi
      · rfl
      · simp [hB0 _ _ _ hi]
  let p : P ⟶ P := 𝟙 P - N
  have pp : p ≫ p = p := by
    ext1 j
    simp [p, idem j]
  obtain ⟨Q, ι, π, e₁, e₂⟩ := IsIdempotentComplete.idempotents_split P p pp
  refine ⟨Q, ι, π, e₁, ⟨?_⟩, fun j hj => ?_⟩
  · rw [e₂]
    exact (Homotopy.equivSubZero.symm ((Homotopy.ofEq (show 𝟙 P - p = N by simp [p])).trans (Homotopy.nullHomotopy' hom))).symm
  · have z : p.f j = 0 := by simp [p, low j hj]
    have : Limits.IsZero (Q.X j) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      have c : 𝟙 (Q.X j) = ι.f j ≫ (π ≫ ι).f j ≫ π.f j := by
        have q : ι.f j ≫ π.f j = 𝟙 (Q.X j) := by rw [← HomologicalComplex.comp_f, e₁, HomologicalComplex.id_f]
        rw [HomologicalComplex.comp_f, Category.assoc, q, Category.comp_id, q]
      rw [c, e₂, z, Limits.zero_comp, Limits.comp_zero]
    exact ModuleCat.subsingleton_of_isZero this

theorem finFree_retract {R : Type} [CommRing R] {P Q : ArtinAllFields.OperatorCalculus.Cx R} (ι : Q ⟶ P) (π : P ⟶ Q) (e : ι ≫ π = 𝟙 Q)
    (ff : ∀ i, Module.Free R (P.X i) ∧ Module.Finite R (P.X i)) (m b : ℤ)
    (lo : ∀ i < m, Subsingleton (Q.X i)) (hi : ∀ i > b, Subsingleton (P.X i)) : FinFree Q := by
  have e' (i : ℤ) (y : Q.X i) : (π.f i).hom ((ι.f i).hom y) = y :=
    congrArg (fun f : Q ⟶ Q => (f.f i).hom y) e
  refine ⟨fun i => ?_, fun i => ?_, m, b, fun i h => ?_⟩
  · have := (ff i).1
    exact Module.Projective.of_split (ι.f i).hom (π.f i).hom (LinearMap.ext (e' i))
  · have := (ff i).2
    exact Module.Finite.of_surjective (π.f i).hom fun y => ⟨_, e' i y⟩
  · rcases h with h | h
    · exact lo i h
    · have := hi i h
      exact Function.Injective.subsingleton (f := (ι.f i).hom) (Function.LeftInverse.injective (e' i))

end ArtinAllFieldsProofs.InducedTowerSupport.PerfModel
