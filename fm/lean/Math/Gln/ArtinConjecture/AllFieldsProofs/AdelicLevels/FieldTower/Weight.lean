import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TowerWeightPlaces
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount.Count
open scoped Classical

theorem root_mem {p : ℕ} [Fact p.Prime] (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k]
    (hg : IsGround C k) : C.B.root ∈ k := by
  have h : C.B.root ∈ IntermediateField.fixedField k.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨g, rfl⟩ := ArtinSoluble.toAbsGaloisRat_surjective (p := p) σ
    have h0 : toAbsoluteGalois p g ∈ C.B.F₀.fixingSubgroup := (hg.le g hσ).2.1
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h0 _ (IntermediateField.mem_adjoin_simple_self ℚ C.B.root)
  rwa [InfiniteGalois.fixedField_fixingSubgroup] at h

theorem g_root {p : ℕ} [Fact p.Prime] (C : Const p) (g : 𝔾 p) :
    toAbsoluteGalois p g C.B.root = C.B.root ∨ toAbsoluteGalois p g C.B.root = -C.B.root := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, C.B.root_sq, map_neg, map_natCast]

theorem fix_iff {p : ℕ} [Fact p.Prime] (C : Const p) (g : 𝔾 p) (γ : PadicAbsoluteGaloisGroup₂ p) :
    γ (C.B.j (toAbsoluteGalois p g C.B.root)) = C.B.j (toAbsoluteGalois p g C.B.root) ↔ γ (C.B.j C.B.root) = C.B.j C.B.root := by
  rcases g_root C g with h | h <;> simp [h]

variable {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ) {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem mem_conjPlace_iff_complexConj_mem (v : RamanujanSelberg.Pl k) (x : 𝓞 k) :
    x ∈ (UnitaryLift.cP v).asIdeal ↔ IsCMField.ringOfIntegersComplexConj k x ∈ v.asIdeal := Iff.rfl

theorem isConjugatePlace_cP (v : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace v (UnitaryLift.cP v) := by
  intro x y h
  rw [mem_conjPlace_iff_complexConj_mem]
  have : IsCMField.ringOfIntegersComplexConj k y = x := by
    apply RingOfIntegers.ext
    simp [h]
  rw [this]

theorem conjPl_eq {v v' : RamanujanSelberg.Pl k} (h : UnitaryTraceFormula.IsConjugatePlace v v') : v' = UnitaryLift.cP v := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  rw [mem_conjPlace_iff_complexConj_mem]
  exact (h (IsCMField.ringOfIntegersComplexConj k y) y (by simp)).symm

theorem conjPlace_conjPlace₈ (v : RamanujanSelberg.Pl k) : UnitaryLift.cP (UnitaryLift.cP v) = v := by
  refine (conjPl_eq (v := UnitaryLift.cP v) (v' := v) ?_).symm
  intro x y h
  rw [mem_conjPlace_iff_complexConj_mem]
  have : IsCMField.ringOfIntegersComplexConj k x = y := by
    apply RingOfIntegers.ext
    simp [h]
  rw [this]

theorem overPl_unique {v v' : RamanujanSelberg.Pl k} {τ : k →+* ℂ} (h : EmbeddingLiesOver ι v τ) (h' : EmbeddingLiesOver ι v' τ) : v = v' := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [h x, h' x]

theorem overPl_conj {v : RamanujanSelberg.Pl k} {τ : k →+* ℂ} (h : EmbeddingLiesOver ι v τ) :
    EmbeddingLiesOver ι (UnitaryLift.cP v) (ComplexEmbedding.conjugate τ) := by
  intro x
  rw [mem_conjPlace_iff_complexConj_mem, h]
  simp [ComplexEmbedding.conjugate_coe_eq, IsCMField.complexEmbedding_complexConj]

theorem conj_conj (τ : k →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ :=
  RingHom.ext fun x => Complex.conj_conj _

def Shift (C : Const p) (g : 𝔾 p) (v : RamanujanSelberg.Pl k) (r : k) (τ : k →+* ℂ) : Prop :=
  EmbeddingLiesOver ι v τ ∧ ι.symm (τ r) = C.B.j (toAbsoluteGalois p g (r : Qb))

def wt (b κ w : ℕ) (δ : (k →+* ℂ) → Prop) (τ : k →+* ℂ) (j : Fin (2 * b + 1)) : ℤ :=
  ((κ : ℤ) - 1) * ((b : ℤ) - j.val) - (if j.val = 2 * b ∧ δ τ then (w : ℤ) else 0) +
    (if j.val = 0 ∧ δ (ComplexEmbedding.conjugate τ) then (w : ℤ) else 0)

variable (b κ w : ℕ) (δ : (k →+* ℂ) → Prop)

theorem weight_conjugate (τ : k →+* ℂ) (j : Fin (2 * b + 1)) :
    wt b κ w δ (ComplexEmbedding.conjugate τ) j = -wt b κ w δ τ j.rev := by
  have hj := j.isLt
  have h1 : (j.rev.val = 2 * b) ↔ j.val = 0 := by rw [Fin.val_rev]; omega
  have h2 : (j.rev.val = 0) ↔ j.val = 2 * b := by rw [Fin.val_rev]; omega
  have h3 : ((b : ℤ) - (j.rev.val : ℕ)) = -((b : ℤ) - j.val) := by rw [Fin.val_rev]; omega
  unfold wt
  rw [conj_conj, h3]
  simp only [h1, h2]
  ring

theorem wt_gap (hκ : 0 < κ) (τ : k →+* ℂ) {i j : Fin (2 * b + 1)} (h : i < j) :
    wt b κ w δ τ j + ((κ : ℤ) - 1) ≤ wt b κ w δ τ i := by
  have hij : i.val < j.val := h
  have hi := i.isLt
  have hj := j.isLt
  have h0 : ¬ (j.val = 0 ∧ δ (ComplexEmbedding.conjugate τ)) := fun h => by omega
  have h2 : ¬ (i.val = 2 * b ∧ δ τ) := fun h => by omega
  have hm : ((κ : ℤ) - 1) * 1 ≤ ((κ : ℤ) - 1) * ((j.val : ℤ) - i.val) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  unfold wt
  rw [if_neg h0, if_neg h2]
  split_ifs <;> linarith

theorem wt_good (hκ : 0 < κ) : UnitaryBaseChange.ClozelConjugateForm.IsDominantConjugateSelfDualWeight (E := k) (wt b κ w δ) := by
  refine ⟨fun τ i j hij => ?_, fun τ j => weight_conjugate b κ w δ τ j⟩
  rcases hij.lt_or_eq with h | rfl
  · linarith [wt_gap b κ w δ hκ τ h, (by omega : (0 : ℤ) ≤ (κ : ℤ) - 1)]
  · exact le_rfl

def towerWeight₂ (a : (k →+* ℂ) → Fin (2 * b + 1) → ℤ) (τ : k →+* ℂ) : Multiset ℤ :=
  Finset.univ.val.map fun j : Fin (2 * b + 1) => -(a τ j + ((b : ℤ) - j.val))

theorem shiftedWeights_conjugate (τ : k →+* ℂ) :
    towerWeight₂ b (wt b κ w δ) (ComplexEmbedding.conjugate τ) = (towerWeight₂ b (wt b κ w δ) τ).map Neg.neg := by
  unfold towerWeight₂
  rw [Multiset.map_map]
  have h : (Finset.univ : Finset (Fin (2 * b + 1))).val.map Fin.rev = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
  conv_rhs => rw [← h, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have hj := j.isLt
  have h3 : ((b : ℤ) - (j.rev.val : ℕ)) = -((b : ℤ) - j.val) := by rw [Fin.val_rev]; omega
  simp only [Function.comp_apply, weight_conjugate, h3]
  ring

theorem shiftedWeights_gap (hκ : 0 < κ) (τ : k →+* ℂ) :
    ∀ x ∈ towerWeight₂ b (wt b κ w δ) τ, ∀ y ∈ towerWeight₂ b (wt b κ w δ) τ, x ≠ y → (κ : ℤ) ≤ |x - y| := by
  intro x hx y hy hne
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
  rcases lt_trichotomy i j with h | h | h
  · have h1 := wt_gap b κ w δ hκ τ h
    have h2 : (i.val : ℤ) < j.val := by exact_mod_cast h
    exact le_abs.2 (Or.inr (by linarith))
  · exact absurd (by rw [h]) hne
  · have h1 := wt_gap b κ w δ hκ τ h
    have h2 : (j.val : ℤ) < i.val := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

theorem injective_neg_weight_add_shift (hκ : 0 < κ) (τ : k →+* ℂ) :
    Function.Injective fun j : Fin (2 * b + 1) => -(wt b κ w δ τ j + ((b : ℤ) - j.val)) := by
  intro i j hij
  simp only [neg_inj] at hij
  rcases lt_trichotomy i j with h | h | h
  · have h1 := wt_gap b κ w δ hκ τ h
    have h2 : (i.val : ℤ) < j.val := by exact_mod_cast h
    omega
  · exact h
  · have h1 := wt_gap b κ w δ hκ τ h
    have h2 : (j.val : ℤ) < i.val := by exact_mod_cast h
    omega

theorem shiftedWeights_nodup (hκ : 0 < κ) (τ : k →+* ℂ) : (towerWeight₂ b (wt b κ w δ) τ).Nodup :=
  Multiset.Nodup.map (injective_neg_weight_add_shift b κ w δ hκ τ) Finset.univ.nodup

theorem shiftedWeights_eq_stepWeights (τ : k →+* ℂ) (h : ¬ δ τ) (hc : ¬ δ (ComplexEmbedding.conjugate τ)) :
    towerWeight₂ b (wt b κ w δ) τ = ArtinGalois.Data.stepWeights b κ := by
  have e : (Finset.univ : Finset (Fin (2 * b + 1))).val.map (fun j : Fin (2 * b + 1) => (j.val : ℤ) - b) =
      (Finset.Icc (-(b : ℤ)) b).val := by
    apply (Multiset.Nodup.ext (Multiset.Nodup.map ?_ Finset.univ.nodup) (Finset.nodup _)).2
    · intro a
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        have := j.isLt
        omega
      · intro ha
        exact ⟨⟨(a + b).toNat, by omega⟩, by simp; omega⟩
    · intro i j hij
      apply Fin.ext
      simp only at hij
      omega
  unfold towerWeight₂ ArtinGalois.Data.stepWeights
  rw [← e, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, wt, h, hc, and_false, if_false]
  ring

theorem shiftedWeights_eq_local_weights (C : Const p) (γ : PadicAbsoluteGaloisGroup₂ p) (δ : (k →+* ℂ) → Prop) (τ : k →+* ℂ)
    (hc : ¬ δ (ComplexEmbedding.conjugate τ)) (h : δ τ ↔ γ (C.B.j C.B.root) = C.B.j C.B.root) :
    towerWeight₂ C.b (wt C.b C.κ w δ) τ = localEmbeddingWeights C w γ := by
  unfold towerWeight₂ localEmbeddingWeights
  have hr : (Finset.univ : Finset (Fin (2 * C.b + 1))).val.map Fin.rev = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
  conv_lhs => rw [← hr, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have hj := j.isLt
  have h3 : ((C.b : ℤ) - (j.rev.val : ℕ)) = -((C.b : ℤ) - j.val) := by rw [Fin.val_rev]; omega
  have h1 : j.rev.val = 2 * C.b ↔ j = 0 := by rw [Fin.val_rev, Fin.ext_iff, Fin.val_zero]; omega
  simp only [Function.comp_apply, wt, hodge, Const.h, h3, h1, hc, and_false, if_false, h]
  split_ifs <;> ring

theorem wt_cong {p' : ℤ} (hκ : p' ∣ (κ : ℤ)) (hw : p' ∣ (w : ℤ)) (τ : k →+* ℂ) (j : Fin (2 * b + 1)) :
    p' ∣ wt b κ w δ τ j + ((b : ℤ) - j.val) := by
  have e : wt b κ w δ τ j + ((b : ℤ) - j.val) = (κ : ℤ) * ((b : ℤ) - j.val)
      - (if j.val = 2 * b ∧ δ τ then (w : ℤ) else 0)
      + (if j.val = 0 ∧ δ (ComplexEmbedding.conjugate τ) then (w : ℤ) else 0) := by
    unfold wt; ring
  rw [e]
  refine dvd_add (dvd_sub (hκ.mul_right _) ?_) ?_ <;> split_ifs <;> simp [hw]

theorem gap_bdd {l : (k →+* ℂ) → Multiset ℤ} {τ : k →+* ℂ} {x y : ℤ} (hx : x ∈ l τ) (hy : y ∈ l τ) (hne : x ≠ y) :
    BddAbove {g | ArtinGalois.FieldTowers.GapGe l g} :=
  ⟨(|x - y|).toNat, fun g hg => by have := hg τ x hx y hy hne; omega⟩

section
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra
open scoped UnitaryBaseChange

theorem ex_l {a : UnitaryBaseChange.EmbeddingWeights k b} (h : UnitaryBaseChange.ClozelConjugateForm.IsDominantConjugateSelfDualWeight (E := k) a) : ∃ l : UnitaryBaseChange.AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k b), l.a = a :=
  UnitaryBaseChange.ClozelConjugateForm.exists_algebraicWeight_of_goodW (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k b) h
end

end ArtinAllFieldsProofs.TowerWeightPlaces
