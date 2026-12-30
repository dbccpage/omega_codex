import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.NaturalModel
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.Existence
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusWeightOperators
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open NumberField IsDedekindDomain
variable {B : Base} {D : Datum B} {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {W : LowestWeightDataChoice D (lamOf χ)}
  {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {εA : FiniteAdelicGL₁₁ D → f0.rangeˣ} {cc : ℕ}

def IsNebentypusCompatible (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ) : Prop :=
  ∃ s : ℤ, ∀ u ∈ LevelSubgroup D 0 cc, ((εA u : f0.range) : Ql B.p) * algebraicNebentypusPart χ u ^ s = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0)

lemma eps_congr (h : IsNebentypusCompatible χ f0 εA cc) {x y : FiniteAdelicGL₁₁ D} (hx : x ∈ LevelSubgroup D 0 cc) (hy : y ∈ LevelSubgroup D 0 cc)
    (ha : algebraicNebentypusPart χ x = algebraicNebentypusPart χ y) (hn : nebentypusInvUnit D c x = nebentypusInvUnit D c y) : εA x = εA y := by
  obtain ⟨s, hs⟩ := h
  have h1 := hs x hx
  rw [ha, hn, ← hs y hy] at h1
  refine Units.ext (Subtype.ext ?_)
  rcases eq_or_ne (algebraicNebentypusPart χ y ^ s) 0 with h0 | h0
  · exfalso
    have := hs y hy
    rw [h0, mul_zero] at this
    exact ((nebentypusInvUnit D c y).isUnit.map f0).ne_zero this.symm
  · exact mul_right_cancel₀ h0 h1

lemma algebraicWeight_congr (x y : FiniteAdelicGL₁₁ D)
    (h : ∀ (w' : RamanujanSelberg.Pl D.K) (k : ℕ), D.LiesAbovePlaceSet₂ D.P w' → lowerBlockDet D k (atW D w' x) = lowerBlockDet D k (atW D w' y)) :
    algebraicNebentypusPart χ x = algebraicNebentypusPart χ y := by
  unfold algebraicNebentypusPart
  exact finprod_congr fun i => finprod_congr fun hi => by rw [h _ _ hi]

lemma nebentypusInvUnit_congr (x y : FiniteAdelicGL₁₁ D)
    (h : ∀ (w' : RamanujanSelberg.Pl D.K) (k : ℕ), lowerBlockDet D k (atW D w' x) = lowerBlockDet D k (atW D w' y)) :
    nebentypusInvUnit D c x = nebentypusInvUnit D c y := by
  unfold nebentypusInvUnit normDetCharacter logLowerBlockDet
  simp only [h]

lemma rho_triv (h : IsNebentypusCompatible χ f0 εA cc) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) :
    ∀ u : LevelSubgroup D 0 cc, u.1 ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w → twistedLatticeRep W εA (Ql B.p) f0.range.subtype cc u = 1 := by
  intro u hu
  have hp : pPart D u.1 = pPart D 1 := ArtinGaloisProofs.DoubleCosetSumOperator.pPart_eq hw hu
  have hn : εA u.1 = εA 1 := by
    refine eps_congr h u.2 (one_mem _) (algebraicWeight_congr _ _ fun w' k hw' => ?_) ?_
    · have hne : w' ≠ w := fun e => ArtinGaloisProofs.DoubleCosetSumOperator.notP hw (e ▸ hw')
      rw [ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.1 hu w' hne, map_one]
    · simp only [nebentypusInvUnit, ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq hw hu, ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace hw hu]
  exact ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv _ _ _ _ hp (by simp only [hn]; rfl)

lemma exists_top (h : IsNebentypusCompatible χ f0 εA cc) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) (i : ℕ) :
    ∃ ψ, ArtinGalois.Fam.IsTop D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA (Ql B.p) f0.range.subtype cc) w i ψ := by
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D 0 cc) (ρ := twistedLatticeRep W εA (Ql B.p) f0.range.subtype cc)
      (Good := fun t => ∃ π, IsUnif π ∧ IsLocAt D w (Matrix.diagonal fun j => if j.val < i then π else 1) t)
      (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w) (rho_triv h hw) (fun t ⟨_, _, ht⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 ht.2)
      (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ =>
        ArtinGaloisProofs.DoubleCosetSumOperator.ratio_mem hw (fun π (j : Fin D.N) => if j.val < i then π else 1)
        (fun π π' h h' j => by
          by_cases hj : j.val < i
          · simp only [hj, if_true]; exact ⟨ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ratio h h'⟩
          · simp [hj])
        hπ hπ' ht ht')
  exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩

lemma comm_weightDiagonalAction (h : IsNebentypusCompatible χ f0 εA cc) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : π ≠ 0) (t : FiniteAdelicGL₁₁ D)
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) :
    ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA (Ql B.p) f0.range.subtype cc) t (weightDiagonalAction W (Ql B.p) w π) := by
  intro u hu v
  unfold weightDiagonalAction
  split_ifs with hp
  swap
  · simp
  have hd := ArtinGaloisProofs.UOperatorCommutation.blockDet_localComponent_conj_diagonal hπ ht (u : FiniteAdelicGL₁₁ D)
  have hε : εA (t * u * t⁻¹) = εA u :=
    eps_congr h hu u.2 (algebraicWeight_congr _ _ fun w' k _ => hd w' k) (nebentypusInvUnit_congr _ _ hd)
  have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
    ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht⟩)
      (ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht)
  exact ArtinGaloisProofs.TwistedOperatorsExist.tw_comm _ _ (fun u : LevelSubgroup D 0 cc => pPart D u.1)
    (fun u => Units.map f0.range.subtype.toMonoidHom (εA u)) u ⟨_, hu⟩ _ _ (congrArg _ hε)
    (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact ArtinGaloisProofs.UOperatorCommutation.pPart_conj _ _) v

lemma exists_isUpOperator_twistedLatticeRep (h : IsNebentypusCompatible χ f0 εA cc) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif π) :
    ∃ ψ, IsUpOperator D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA (Ql B.p) f0.range.subtype cc) w π (weightDiagonalAction W (Ql B.p) w π) ψ := by
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t
  · refine ⟨ArtinGaloisProofs.UOperatorCommutation.doubleCosetOperatorBy D _ _ ht.choose (weightDiagonalAction W (Ql B.p) w π), hπ, fun t ht' => ?_⟩
    have e : t = ht.choose := ArtinGaloisProofs.UOperatorCommutation.locAt_unique ht' ht.choose_spec
    rw [e]
    exact ArtinGaloisProofs.UOperatorCommutation.isDoubleCosetOperatorOnReps_dop (comm_weightDiagonalAction h w π (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ) _ ht.choose_spec)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

end ArtinGaloisProofs.NebentypusWeightOperators

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.heckeOpsExistOverPadicClosure_holds : ArtinGalois.Fam.HeckeOpsExistOverPadicClosure := by
  unfold ArtinGalois.Fam.HeckeOpsExistOverPadicClosure
  intro _ _ _ _ B D c W0 C _ _ χ f0 _ _ _ _ _ I _ _ _ W ε εA cc U Uw hd πU hπ
  obtain ⟨_, _, _, _, hA, s, _, hs⟩ := hd
  have h : ArtinGaloisProofs.NebentypusWeightOperators.IsNebentypusCompatible χ f0 εA cc := ⟨s, fun u hu => by rw [hA u]; exact hs u hu⟩
  exact ⟨fun w i => (ArtinGaloisProofs.NebentypusWeightOperators.exists_top h w.2 (i.val + 1)).choose,
    fun w => (ArtinGaloisProofs.NebentypusWeightOperators.exists_isUpOperator_twistedLatticeRep h w.1 (πU w) (hπ w)).choose,
    fun w i => (ArtinGaloisProofs.NebentypusWeightOperators.exists_top h w.2 (i.val + 1)).choose_spec,
    fun w => (ArtinGaloisProofs.NebentypusWeightOperators.exists_isUpOperator_twistedLatticeRep h w.1 (πU w) (hπ w)).choose_spec⟩
