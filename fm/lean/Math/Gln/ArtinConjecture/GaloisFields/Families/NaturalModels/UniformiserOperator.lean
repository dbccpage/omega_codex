import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.TwistNebentypus
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p}
  (χ : Arith D) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ)
  (hε : ∀ u, ((εA u : f0.range) : Ql B.p) = (ε u : Ql B.p))
  (hs : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ u ∈ LevelSubgroup D 0 cc, (ε u : Ql B.p) * ArtinGalois.Fam.algebraicNebentypusPart χ u ^ s = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0))
  {R : Type} [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)

include hε hs in
theorem rho_triv {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) :
    ∀ u : LevelSubgroup D 0 cc, u.1 ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w → twistedLatticeRep W εA R φR cc u = 1 := by
  intro u hu
  have hp : pPart D u.1 = pPart D 1 := ArtinGaloisProofs.DoubleCosetSumOperator.pPart_eq hw hu
  have hPw : ∀ w', D.LiesAbovePlaceSet₂ D.P w' → w' ≠ w := fun w' ⟨v, hv, h⟩ e => hw (e ▸ ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), h⟩)
  have hat : ∀ w', D.LiesAbovePlaceSet₂ D.P w' → atW D w' u.1 = atW D w' 1 := fun w' h' => by
    rw [ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.1 hu w' (hPw w' h'), map_one]
  have he : εA u.1 = εA 1 := twist_eq_of_algebraicPart_eq_of_nebentypus_eq f0 χ ε εA cc hε hs u.2 (LevelSubgroup D 0 cc).one_mem
    (algebraicPart_eq_of_det_eq χ fun w' h' => by rw [hat w' h'])
    (nebentypusInvUnit_congr (ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq hw hu) (ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace hw hu))
  unfold twistedLatticeRep twistedWeightModuleRep
  exact ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv _ _ _ _ hp (congrArg (fun x => Units.map φR.toMonoidHom x) he)

include hε hs in
theorem exT (w : PlaceOutsideLevel D 0) (i : Fin D.N) :
    ∃ ψ, IsTop D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) w.1 (i.val + 1) ψ := by
  have hw := w.2
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D 0 cc) (ρ := twistedLatticeRep W εA R φR cc)
    (Good := fun t => ∃ π, IsUnif π ∧
      IsLocAt D w.1 (Matrix.diagonal fun j => if j.val < i.val + 1 then π else 1) t)
    (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w.1) (rho_triv W χ ε εA cc hε hs φR hw) (fun t ⟨_, _, ht⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 ht.2)
    (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.ratio_mem hw
      (fun π (j : Fin D.N) => if j.val < i.val + 1 then π else 1)
      (fun π π' h h' j => by
        by_cases hj : j.val < i.val + 1
        · simp only [hj, if_true]; exact ⟨ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ratio h h'⟩
        · simp [hj])
      hπ hπ' ht ht')
  exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩

include hε hs in
theorem commZ (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : π ≠ 0) (t : FiniteAdelicGL₁₁ D)
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) :
    ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) t (weightDiagonalAction W R w π) := by
  intro u hu v
  unfold twistedLatticeRep twistedWeightModuleRep twRep
  split_ifs with hact
  · show weightDiagonalAction W R w π (twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 cc => pPart D u.1)
        (fun u => Units.map φR.toMonoidHom (εA u.1)) u v) =
      twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 cc => pPart D u.1)
        (fun u => Units.map φR.toMonoidHom (εA u.1)) ⟨_, hu⟩ (weightDiagonalAction W R w π v)
    unfold weightDiagonalAction
    split_ifs with hp
    swap
    · simp
    by_cases hpres : ∀ u : LevelSubgroup D 0 cc, ∀ x ∈ WeylModuleLattice (CoeffIntegerSubring c) W, WeylModulePadicRepresentation W (pPart D u.1) x ∈ WeylModuleLattice (CoeffIntegerSubring c) W
    · have hdet := ArtinGaloisProofs.UOperatorCommutation.blockDet_localComponent_conj_diagonal hπ ht u.1
      have he : εA (t * u.1 * t⁻¹) = εA u.1 := twist_eq_of_algebraicPart_eq_of_nebentypus_eq f0 χ ε εA cc hε hs hu u.2
        (algebraicPart_eq_of_det_eq χ fun w' _ => hdet w' _)
        (nebentypusInvUnit_congr (normDetCharacter_congr fun w' _ => hdet w' _) (logD_congr fun w' _ => hdet w' _))
      have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
        ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht⟩) (ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht)
      exact ArtinGaloisProofs.UOperatorCommutation.comm_abs _ _ (fun u : LevelSubgroup D 0 cc => pPart D u.1)
        (fun u => Units.map φR.toMonoidHom (εA u.1)) u ⟨_, hu⟩ _ _ hpres (by show Units.map _ _ = _; rw [he])
        (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact ArtinGaloisProofs.UOperatorCommutation.pPart_conj _ _) v
    · push_neg at hpres
      obtain ⟨u0, x0, hx0, hnot⟩ := hpres
      have h0 : twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 cc => pPart D u.1)
          (fun u => Units.map φR.toMonoidHom (εA u.1)) u0 = 0 := by
        unfold twAct
        rw [dif_neg]
        exact fun h => hnot (h x0 hx0)
      have hall : ∀ m : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R, m = 0 := fun m => by
        have := congrArg (fun F => F m) (hact.2 u0 u0⁻¹)
        simp only [mul_inv_cancel, hact.1, h0, zero_mul] at this
        simpa using this
      exact (hall _).trans (hall _).symm
  · rfl

include hε hs in
theorem exU (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif (D := D) π) :
    ∃ ψ, IsUpOperator D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) w π (weightDiagonalAction W R w π) ψ := by
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t
  · refine ⟨ArtinGaloisProofs.UOperatorCommutation.doubleCosetOperatorBy D _ _ ht.choose (weightDiagonalAction W R w π), hπ, fun t ht' => ?_⟩
    have e : t = ht.choose := ArtinGaloisProofs.UOperatorCommutation.locAt_unique ht' ht.choose_spec
    rw [e]
    exact ArtinGaloisProofs.UOperatorCommutation.isDoubleCosetOperatorOnReps_dop (commZ W χ ε εA cc hε hs φR w π hπ0 _ ht.choose_spec)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

end ArtinGaloisProofs.WeightModuleCoefficientChange
