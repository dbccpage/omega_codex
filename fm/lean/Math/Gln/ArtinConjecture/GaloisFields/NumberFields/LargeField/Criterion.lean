import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.CrystallineConjugates

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise NumberField
open DworkFamily.St RegularReciprocity.PadicHodgeComparison NumberField
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7 I8 Kf Large LargeExist LemmaB2_1)
noncomputable section
namespace ArtinGaloisProofs.LargeFieldExistence

theorem pow_apply_zero_zero_fin_one {R : Type} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) (m : ℕ) : (A ^ m) 0 0 = A 0 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]

theorem lt_field (p B : ℕ) : ∃ LT : Fld, FiniteDimensional ℚ LT ∧
    ∀ z : Qb, (∃ e < B, z ^ (e + 1) = -(p : Qb)) → z ∈ LT := by
  have fin : {z : Qb | ∃ e < B, z ^ (e + 1) = -(p : Qb)}.Finite := by
    refine (((Finset.range B).biUnion fun e =>
      (Polynomial.nthRoots (e + 1) (-(p : Qb))).toFinset).finite_toSet).subset ?_
    rintro z ⟨e, he, hz⟩
    simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio, Finset.mem_coe,
      Multiset.mem_toFinset]
    exact ⟨e, he, (Polynomial.mem_nthRoots (Nat.succ_pos e)).2 hz⟩
  exact ⟨_, fd_adjoin_fin fin, fun z hz => IntermediateField.subset_adjoin ℚ _ hz⟩

theorem big_normal (A1 A2 A3 A4 A5 A6 A7 A8 : Fld) [FiniteDimensional ℚ A1] [FiniteDimensional ℚ A2]
    [FiniteDimensional ℚ A3] [FiniteDimensional ℚ A4] [FiniteDimensional ℚ A5] [FiniteDimensional ℚ A6]
    [FiniteDimensional ℚ A7] [FiniteDimensional ℚ A8] :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ Normal ℚ N ∧ A1 ≤ N ∧ A2 ≤ N ∧ A3 ≤ N ∧ A4 ≤ N ∧ A5 ≤ N ∧ A6 ≤ N ∧
      A7 ≤ N ∧ A8 ≤ N := by
  let Y : Fld := A1 ⊔ A2 ⊔ A3 ⊔ A4 ⊔ A5 ⊔ A6 ⊔ A7 ⊔ A8
  have fY : FiniteDimensional ℚ Y := inferInstance
  have h := IntermediateField.le_normalClosure Y
  refine ⟨IntermediateField.normalClosure ℚ Y Qb, inferInstance, normalClosure.normal ℚ Y Qb, ?_⟩
  have l := @le_sup_of_le_left Fld _
  exact ⟨le_trans (l (l (l (l (l (l le_sup_left)))))) h, le_trans (l (l (l (l (l (l le_sup_right)))))) h,
    le_trans (l (l (l (l (l le_sup_right))))) h, le_trans (l (l (l (l le_sup_right)))) h,
    le_trans (l (l (l le_sup_right))) h, le_trans (l (l le_sup_right)) h, le_trans (l le_sup_right) h,
    le_trans le_sup_right h⟩

section main
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6}

theorem fix_sup_dihedralField_of_mem_gal {F : Fld} {g : AbsGaloisRat} (hL : g ∈ Gal d1.L) (hk : g ∈ Gal d2.k) (hF : g ∈ Gal F) (hc : g ∈ Gal (cyc p))
    (hM : g ∈ Gal d6.Mt) : ∀ x ∈ Kf d7 F ⊔ d6.Mt, g x = x := fun x hx =>
  mem_gal.1 (mem_gal_sup_iff.2 ⟨mem_gal_sup_iff.2 ⟨mem_gal_sup_iff.2 ⟨mem_gal_sup_iff.2 ⟨hL, hk⟩, hF⟩, hc⟩, hM⟩) x hx

structure Setup (d8 : I8 d7) (F N : Fld) (S BN : Finset ℕ) : Prop where
  fF : FiniteDimensional ℚ F
  kpF : d2.kp ≤ F
  nN : Normal ℚ N
  LN : d1.L ≤ N
  kN : d2.k' ≤ N
  cN : cyc p ≤ N
  MN : d6.Mt ≤ N
  pS : p ∈ S
  key : ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ S, (l : Zb) ∈ Q) → ∀ g ∈ DecompositionGroupAt Q, g ∈ Gal F → g ∈ Gal N
  unr : ∀ P : Ideal Zb, P.IsMaximal → Off BN P → Ine P ≤ Gal N
  inS : ∀ l ∈ BN, l.Prime → l ∉ d5.T → l ∈ S

theorem fix_sup_dihedralField_of_setup {d8 : I8 d7} {F N : Fld} {S BN : Finset ℕ} (h : Setup d8 F N S BN) {g : AbsGaloisRat} (hg : g ∈ Gal N)
    (hF : g ∈ Gal F) : ∀ x ∈ Kf d7 F ⊔ d6.Mt, g x = x :=
  fix_sup_dihedralField_of_mem_gal (gle h.LN hg) (gle (k_le_k'.trans h.kN) hg) hF (gle h.cN hg) (gle h.MN hg)

theorem large_i {d8 : I8 d7} {F N : Fld} {S BN : Finset ℕ} (h : Setup d8 F N S BN) :
    ∀ P : Ideal Zb, P.IsMaximal → ∀ g ∈ Ine P ⊓ Gal F, ∀ x ∈ Kf d7 F ⊔ d6.Mt, g x = x := by
  intro P hP g hg
  obtain ⟨hgI, hgF⟩ := hg
  by_cases h1 : ∃ l ∈ S, (l : Zb) ∈ P
  · exact fix_sup_dihedralField_of_setup h (h.key P hP h1 g (ArtinSoluble.FrobeniusInertiaGalois₂.Ine_le_Dec P hgI) hgF) hgF
  · by_cases h2 : ∃ l ∈ d5.T, (l : Zb) ∈ P
    · obtain ⟨l, hl, hlP⟩ := h2
      obtain ⟨a, b, c, d⟩ := inertia_mem_gal_fields (d6 := d6) (d3 := d3) hP hl hlP hgI (gle h.kpF hgF)
      exact fix_sup_dihedralField_of_mem_gal a b hgF c d
    · have off : Off BN P := fun l hl lp hlP => by
        by_cases hT : l ∈ d5.T
        · exact h2 ⟨l, hT, hlP⟩
        · exact h1 ⟨l, h.inS l hl lp hT, hlP⟩
      exact fix_sup_dihedralField_of_setup h (h.unr P hP off hgI) hgF

theorem large_of {d8 : I8 d7} {F N : Fld} {S BN : Finset ℕ} (h : Setup d8 F N S BN) {Xc Kψ LT : Fld}
    (hXN : Xc ≤ N) (hKN : Kψ ≤ N) (hLTN : LT ≤ N) (hMX : d7.frakKCompositumM ≤ Xc)
    (hXc : ∀ (j'' : Qb →+* Ql p) (G : Subgroup (Γ p)), IsOpen (G : Set (Γ p)) → (∀ γ ∈ G, res j'' γ ∈ Gal N) →
      IsCrystallineRep G (pullbackToLocalGalois j'' d8.ψ))
    (hKψ : ∀ x ∈ Gal d7.frakKCompositumM, x ∈ Gal Kψ → ‖(d8.ψ x).val 0 0 - 1‖ < (p : ℝ)⁻¹)
    (hLT : ∀ z : Qb, (∃ e < p ^ Module.finrank ℚ d7.kk, z ^ (e + 1) = -(p : Qb)) → z ∈ LT) :
    Large d8 F := by
  have C := ctx p
  have hp : p.Prime := Fact.out
  have fF := h.fF
  have fkk := finiteDimensional_kk₂ d7
  have decN : ∀ P, Over p P → ∀ g ∈ DecompositionGroupAt P, g ∈ Gal F → g ∈ Gal N := fun P hP g hg hgF =>
    h.key P hP.1 ⟨p, h.pS, hP.2⟩ g hg hgF
  refine ⟨large_i h, fun P hP g hg => fix_sup_dihedralField_of_setup h (decN P hP g hg.1 hg.2) hg.2, ?_, ?_⟩
  · intro P hP j' hj a
    have fkF : FiniteDimensional ℚ (d2.k ⊔ F : Fld) := inferInstance
    have oG := open_loc C (d2.k ⊔ F) hj fkF
    have hG : ∀ γ ∈ localGaloisSubgroup j' (d2.k ⊔ F) P, res j' γ ∈ Gal N := fun γ hγ =>
      decN P hP _ (mem_locR.1 hγ).1 (gle le_sup_right (mem_locR.1 hγ).2)
    refine ⟨?_, ?_⟩
    · have e : pullbackToLocalGalois j' (fun h => d8.ψ ((d8.s a)⁻¹ * h * d8.s a)) =
          pullbackToLocalGalois (j'.comp (d8.s a : Qb →+* Qb)) d8.ψ := funext fun γ => by
        simp only [pullbackToLocalGalois]; rw [res_comp']
      rw [e]
      refine hXc _ _ oG fun γ hγ => ?_
      rw [res_comp']
      exact inv_conj_mem_gal_of_normal h.nN _ (hG γ hγ)
    · intro g hg k hk hpow
      have hgN : g ∈ Gal N := decN P hP g hg.1 (gle le_sup_right hg.2)
      have hx : (d8.s a)⁻¹ * g * d8.s a ∈ Gal N := inv_conj_mem_gal_of_normal h.nN _ hgN
      have hxM : (d8.s a)⁻¹ * g * d8.s a ∈ Gal d7.frakKCompositumM := gle (hMX.trans hXN) hx
      have hnear := hKψ _ hxM (gle hKN hx)
      have h00 : (d8.ψ ((d8.s a)⁻¹ * g * d8.s a)).val 0 0 ^ k = 1 := by
        have := congrArg (fun u : GL (Fin 1) (Ql p) => u.val 0 0) hpow
        simpa [Units.val_pow_eq_pow_val, pow_apply_zero_zero_fin_one] using this
      have h1 := tors hnear hk h00
      exact Units.ext (one_ext (by rw [h1]; simp))
  · intro P hP z hz g hg
    have hgN : g ∈ Gal N := decN P hP g hg.1 (gle le_sup_right hg.2)
    have hq := qN_le_pow_finrank d7.kk hp hP.2 (P := P)
    have hq1 : qN d7.kk P - 1 ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hz
      have : ((p + 1 : ℕ) : Qb) = 0 := by push_cast; rw [hz]; ring
      exact Nat.succ_ne_zero p (by exact_mod_cast this)
    have hzLT : z ∈ LT := hLT z ⟨qN d7.kk P - 2, by omega, by
        have e : qN d7.kk P - 2 + 1 = qN d7.kk P - 1 := by omega
        rw [e]; exact hz⟩
    exact mem_gal.1 (gle hLTN hgN) z hzLT

end main
end ArtinGaloisProofs.LargeFieldExistence
