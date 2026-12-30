import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part01
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
set_option autoImplicit false
set_option maxHeartbeats 800000
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SlopeZeroCount
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev sT (g : Γ p) : TT p →ₐ[Qp p] TT p := algClosureTensorMap (σT ℤ_[p] g)

theorem range_pow (k : ℤ) (hk : 0 ≤ k) : ((tU p ^ k : (BdR p)ˣ) : BdR p) ∈ (dD p).range := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  exact ⟨PadicHodge.W.tD p ^ m, by rw [zpow_natCast, Units.val_pow_eq_pow_val, tUnit_bdR_val, map_pow]⟩

theorem range_fZ (a : Qp p) : fZ p a ∈ (dD p).range := ⟨fD p a, rfl⟩

theorem shape {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (P : GL (Fin n) (TT p))
    (hP : ∀ g ∈ H, acT sT ρ g P.val = P.val) (δ : Γ p) :
    ∃ (γ : GL (Fin n) (Qp p)) (M : GL (Fin n) (BdRPlus p)) (a : Fin n → ℤ),
      P.val.map (evT δ⁻¹) * γ.val.map (fZ p) = M.val.map (dD p) * Matrix.diagonal (fun l => (tU p ^ a l).val) ∧
      HasHT H ρ δ (Finset.univ.val.map a) := by
  let D := Matrix.GeneralLinearGroup.map (coeffTensorMap (Qp p) κT).toRingHom P
  have hD : ∀ g ∈ H, act σD ρ g D.val = D.val := fun g hg => by
    have := congrArg (·.map (coeffTensorMap (Qp p) κT)) (hP g hg)
    simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes] at this
    refine Eq.trans ?_ this
    simp only [act, D, Matrix.GeneralLinearGroup.map]
    congr 1
    ext i j
    simp only [Matrix.map_apply]
    exact (cmap_tmap_eq_tmap_cmap (fun x => κT_σ g x) (P.val i j)).symm
  obtain ⟨γ, M, a, h1, h2⟩ := deRham_exists_diagonal_tU_pow_form hρ D hD δ
  exact ⟨γ, M, a, h1, h2.has hρ⟩

theorem mat_mem {R : Type} [CommRing R] (S : Subring R) {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) (i j : Fin n) : (A * B) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)

theorem diag_mem (a : Fin n → ℤ) (ha : ∀ l, 0 ≤ a l) (i j : Fin n) :
    Matrix.diagonal (fun l => ((tU p ^ a l : (BdR p)ˣ) : BdR p)) i j ∈ (dD p).range := by
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact range_pow _ (ha i)
  · exact zero_mem _

theorem map_inv_mul {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : GL (Fin n) R) :
    P⁻¹.val.map f * P.val.map f = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero f) (map_one f)]

theorem map_mul_inv {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : GL (Fin n) R) :
    P.val.map f * P⁻¹.val.map f = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero f) (map_one f)]

theorem inv_F0 {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (P : GL (Fin n) (TT p))
    (hP : ∀ g ∈ H, acT sT ρ g P.val = P.val) (hT : ∀ δ M, HasHT H ρ δ M → ∀ m ∈ M, m ≤ 0) (i j : Fin n) :
    P⁻¹.val i j ∈ F0 p := by
  rw [mem_F0]
  intro δ'
  obtain ⟨γ, M, a, h1, h2⟩ := shape hρ P hP δ'⁻¹
  rw [inv_inv] at h1
  have ha : ∀ l, 0 ≤ -a l := fun l =>
    neg_nonneg.2 (hT _ _ h2 (a l) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val l)))
  set E := P.val.map (evT δ')
  set X := γ.val.map (fZ p) * Matrix.diagonal (fun l => ((tU p ^ (-a l) : (BdR p)ˣ) : BdR p)) *
    M⁻¹.val.map (dD p) with hX
  have hEX : E * X = 1 := by
    have hT' : Matrix.diagonal (fun l => ((tU p ^ a l : (BdR p)ˣ) : BdR p)) *
        Matrix.diagonal (fun l => ((tU p ^ (-a l) : (BdR p)ˣ) : BdR p)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext l
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have e0 : E * X = E * γ.val.map (fZ p) * Matrix.diagonal (fun l => ((tU p ^ (-a l) : (BdR p)ˣ) : BdR p)) *
        M⁻¹.val.map (dD p) := by rw [hX]; simp only [Matrix.mul_assoc]
    rw [e0, h1, Matrix.mul_assoc (M.val.map (dD p)), hT', Matrix.mul_one, map_mul_inv]
  have key : P⁻¹.val.map (evT δ') = X := by
    have e1 : P⁻¹.val.map (evT δ') * E = 1 := map_inv_mul _ P
    calc P⁻¹.val.map (evT δ') = P⁻¹.val.map (evT δ') * (E * X) := by rw [hEX, mul_one]
      _ = X := by rw [← mul_assoc, e1, one_mul]
  have := congrFun (congrFun key i) j
  rw [Matrix.map_apply] at this
  rw [this, hX]
  refine mat_mem _ (mat_mem _ (fun k l => ?_) (diag_mem _ ha)) (fun k l => RingHom.mem_range.2 ⟨M⁻¹.val k l, rfl⟩) i j
  exact range_fZ _

theorem per_F0 {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (P : GL (Fin n) (TT p))
    (hP : ∀ g ∈ H, acT sT ρ g P.val = P.val) (hT : ∀ δ M, HasHT H ρ δ M → ∀ m ∈ M, 0 ≤ m) (i j : Fin n) :
    P.val i j ∈ F0 p := by
  rw [mem_F0]
  intro δ'
  obtain ⟨γ, M, a, h1, h2⟩ := shape hρ P hP δ'⁻¹
  rw [inv_inv] at h1
  have ha : ∀ l, 0 ≤ a l := fun l => hT _ _ h2 (a l) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val l))
  have key : P.val.map (evT δ') = M.val.map (dD p) * Matrix.diagonal (fun l => ((tU p ^ a l : (BdR p)ˣ) : BdR p)) *
      γ⁻¹.val.map (fZ p) := by
    rw [← h1, mul_assoc, show γ.val.map (fZ p) * γ⁻¹.val.map (fZ p) = 1 from map_mul_inv (fZ p).toRingHom γ, mul_one]
  have := congrFun (congrFun key i) j
  rw [Matrix.map_apply] at this
  rw [this]
  refine mat_mem _ (mat_mem _ (fun k l => RingHom.mem_range.2 ⟨M.val k l, rfl⟩) (diag_mem _ ha)) (fun k l => ?_) i j
  exact range_fZ _

end ArtinGaloisProofs.SlopeZeroCount
