import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.BreaksTransfer
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.ConjugateCharacterWeight
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology Matrix
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime]

theorem break_castRank_iff {m n : ℕ} (h : m = n) (r : Rep p n) (H : Subgroup (Γ p)) (j : Qb →+* Ql p) (κ i : ℕ) :
    Break H (pullbackToLocalGalois j (castRepDimension h r)) κ i ↔ Break H (pullbackToLocalGalois j r) κ i := by subst h; rfl

theorem ht_cast {m n : ℕ} (h : m = n) (r : Rep p n) (H : Subgroup (Γ p)) (j : Qb →+* Ql p) (γ : Γ p) (M : Multiset ℤ) :
    HasHodgeTateWeightMultiset H (pullbackToLocalGalois j (castRepDimension h r)) γ M ↔ HasHodgeTateWeightMultiset H (pullbackToLocalGalois j r) γ M := by subst h; rfl

theorem crys_cast {m n : ℕ} (h : m = n) (r : Rep p n) (H : Subgroup (Γ p)) (j : Qb →+* Ql p) :
    IsCrystallineRep H (pullbackToLocalGalois j (castRepDimension h r)) ↔ IsCrystallineRep H (pullbackToLocalGalois j r) := by subst h; rfl

theorem deRham_castRank_iff {m n : ℕ} (h : m = n) (r : Rep p n) (H : Subgroup (Γ p)) (j : Qb →+* Ql p) :
    IsDeRhamLocalRep H (pullbackToLocalGalois j (castRepDimension h r)) ↔ IsDeRhamLocalRep H (pullbackToLocalGalois j r) := by subst h; rfl

theorem isPotentiallyCrystallineAt_castR_iff {m n : ℕ} (h : m = n) (r : Rep p n) (k : Fld) (P : Ideal Zb) :
    IsPotentiallyCrystallineAt k P (castRepDimension h r) ↔ IsPotentiallyCrystallineAt k P r := by subst h; rfl

theorem isRep_cast {m n : ℕ} (h : m = n) (r : Rep p n) (k : Fld) : IsRep k (castRepDimension h r) ↔ IsRep k r := by
  subst h; rfl

theorem castRank_mul {m n : ℕ} (h : m = n) (r : Rep p n) (a b c : AbsGaloisRat) (e : r a = r b * r c) :
    castRepDimension h r a = castRepDimension h r b * castRepDimension h r c := by subst h; exact e

theorem break_iff_of_conj_of_rank_eq (hSR : SlopesRes) {n b κ : ℕ} (hn : n = 2 * b + 1) (hκ : 0 < κ) {H H' Hc : Subgroup (Γ p)}
    (le : H' ≤ H) (o : IsOpen (H' : Set (Γ p))) {U U' : LocalGaloisMatrixFunction p n} (rep : IsContinuousRepOnOpenSubgroup H U) (hc : Hc ≤ H) (crys : IsCrystallineRep Hc U)
    (ht : ∀ γ, HasHodgeTateWeightMultiset Hc U γ (stepWeights b κ)) (X : GL (Fin n) (PadicAlgClosure p)) (e : ∀ g ∈ H', U' g = X * U g * X⁻¹)
    (i : ℕ) : Break H U κ i ↔ Break H' U' κ i := by
  subst hn; exact break_iff_of_open_subgroup_conj hSR hκ le o rep hc crys ht X e i

theorem localGaloisSubgroup_comp_conj {k : Fld} {P0 : Ideal Zb} {τ : AbsGaloisRat} (hτ : τ ∈ Gal k) (j : Qb →+* Ql p) :
    localGaloisSubgroup (j.comp (τ : Qb →+* Qb)) k P0 = localGaloisSubgroup j k (τ • P0) := by
  ext γ
  simp only [localGaloisSubgroup, Subgroup.mem_comap, Subgroup.mem_inf, ArtinGaloisProofs.F8E_8a.res_comp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : (τ * (τ⁻¹ * res j γ * τ) * τ⁻¹) ∈ DecompositionGroupAt (τ • P0) := by
        show (τ * (τ⁻¹ * res j γ * τ) * τ⁻¹) • τ • P0 = τ • P0
        rw [← mul_smul, inv_mul_cancel_right, mul_smul, h1]
      simpa [mul_assoc] using this
    · have := (Gal k).mul_mem ((Gal k).mul_mem hτ h2) ((Gal k).inv_mem hτ)
      simpa [mul_assoc] using this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hτ) h2) hτ⟩
    show (τ⁻¹ * res j γ * τ) • P0 = P0
    have h1' : res j γ • τ • P0 = τ • P0 := h1
    rw [mul_smul, mul_smul, h1', inv_smul_smul]

theorem ind_conj' {P0 : Ideal Zb} {τ : AbsGaloisRat} {j : Qb →+* Ql p} (hj : Ind j (τ • P0)) :
    Ind (j.comp (τ : Qb →+* Qb)) P0 := by
  intro x
  have h := hj (τ • x)
  rw [Ideal.smul_mem_pointwise_smul_iff] at h
  rw [h]
  rfl

theorem localRestriction_conj {n : ℕ} {k : Fld} {ρ : Rep p n} (hρ : ∀ a ∈ Gal k, ∀ b ∈ Gal k, ρ (a * b) = ρ a * ρ b)
    {τ : AbsGaloisRat} (hτ : τ ∈ Gal k) (j : Qb →+* Ql p) {γ : Γ p} (hγ : res (j.comp (τ : Qb →+* Qb)) γ ∈ Gal k) :
    pullbackToLocalGalois j ρ γ = ρ τ * pullbackToLocalGalois (j.comp (τ : Qb →+* Qb)) ρ γ * (ρ τ)⁻¹ := by
  simp only [pullbackToLocalGalois] at *
  rw [ArtinGaloisProofs.F8E_8a.res_comp] at hγ ⊢
  have h1 : ρ 1 = 1 := by
    have := hρ 1 (one_mem _) 1 (one_mem _); rw [mul_one] at this; exact mul_eq_left.1 this.symm
  have hinv : ρ τ⁻¹ = (ρ τ)⁻¹ := by
    have := hρ τ hτ τ⁻¹ ((Gal k).inv_mem hτ); rw [mul_inv_cancel, h1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have e : res j γ = τ * (τ⁻¹ * res j γ * τ) * τ⁻¹ := by group
  conv_lhs => rw [e]
  rw [hρ _ ((Gal k).mul_mem hτ hγ) _ ((Gal k).inv_mem hτ), hρ _ hτ _ hγ, hinv]

theorem repAt_of {n : ℕ} {K k : Fld} (hK : Gal k ≤ Gal K) {ρ U : Rep p n} (hρ : IsRep K ρ) (X : GL (Fin n) (Ql p))
    (e : ∀ g ∈ Gal k, U g = X * ρ g * X⁻¹) (P : Ideal Zb) : RepAt k P U := by
  have hl : AutomorphyLiftingStatement.loc k P ≤ Gal k := inf_le_right
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · rw [e _ (hl ((AutomorphyLiftingStatement.loc k P).mul_mem ha hb)), e a (hl ha), e b (hl hb), hρ.1 a (hK (hl ha)) b (hK (hl hb))]
    group
  · have hc : ContinuousOn (fun g => X.val * (ρ g).val * (X⁻¹).val) (AutomorphyLiftingStatement.loc k P) :=
      ((continuousOn_const.mul (hρ.2.mono fun g hg => hK (hl hg))).mul continuousOn_const)
    refine hc.congr fun g hg => ?_
    simp only [e g (hl hg), Units.val_mul]

end ArtinGaloisProofs.B3pre2
