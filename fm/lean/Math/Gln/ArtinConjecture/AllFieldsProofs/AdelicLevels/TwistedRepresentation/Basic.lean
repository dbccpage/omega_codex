import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.Unramified

noncomputable section
namespace ArtinAllFieldsProofs.TwistedDualRep
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy Polynomial ArtinAllFieldsProofs.EligibleFormCount
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

theorem twist_val {n : ℕ} (r : DworkFamily.St.Rep p n) (χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ) (g : DworkFamily.St.AbsGaloisRat) :
    (ArtinAllFieldsProofs.EligibleFormCount.twist r χ g).val = (χ g : DworkFamily.St.Ql p) • (r g).val := by
  simp [ArtinAllFieldsProofs.EligibleFormCount.twist, Algebra.smul_def]

theorem isRep {n : ℕ} {k : DworkFamily.St.Fld} {r : DworkFamily.St.Rep p n} {χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ} (h : DworkFamily.St.IsRep k r)
    (hm : ∀ a ∈ DworkFamily.St.Gal k, ∀ b ∈ DworkFamily.St.Gal k, χ (a * b) = χ a * χ b)
    (hc : ContinuousOn (fun g => (χ g : DworkFamily.St.Ql p)) (DworkFamily.St.Gal k)) : DworkFamily.St.IsRep k (ArtinAllFieldsProofs.EligibleFormCount.twist r χ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · simp [Units.val_mul, twist_val, hm a ha b hb, h.1 a ha b hb, smul_smul, mul_comm]
  · simp only [twist_val]
    exact hc.smul h.2

theorem unrAt {n : ℕ} {k : DworkFamily.St.Fld} {r : DworkFamily.St.Rep p n} {χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ} {P : Ideal AlgebraicIntegers₃}
    (h : RegularReciprocity.St.UnrAt k P r) (hc : ∀ g ∈ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal k, χ g = 1) :
    RegularReciprocity.St.UnrAt k P (ArtinAllFieldsProofs.EligibleFormCount.twist r χ) := fun g hg => Units.ext (by
  simp [twist_val, hc g hg, h g hg])

theorem norm_pow_sub_one {c : DworkFamily.St.Ql p} (hc : ‖c - 1‖ < 1) (m : ℕ) : ‖c ^ m - 1‖ < 1 ∧ ‖c ^ m‖ ≤ 1 := by
  have h1 : ‖c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    simp only [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hc.le le_rfl)
  refine ⟨?_, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show c ^ (m + 1) - 1 = c * (c ^ m - 1) + (c - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hc)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt ih

theorem charpoly_smul {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (u : Kˣ) :
    ((u : K) • M).charpoly = M.charpoly.scaleRoots (u : K) := by
  have h : (((u : K) • M).charpoly).comp (C (u : K) * X) = C ((u : K) ^ n) * M.charpoly := by
    have e := (compRingHom (C (u : K) * X)).map_det ((u : K) • M).charmatrix
    rw [coe_compRingHom_apply] at e
    rw [Matrix.charpoly, e, C_pow, show M.charpoly = M.charmatrix.det from rfl]
    rw [show C (u : K) ^ n * M.charmatrix.det = (C (u : K) • M.charmatrix).det by
      rw [Matrix.det_smul, Fintype.card_fin]]
    congr 1
    ext1 i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.charmatrix_apply_eq, mul_sub]
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij]
  ext i
  have hi := congrArg (Polynomial.coeff · i) h
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at hi
  rw [coeff_scaleRoots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rcases le_or_gt i n with hin | hin
  · refine mul_right_cancel₀ (pow_ne_zero i u.ne_zero) ?_
    rw [hi, mul_assoc, ← pow_add, Nat.sub_add_cancel hin, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt (p := M.charpoly), zero_mul] <;>
      simpa [Matrix.charpoly_natDegree_eq_dim] using hin

theorem redIs {n : ℕ} {F k : DworkFamily.St.Fld} {r : DworkFamily.St.Rep p n} {χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ}
    {Q : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)[X]} (hle : DworkFamily.St.Gal F ≤ DworkFamily.St.Gal k)
    (hp : ∀ g ∈ DworkFamily.St.Gal k, ‖(χ g : DworkFamily.St.Ql p) - 1‖ < 1) (h : ArtinGalois.Data.RedIs F r Q) :
    ArtinGalois.Data.RedIs F (ArtinAllFieldsProofs.EligibleFormCount.twist r χ) Q := by
  intro g hg i
  have hc := norm_pow_sub_one (hp g (hle hg)) (n - i)
  obtain ⟨h1, h2⟩ := h g hg i
  rw [coeff_sub] at h2
  have e : (ArtinAllFieldsProofs.EligibleFormCount.twist r χ g).val.charpoly.coeff i =
      (χ g : DworkFamily.St.Ql p) ^ (n - i) * (r g).val.charpoly.coeff i := by
    rw [twist_val]
    have hs := charpoly_smul (r g).val (χ g)
    rw [hs, coeff_scaleRoots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, mul_comm]
  rw [coeff_sub, e]
  refine ⟨by rw [norm_mul]; exact mul_le_one₀ hc.2 (norm_nonneg _) h1, ?_⟩
  rw [show ∀ c x q : DworkFamily.St.Ql p, c * x - q = (c - 1) * x + (x - q) by intros; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h2)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans_lt hc.1

theorem mem_gal {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] {g : 𝔾 p} {s : PadicHodge.Γ p}
    (hs : s ∈ localGaloisGroupAt C k g) : toAbsoluteGalois p (C.B.dec g s) ∈ DworkFamily.St.Gal k := by
  rw [localGaloisGroupAt, Base.fixingSubgroup_fld] at hs
  exact hs

end ArtinAllFieldsProofs.TwistedDualRep
