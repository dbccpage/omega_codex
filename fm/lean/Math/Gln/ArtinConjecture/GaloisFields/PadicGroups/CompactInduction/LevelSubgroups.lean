import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.IntegralSubgroups
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

def LevelCongruenceSet₂ (ϖ : x.Kˣ) (m : ℕ) : Set (x.G n) := {g | ∃ X : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ m X g}

theorem one_add_mul (P : O x) (X Y : IntegralLocalMatrix x n) :
    (1 + P • X) * (1 + P • Y) = 1 + P • (X + Y + P • (X * Y)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul]
  abel

def Kg {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (m : ℕ) (hm : 1 ≤ m) : Subgroup (x.G n) where
  carrier := LevelCongruenceSet₂ ϖ m
  one_mem' := ⟨0, by unfold InCongruenceSubgroup₂; simp⟩
  mul_mem' := by
    rintro a b ⟨X, hX⟩ ⟨Y, hY⟩
    refine ⟨X + Y + (pO h) ^ m • (X * Y), ?_⟩
    rw [levelCongruence_iff_val_eq_map h] at hX hY ⊢
    rw [Units.val_mul, hX, hY, ← Matrix.map_mul, one_add_mul]
  inv_mem' := by
    rintro a ⟨X, hX⟩
    obtain ⟨u, rfl, hu⟩ := exists_integral_unit_of_levelCongruence h hm hX
    refine ⟨-((u⁻¹).val * X), ?_⟩
    rw [levelCongruence_iff_val_eq_map h, ← map_inv, map_val]
    congr 1
    have e : (u⁻¹).val * u.val = 1 := u.inv_mul
    rw [hu, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at e
    rw [smul_neg, ← e]; abel

theorem mem_levelCongruenceSubgroup {ϖ : x.Kˣ} {h : RamanujanSelberg.Unif x.v ϖ} {m : ℕ} {hm : 1 ≤ m} {g : x.G n} :
    g ∈ Kg h m hm ↔ ∃ X : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ m X g := Iff.rfl

theorem levelCongruenceSet_subset {ϖ ϖ' : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (h' : RamanujanSelberg.Unif x.v ϖ') {m M : ℕ} (hmM : m ≤ M) :
    (LevelCongruenceSet₂ ϖ M : Set (x.G n)) ⊆ LevelCongruenceSet₂ ϖ' m := by
  rintro g ⟨X, hX⟩
  have hc : (ϖ : x.K) * (ϖ' : x.K)⁻¹ ∈ O x := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, unif_v h, unif_v h']
    simp
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  let c : O x := ⟨_, hc⟩
  refine ⟨(c ^ m * (pO h) ^ (M - m)) • X, ?_⟩
  unfold InCongruenceSubgroup₂ at hX ⊢
  rw [hX]
  congr 1
  refine Matrix.ext fun i j => ?_
  show (ϖ : x.K) ^ M * ((X i j : O x) : x.K) = (ϖ' : x.K) ^ m * (((c ^ m * pO h ^ (M - m) * X i j : O x)) : x.K)
  have e2 : (((c ^ m * pO h ^ (M - m) * X i j : O x)) : x.K) =
      ((ϖ : x.K) * (ϖ' : x.K)⁻¹) ^ m * (ϖ : x.K) ^ (M - m) * (X i j : x.K) := by
    simp [c, pO]
  have key : (ϖ' : x.K) ^ m * ((ϖ : x.K) * (ϖ' : x.K)⁻¹) ^ m * (ϖ : x.K) ^ (M - m) = (ϖ : x.K) ^ M := by
    rw [← mul_pow, mul_left_comm, mul_inv_cancel₀ ϖ'.ne_zero, mul_one, ← pow_add, Nat.add_sub_cancel' hmM]
  rw [e2, ← key]; ring

theorem isOpen_levelSubgroup {ϖ : x.Kˣ} (m : ℕ) : IsOpen (LevelCongruenceSet₂ ϖ m : Set (x.G n)) := by
  have hO : IsOpen ((O x : Set x.K)) := Valued.isOpen_valuationSubring x.K
  have e : (LevelCongruenceSet₂ ϖ m : Set (x.G n)) = ⋂ p : Fin n, ⋂ q : Fin n,
      {g : x.G n | ((ϖ : x.K) ^ m)⁻¹ * (g.val p q - (1 : Matrix (Fin n) (Fin n) x.K) p q) ∈ O x} := by
    have hne : ((ϖ : x.K) ^ m) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX⟩ p q
      unfold InCongruenceSubgroup₂ at hX
      rw [hX]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, add_sub_cancel_left]
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      exact (X p q).2
    · intro H
      refine ⟨fun p q => ⟨_, H p q⟩, ?_⟩
      unfold InCongruenceSubgroup₂
      refine Matrix.ext fun p q => ?_
      show g.val p q = (1 : Matrix (Fin n) (Fin n) x.K) p q + (ϖ : x.K) ^ m * (((ϖ : x.K) ^ m)⁻¹ * (g.val p q - (1 : Matrix (Fin n) (Fin n) x.K) p q))
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]; ring
  rw [e]
  refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => ?_
  exact hO.preimage (continuous_const.mul ((Units.continuous_val.matrix_elem p q).sub continuous_const))

theorem isOpen_of_levelSubgroup_subset {ϖ : x.Kˣ} {m : ℕ} (H : Subgroup (x.G n))
    (hH : (LevelCongruenceSet₂ ϖ m : Set (x.G n)) ⊆ H) : IsOpen (H : Set (x.G n)) := by
  have h1 : (1 : x.G n) ∈ (LevelCongruenceSet₂ ϖ m : Set (x.G n)) := ⟨0, by unfold InCongruenceSubgroup₂; simp⟩
  exact Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset ((isOpen_levelSubgroup m).mem_nhds h1) hH)

end ArtinGaloisProofs.a5_e1b
