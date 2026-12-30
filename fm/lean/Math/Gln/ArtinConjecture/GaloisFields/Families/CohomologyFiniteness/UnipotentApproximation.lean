import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
noncomputable section
namespace ArtinGaloisProofs.FiniteDoubleCosetDecomposition
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem localComponent_val_apply (v : Pl K) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (i j : Fin n) :
    (AutomorphicRepresentationsGL.Loc.cp v g).val i j = AutomorphicRepresentationsGL.ev v (g.val i j) := rfl

theorem glue (y : ∀ v : Pl K, GL (Fin n) (Fv K v)) (h : ∀ᶠ v in cofinite, y v ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) :
    ∃ g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), ∀ v, AutomorphicRepresentationsGL.Loc.cp v g = y v := by
  have h1 : ∀ i j, ∀ᶠ v in cofinite, ‖(y v).val i j‖ ≤ 1 := fun i j =>
    h.mono fun _ hv => (SymplecticTransfer.mem_integralGLSubgroup.1 hv).1 i j
  have h2 : ∀ i j, ∀ᶠ v in cofinite, ‖((y v)⁻¹).val i j‖ ≤ 1 := fun i j =>
    h.mono fun _ hv => (SymplecticTransfer.mem_integralGLSubgroup.1 hv).2 i j
  let A : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := Matrix.of fun i j => AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => (y v).val i j) (h1 i j)
  let B : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) :=
    Matrix.of fun i j => AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => ((y v)⁻¹).val i j) (h2 i j)
  have key : ∀ (M N : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) v i j,
      AutomorphicRepresentationsGL.ev v ((M * N) i j) = (M.map (AutomorphicRepresentationsGL.ev v) * N.map (AutomorphicRepresentationsGL.ev v)) i j := fun M N v i j => by
    simp [Matrix.mul_apply, map_sum]
  have hA : ∀ v, A.map (AutomorphicRepresentationsGL.ev v) = (y v).val := fun v => Matrix.ext fun i j => rfl
  have hB : ∀ v, B.map (AutomorphicRepresentationsGL.ev v) = ((y v)⁻¹).val := fun v => Matrix.ext fun i j => rfl
  refine ⟨⟨A, B, ?_, ?_⟩, fun v => Units.ext (hA v)⟩
  · refine Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun v => ?_
    rw [key, hA, hB, Units.mul_inv]
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev v)]
  · refine Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun v => ?_
    rw [key, hA, hB, Units.inv_mul]
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev v)]

theorem unipotent_mul_torus_upper_triangular {v : Pl K} (u : GL (Fin n) (Fv K v)) (hu : SymplecticTransfer.UniT u) (μ : Fin n → ℤ) (i j : Fin n)
    (h : j < i) : (u * SymplecticTransfer.tμ n v μ).val i j = 0 := by
  have e : (SymplecticTransfer.tμ n v μ).val = Matrix.diagonal fun l => ((SymplecticTransfer.unif v ^ μ l : (Fv K v)ˣ) : Fv K v) := rfl
  rw [Units.val_mul, e, Matrix.mul_diagonal, hu i j h.le, Matrix.one_apply_ne h.ne', zero_mul]

theorem iwasawa_decomposition₄ (x : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : ∃ b : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), ∃ k ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n),
    (∀ i j, j < i → b.val i j = 0) ∧ x = b * k := by
  classical
  choose u μ k hk hu e using fun v : Pl K => SymplecticTransfer.iwasawa_GL (AutomorphicRepresentationsGL.Loc.cp v x)
  let y : ∀ v : Pl K, GL (Fin n) (Fv K v) := fun v =>
    if AutomorphicRepresentationsGL.Loc.cp v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) then AutomorphicRepresentationsGL.Loc.cp v x else k v
  have hy : ∀ v, y v ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := fun v => by
    simp only [y]; split_ifs with h
    exacts [h, hk v]
  obtain ⟨g, hg⟩ := glue y (.of_forall hy)
  refine ⟨x * g⁻¹, g, AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => by rw [hg v]; exact hy v, fun i j hij => AutomorphicRepresentationsGL.ext_ev fun v => ?_,
    (inv_mul_cancel_right x g).symm⟩
  rw [map_zero, ← localComponent_val_apply, map_mul, map_inv, hg]
  simp only [y]; split_ifs with h
  · rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_ne hij.ne']
  · rw [e v, mul_inv_cancel_right]; exact unipotent_mul_torus_upper_triangular _ (hu v) _ i j hij

theorem diag_unit (b : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (hb : ∀ i j, j < i → b.val i j = 0) (i : Fin n) :
    IsUnit (b.val i i) := by
  classical
  have h1 : b.val.det = ∏ j, b.val j j := Matrix.det_of_upperTriangular (fun a c h => hb a c h)
  have h2 : IsUnit b.val.det := Matrix.isUnits_det_units b
  rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h2
  exact isUnit_of_mul_isUnit_left h2

abbrev iKK : GL (Fin n) K →* GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := Matrix.GeneralLinearGroup.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K))

def IsAdelicUpperUnitriangular (m : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : Prop :=
  ∀ i j, j ≤ i → m.val i j = (1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j

theorem step (V : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (hV : ∀ a, ∃ α : K, a - algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) α ∈ V)
    (M : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (j : Fin n) : ∃ (β : Fin n → K) (ν : GL (Fin n) K),
    (∀ a, M.val a j - algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (β a) ∈ V) ∧ ∀ a b, ((iKK ν)⁻¹ * M).val a b =
      M.val a b - (if a < j then algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (β a) else 0) * M.val j b := by
  classical
  choose β hβ using fun a => hV (M.val a j)
  let E : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => if b = j ∧ a < j then β a else 0
  have hEE : E * E = 0 := by
    ext a c
    simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b = j ∧ a < j
    · by_cases h2 : c = b ∧ b < b
      · exact absurd h2.2 (lt_irrefl _)
      · rw [if_pos h1, h1.1, if_neg (by rw [h1.1] at h2; exact h2), mul_zero]
    · rw [if_neg h1, zero_mul]
  refine ⟨β, ⟨1 + E, 1 - E, by simp [add_mul, mul_sub, hEE], by simp [sub_mul, mul_add, hEE]⟩, hβ,
    fun a b => ?_⟩
  have e : ((iKK (⟨1 + E, 1 - E, by simp [add_mul, mul_sub, hEE], by simp [sub_mul, mul_add, hEE]⟩ :
      GL (Fin n) K))⁻¹).val = (1 - E).map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := rfl
  have hs : ∑ c, algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (E a c) * M.val c b =
      (if a < j then algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (β a) else 0) * M.val j b := by
    rw [Finset.sum_eq_single j (fun c _ hc => by simp [E, hc]) (by simp)]
    by_cases h : a < j <;> simp [E, h]
  rw [Units.val_mul, e, Matrix.mul_apply]
  simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hs]
  congr 1
  simp [Matrix.one_apply, apply_ite (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K))]

theorem clear (V : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (hV : ∀ a, ∃ α : K, a - algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) α ∈ V)
    (m : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (hm : IsAdelicUpperUnitriangular m) : ∀ t : ℕ, ∃ ν : GL (Fin n) K, IsAdelicUpperUnitriangular ((iKK ν)⁻¹ * m) ∧
      ∀ a b, a < b → b.val < t → ((iKK ν)⁻¹ * m).val a b ∈ V := by
  intro t
  induction t with
  | zero => exact ⟨1, by simpa using hm, fun a b _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ t ih =>
    obtain ⟨ν, h1, h2⟩ := ih
    by_cases ht : t < n
    · let j : Fin n := ⟨t, ht⟩
      obtain ⟨β, ν', hβ, hf⟩ := step V hV ((iKK ν)⁻¹ * m) j
      have e : (iKK (ν * ν'))⁻¹ * m = (iKK ν')⁻¹ * ((iKK ν)⁻¹ * m) := by
        rw [map_mul, _root_.mul_inv_rev, mul_assoc]
      refine ⟨ν * ν', fun a b hab => ?_, fun a b hab hb => ?_⟩
      · rw [e, hf]
        by_cases ha : a < j
        · have hbj : b < j := lt_of_le_of_lt hab ha
          rw [h1 j b hbj.le, Matrix.one_apply_ne hbj.ne', mul_zero, sub_zero, h1 a b hab]
        · rw [if_neg ha, zero_mul, sub_zero, h1 a b hab]
      · rw [e, hf]
        by_cases hbt : b.val < t
        · have hbj : b < j := hbt
          rw [h1 j b hbj.le, Matrix.one_apply_ne hbj.ne', mul_zero, sub_zero]
          exact h2 a b hab hbt
        · have hbj : b = j := Fin.ext (by simp [j]; omega)
          subst hbj
          rw [if_pos hab, h1 j j le_rfl, Matrix.one_apply_eq, mul_one]
          exact hβ a
    · exact ⟨ν, h1, fun a b hab hb => h2 a b hab (by have := b.2; omega)⟩

end ArtinGaloisProofs.FiniteDoubleCosetDecomposition
