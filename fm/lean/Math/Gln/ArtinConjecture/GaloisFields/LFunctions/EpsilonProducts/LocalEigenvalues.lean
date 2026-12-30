import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.Unramified
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.SymplecticIndices
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
import Gln.ArtinConjecture.GaloisFields.LieTheory.CompactSymplecticTorus.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open ArtinGalois.AW
open scoped Classical
namespace ArtinGaloisProofs.UnramifiedEpsilonContinuity

theorem torus {n : ℕ} {sp : Prop} (z : grp n sp) : ∃ a : grp n sp, (a * z * a⁻¹).val.val.IsDiag := by
  by_cases hsp : sp
  · obtain rfl : sp = True := eq_true hsp
    exact ArtinGalois.MeanValueTheory.torusSU_holds n z
  · obtain rfl : sp = False := eq_false hsp
    exact ArtinGalois.MeanValueTheory.torusSp_holds n z

theorem grp_val_val_mul {n : ℕ} {sp : Prop} (a b : grp n sp) : (a * b).val.val = a.val.val * b.val.val := rfl

theorem group_val_pow {n : ℕ} {sp : Prop} (g : grp n sp) (m : ℕ) : (g ^ m).val.val = g.val.val ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, grp_val_val_mul, ih]

theorem tr_conj {n : ℕ} {sp : Prop} (a z : grp n sp) (m : ℕ) :
    ((a * z * a⁻¹).val.val ^ m).trace = (z.val.val ^ m).trace := by
  rw [← group_val_pow, conj_pow, grp_val_val_mul, grp_val_val_mul, Matrix.trace_mul_cycle, ← grp_val_val_mul a⁻¹ a, inv_mul_cancel,
    group_val_pow]
  show ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) * _).trace = _
  rw [Matrix.one_mul]

theorem det_conj {n : ℕ} {sp : Prop} (a z : grp n sp) : (a * z * a⁻¹).val.val.det = z.val.val.det := by
  have h1 : (a * z * a⁻¹).val.val = a.val.val * z.val.val * (a⁻¹).val.val := rfl
  have h2 : a.val.val * (a⁻¹).val.val = 1 := by
    rw [← grp_val_val_mul, mul_inv_cancel]; rfl
  rw [h1, Matrix.det_mul, Matrix.det_mul, mul_comm (a.val.val.det), mul_assoc, ← Matrix.det_mul, h2,
    Matrix.det_one, mul_one]

theorem det_diag_false {n : ℕ} (d : grp n False) (hd : d.val.val.IsDiag) : d.val.val.det = 1 := by
  rw [← hd.diagonal_diag, Matrix.det_diagonal]
  rw [(Fintype.prod_equiv (ArtinGaloisProofs.ClassFunctionDegree.signedIndexEquiv n) (fun u => d.val.val.diag (ArtinGaloisProofs.ClassFunctionDegree.signedIndexEquiv n u))
    (fun a => d.val.val.diag a) (fun _ => rfl)).symm]
  simp only [Fintype.prod_option, Fintype.prod_prod_type_right, Fintype.prod_bool, Matrix.diag_apply]
  change d.val.val 0 0 * ∏ i, (d.val.val (ArtinGaloisProofs.ClassFunctionDegree.enc n (some (true, i))) (ArtinGaloisProofs.ClassFunctionDegree.enc n (some (true, i))) *
    d.val.val (ArtinGaloisProofs.ClassFunctionDegree.enc n (some (false, i))) (ArtinGaloisProofs.ClassFunctionDegree.enc n (some (false, i)))) = 1
  rw [ArtinGaloisProofs.ClassFunctionDegree.symplectic_apply_zero_zero n d hd, one_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [mul_comm]
  exact ArtinGaloisProofs.ClassFunctionDegree.symplectic_diag_pair_mul n d hd i

theorem det_one {n : ℕ} {sp : Prop} (z : grp n sp) : z.val.val.det = 1 := by
  by_cases hsp : sp
  · have h : z.val ∈ grp n sp := z.2
    rw [← Subgroup.mem_carrier] at h
    simp only [grp] at h
    rw [Set.mem_ofPred_eq, if_pos hsp] at h
    exact h
  · obtain rfl : sp = False := eq_false hsp
    obtain ⟨a, ha⟩ := torus z
    rw [← det_conj a z]
    exact det_diag_false _ ha

theorem eig {n : ℕ} {sp : Prop} (z : grp n sp) (ζ : ℂ) (hζ : ζ ≠ 0) :
    ∃ ts : Multiset ℂ, ts.card = 2 * n + 1 ∧ (∀ y ∈ ts, y ≠ 0) ∧ ts.prod = ζ ^ (2 * n + 1) ∧
      ∀ m : ℕ, ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum ts m = ((ζ • z.val.val) ^ m).trace := by
  obtain ⟨a, ha⟩ := torus z
  have hdet : ∏ i, (a * z * a⁻¹).val.val i i = 1 := by
    have h := det_one (a * z * a⁻¹)
    rw [← ha.diagonal_diag, Matrix.det_diagonal] at h
    exact h
  refine ⟨Finset.univ.val.map fun i => ζ * (a * z * a⁻¹).val.val i i, ?_, ?_, ?_, ?_⟩
  · simp
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hy
    exact mul_ne_zero hζ (ArtinGaloisProofs.ClassFunctionDegree.diag_ne (a * z * a⁻¹).val ha i)
  · rw [Finset.prod_map_val, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hdet, mul_one]
  · intro m
    have htr : ((a * z * a⁻¹).val.val ^ m).trace = ∑ i, (a * z * a⁻¹).val.val i i ^ m := by
      conv_lhs => rw [← ha.diagonal_diag]
      rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
      rfl
    unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum
    rw [Multiset.map_map, Finset.sum_map_val, smul_pow, Matrix.trace_smul, ← tr_conj a z m, htr, smul_eq_mul,
      Finset.mul_sum]
    simp only [Function.comp_apply, mul_pow]

theorem unramifiedPowerSums_congr {x : LocalCorrespondence.LF} {N : ℕ} {τ : LocalCorrespondence.Irr x N} {p p' : ℕ → ℂ} (h : ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ p)
    (hp : ∀ m, 0 < m → p m = p' m) : ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ p' := by
  intro a ε rr hL
  obtain ⟨h1, h2⟩ := h a ε rr hL
  exact ⟨h1, fun w m hw hm => (h2 w m hw hm).trans (hp m hm)⟩

theorem cont_choose {X : Type} [TopologicalSpace X] {P : X → ℂ → Prop} {F : X → ℂ} (hF : Continuous F)
    (hP : ∀ t, P t (F t)) (h : (∀ t y, P t y → y = F t) ∨ ∀ t y, P t y) :
    Continuous fun t => if hy : ∃ y, P t y then hy.choose else 1 := by
  rcases h with h | h
  · have e : (fun t => if hy : ∃ y, P t y then hy.choose else (1 : ℂ)) = F := by
      funext t
      rw [dif_pos ⟨F t, hP t⟩]
      exact h t _ (Exists.choose_spec (p := P t) _)
    rw [e]; exact hF
  · have key : ∀ Q : ℂ → Prop, Q = (fun _ => True) →
        (if hy : ∃ y, Q y then hy.choose else (1 : ℂ)) = if hy : ∃ y : ℂ, True then hy.choose else 1 := by
      rintro Q rfl; rfl
    have e : (fun t => if hy : ∃ y, P t y then hy.choose else (1 : ℂ)) =
        fun _ => if hy : ∃ y : ℂ, True then hy.choose else 1 := by
      funext t
      exact key (P t) (funext fun y => propext (iff_true_intro (h t y)))
    rw [e]; exact continuous_const

end ArtinGaloisProofs.UnramifiedEpsilonContinuity
