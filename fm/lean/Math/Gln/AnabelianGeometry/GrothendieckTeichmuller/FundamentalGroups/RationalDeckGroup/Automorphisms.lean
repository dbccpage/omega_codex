import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Matrix
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem affine_mul_affine (g h : M2) (t s : Fin 2 → ProfiniteIntegerRing₂) : aff g t * aff h s = aff (g * h) (t ᵥ* h + s) := by
  unfold aff
  rw [fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · ext i j : 2
    simp [Matrix.mul_apply, vecMul, dotProduct]
  · simp

private theorem eq_of_affine_eq {g h : M2} {t s : Fin 2 → ProfiniteIntegerRing₂} (H : aff g t = aff h s) : g = h ∧ t = s := by
  obtain ⟨h1, -, h2, -⟩ := fromBlocks_inj.1 H
  exact ⟨h1, funext fun j => congrFun (congrFun h2 ()) j⟩

private theorem two_smul_cancel_vec {a b : Fin 2 → ProfiniteIntegerRing₂} (h : 2 • a = 2 • b) : a = b := by
  funext n p
  have := congrFun (congrFun h n) p
  simpa using this

private theorem profiniteMatrix_neg_one_ne_one : (-1 : M2) ≠ 1 := by
  intro h
  have := congrFun (congrFun (congrFun h 0) 0) ⟨2, Nat.prime_two⟩
  simp only [Matrix.neg_apply, one_apply_eq] at this
  change (-1 : ℤ_[2]) = 1 at this
  norm_num at this

private theorem translation_mem_affine (s : Fin 2 → ProfiniteIntegerRing₂) : aff 1 (2 • s) ∈ RaO := ⟨1, s, by simp⟩
private theorem reflection_mem_affine (s : Fin 2 → ProfiniteIntegerRing₂) : aff (-1) (2 • s) ∈ RaO := ⟨-1, s, by simp⟩
private theorem eq_affine_one_or_affine_neg_one {ω : M3} (h : ω ∈ RaO) : ∃ s : Fin 2 → ProfiniteIntegerRing₂, ω = aff 1 (2 • s) ∨ ω = aff (-1) (2 • s) := by
  obtain ⟨u, s, rfl⟩ := h
  refine ⟨s, ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem aff_neg_one_mul_aff_neg_one (p q : Fin 2 → ProfiniteIntegerRing₂) : aff (-1) (2 • p) * aff (-1) (2 • q) = aff 1 (2 • (q - p)) := by
  rw [affine_mul_affine]
  congr 1
  · simp
  · rw [vecMul_neg, vecMul_one, smul_sub]; abel

private theorem map_smul_of_continuous_addMonoidHom (D : (Fin 2 → ProfiniteIntegerRing₂) →+ (Fin 2 → ProfiniteIntegerRing₂)) (hD : Continuous D) (a : ProfiniteIntegerRing₂) (s : Fin 2 → ProfiniteIntegerRing₂) :
    D (a • s) = a • D s := by
  refine denseRange_intCast_profinite.induction_on (p := fun a : ProfiniteIntegerRing₂ => D (a • s) = a • D s) a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun n => ?_
  simp only [Int.cast_smul_eq_zsmul, map_zsmul]

theorem exists_affine_intertwining (φ : M3 → M3) (hc : ContinuousOn φ RaO) (hm : ∀ a ∈ RaO, ∀ b ∈ RaO, φ (a * b) = φ a * φ b)
    (hs : Set.SurjOn φ RaO RaO) (hr : ∀ p : Fin 2 → ProfiniteIntegerRing₂, ∃ p' : Fin 2 → ProfiniteIntegerRing₂, (∀ n, (2 : ProfiniteIntegerRing₂) ∣ p' n - p n) ∧
      φ (aff (-1) (2 • p)) = aff (-1) (2 • p')) :
    ∃ (g : M2) (t : Fin 2 → ProfiniteIntegerRing₂), IsUnit g ∧ IsIdentityModTwo g ∧ ∀ ω ∈ RaO, aff g (2 • t) * φ ω = ω * aff g (2 • t) := by
  choose f hf2 hf using hr
  have hT : ∀ s, φ (aff 1 (2 • s)) = aff 1 (2 • (f s - f 0)) := fun s => by
    have := hm _ (reflection_mem_affine 0) _ (reflection_mem_affine s)
    rwa [aff_neg_one_mul_aff_neg_one, hf, hf, aff_neg_one_mul_aff_neg_one, sub_zero] at this
  let D : (Fin 2 → ProfiniteIntegerRing₂) →+ (Fin 2 → ProfiniteIntegerRing₂) := AddMonoidHom.mk' (fun s => 2 • (f s - f 0)) fun a b => by
    have := hm _ (translation_mem_affine a) _ (translation_mem_affine b)
    rw [affine_mul_affine, mul_one, vecMul_one, ← smul_add, hT, hT, hT, affine_mul_affine, vecMul_one] at this
    exact (eq_of_affine_eq this).2
  have hDe : ∀ s, D s = 2 • (f s - f 0) := fun _ => rfl
  have hD : Continuous D := by
    have h1 : Continuous fun s : Fin 2 → ProfiniteIntegerRing₂ => aff 1 (2 • s) :=
      Continuous.matrix_fromBlocks continuous_const continuous_const
        (continuous_pi fun _ => continuous_const_smul (2 : ℕ)) continuous_const
    have h2 := hc.comp_continuous h1 translation_mem_affine
    refine continuous_pi fun j => ?_
    refine (h2.matrix_elem (.inr ()) (.inl j)).congr fun s => ?_
    simp only [Function.comp_apply, hT]
    rfl
  let g : M2 := of fun i => f (Pi.single i 1) - f 0
  have hg : ∀ s, f s - f 0 = s ᵥ* g := fun s => by
    apply two_smul_cancel_vec
    have e : s = s 0 • (Pi.single 0 1 : Fin 2 → ProfiniteIntegerRing₂) + s 1 • (Pi.single 1 1 : Fin 2 → ProfiniteIntegerRing₂) := by
      funext n; fin_cases n <;> simp
    rw [← hDe]
    conv_lhs => rw [e, map_add, map_smul_of_continuous_addMonoidHom D hD, map_smul_of_continuous_addMonoidHom D hD, hDe, hDe]
    funext n
    simp only [g, vecMul, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, of_apply, smul_eq_mul]
    simp only [nsmul_eq_mul]
    ring
  have hsur : ∀ s, ∃ r, r ᵥ* g = s := fun s => by
    obtain ⟨ω, hω, e⟩ := hs (translation_mem_affine s)
    obtain ⟨r, rfl | rfl⟩ := eq_affine_one_or_affine_neg_one hω
    · rw [hT, hg] at e
      exact ⟨r, two_smul_cancel_vec (eq_of_affine_eq e).2⟩
    · rw [hf] at e
      exact (profiniteMatrix_neg_one_ne_one (eq_of_affine_eq e).1).elim
  choose t ht using hf2 0
  have h0 : f 0 = 2 • t := by
    funext n
    have := ht n
    simpa using this
  refine ⟨g, t, vecMul_surjective_iff_isUnit.1 hsur, fun i j => ?_, fun ω hω => ?_⟩
  · have := dvd_sub (hf2 (Pi.single i 1) j) (hf2 0 j)
    convert this using 1
    simp only [g, of_apply, Pi.sub_apply, Pi.zero_apply, Matrix.one_apply, Pi.single_apply, eq_comm (a := j)]
    ring
  · obtain ⟨r, rfl | rfl⟩ := eq_affine_one_or_affine_neg_one hω
    · rw [hT, hg, affine_mul_affine, affine_mul_affine, mul_one, one_mul, vecMul_one, smul_vecMul, add_comm]
    · rw [hf, affine_mul_affine, affine_mul_affine, vecMul_neg, vecMul_one, smul_vecMul, ← hg, h0]
      congr 1
      · simp
      · module

end PadicSections.GrothendieckTeichmullerTheory.R
