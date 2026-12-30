import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.MatrixHomotopy
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam

section field
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {T e : Module.End K V}

theorem exists_eigenvector_of_generalised (he : ∀ z, e (T z) = T (e z)) {a : K} : ∀ (k : ℕ) (w : V), w ≠ 0 → e w = w → ((T - a • 1) ^ k) w = 0 →
    ∃ z, z ≠ 0 ∧ T z = a • z ∧ e z = z
  | 0, w, hw, _, h => absurd h (by simpa using hw)
  | k + 1, w, hw, hew, h => by
    by_cases h1 : (T - a • 1) w = 0
    · exact ⟨w, hw, by simpa [sub_eq_zero] using h1, hew⟩
    · refine exists_eigenvector_of_generalised he k _ h1 ?_ (by rw [← Module.End.mul_apply, ← pow_succ]; exact h)
      simp [map_sub, he, hew]

theorem part_eq [FiniteDimensional K V] [IsAlgClosed K] (he : ∀ z, e (T z) = T (e z)) (hee : ∀ z, e (e z) = e z) (p : K → Prop)
    (h1 : ∀ a z, z ≠ 0 → T z = a • z → e z = z → p a) (h0 : ∀ a z, z ≠ 0 → T z = a • z → e z = 0 → ¬ p a) :
    (⨆ a : {a : K // p a}, T.maxGenEigenspace a.1) = LinearMap.range e := by
  have hce : ∀ a : K, Commute e (T - a • (1 : Module.End K V)) := fun a => LinearMap.ext fun z => by
    simp [map_sub, he]
  have hmem : ∀ a z, z ∈ T.maxGenEigenspace a → e z ∈ T.maxGenEigenspace a := by
    intro a z hz
    rw [Module.End.mem_maxGenEigenspace] at hz ⊢
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, by rw [← Module.End.mul_apply, ← ((hce a).pow_right k).eq, Module.End.mul_apply, hk, map_zero]⟩
  apply le_antisymm
  · refine iSup_le fun a z hz => ⟨z, ?_⟩
    by_contra hne
    have hw : z - e z ≠ 0 := sub_ne_zero.2 fun h => hne h.symm
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (Submodule.sub_mem _ hz (hmem a.1 z hz))
    obtain ⟨y, hy, hTy, hey⟩ := exists_eigenvector_of_generalised (e := 1 - e) (T := T) (fun z => by simp [map_sub, he]) k _ hw
      (by simp [map_sub, hee]) hk
    exact h0 a.1 y hy hTy (by simpa using hey) a.2
  · rw [LinearMap.range_eq_map, ← Module.End.iSup_maxGenEigenspace_eq_top T, Submodule.map_iSup]
    refine iSup_le fun a => ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hz0 : e z = 0
    · rw [hz0]; exact zero_mem _
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (hmem a z hz)
    obtain ⟨y, hy, hTy, hey⟩ := exists_eigenvector_of_generalised he k _ hz0 (hee z) hk
    exact Submodule.mem_iSup_of_mem (⟨a, h1 a y hy hTy hey⟩ : {a : K // p a}) (hmem a z hz)

theorem range_mul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {P Q : Module.End R M} (hP : P * P = P)
    (hQ : Q * Q = Q) (h : P * Q = Q * P) : LinearMap.range (P * Q) = LinearMap.range P ⊓ LinearMap.range Q := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨Q z, rfl⟩, ⟨P z, (LinearMap.congr_fun h z).symm⟩⟩
  · rintro z ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩
    refine ⟨P u, ?_⟩
    rw [Module.End.mul_apply, ← hw, show Q (Q w) = Q w from LinearMap.congr_fun hQ w, hw]
    exact LinearMap.congr_fun hP u
end field

section bound
variable {Q : Type} [NormedField Q] [IsUltrametricDist Q]

theorem vec_bd {m n : ℕ} (M : Matrix (Fin m) (Fin n) Q) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i k, ‖M i k‖ ≤ r) (v : Fin n → Q) :
    ‖M *ᵥ v‖ ≤ r * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  show ‖∑ k, M i k * v k‖ ≤ r * ‖v‖
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hr

theorem eig_bd {c : ℕ → ℕ} {d : DifferentialFamily Q c} {M : EndomorphismFamily Q c} (hM : IsCM d d M) (i : ℕ) {r : ℝ} (hr : 0 < r)
    (h : ∀ p q, ‖M i p q‖ ≤ r) {a : Q} {z : MatrixComplexCohomology d i} (hz : z ≠ 0) (ha : cohomologyMapOfChainMap hM i z = a • z) : ‖a‖ ≤ r := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero Q hz
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (f ∘ₗ Submodule.mkQ ((Bd d i).comap (Cy d i).subtype))
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let v : ℕ → (Fin (c i) → Q) := fun k => (fun w => M i *ᵥ w)^[k] x.1
  have vs : ∀ k, v (k + 1) = M i *ᵥ v k := fun k => Function.iterate_succ_apply' (fun w => M i *ᵥ w) k x.1
  have hv : ∀ k, ∃ hk : v k ∈ Cy d i,
      (Submodule.Quotient.mk ⟨v k, hk⟩ : MatrixComplexCohomology d i) = a ^ k • Submodule.Quotient.mk x := by
    intro k
    induction k with
    | zero => exact ⟨x.2, by rw [pow_zero, one_smul]; rfl⟩
    | succ k ih =>
      obtain ⟨hk, e⟩ := ih
      refine ⟨by rw [vs]; exact mulVec_mem_matrixComplexCycles hM i _ hk, ?_⟩
      have h2 := congrArg (cohomologyMapOfChainMap hM i) e
      rw [map_smul, ha, cohomologyMap_mk₇, smul_smul, ← pow_succ] at h2
      rw [← h2]
      congr 1
      exact Subtype.ext (vs k)
  have hn : ∀ k, ‖v k‖ ≤ r ^ k * ‖x.1‖ := by
    intro k
    induction k with
    | zero => simp [v]
    | succ k ih =>
      rw [vs, pow_succ' r k, mul_assoc]
      exact (vec_bd _ hr.le h _).trans (mul_le_mul_of_nonneg_left ih hr.le)
  have hC : ∀ w : Fin (c i) → Q, ‖l w‖ ≤ (∑ p, ‖l (Pi.single p 1)‖) * ‖w‖ := by
    intro w
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w p) (norm_nonneg _)
  have hlv : ∀ k, l (v k) = a ^ k * f (Submodule.Quotient.mk x) := by
    intro k
    obtain ⟨hk, e⟩ := hv k
    have h3 := LinearMap.congr_fun hl ⟨v k, hk⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply] at h3
    rw [h3, e, map_smul, smul_eq_mul]
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ‖f (Submodule.Quotient.mk x)‖ := norm_pos_iff.2 hf
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (((∑ p, ‖l (Pi.single p 1)‖) * ‖x.1‖) / ‖f (Submodule.Quotient.mk x)‖)
    ((one_lt_div hr).2 hlt)
  rw [div_pow, div_lt_div_iff₀ hpos (pow_pos hr k)] at hk
  have h4 := (hC (v k)).trans (mul_le_mul_of_nonneg_left (hn k) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  rw [hlv, norm_mul, norm_pow] at h4
  nlinarith
end bound
end ArtinGaloisProofs.LimitComplexComparison
