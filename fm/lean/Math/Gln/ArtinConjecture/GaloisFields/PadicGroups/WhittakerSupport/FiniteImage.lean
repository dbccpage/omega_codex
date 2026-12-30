import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.IntegralUnipotent
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem fin_img (L : Lam x n) : (L.ρ '' IntegralUnitriangularSet x n).Finite := by
  obtain ⟨ϖ, mL, hϖ, hsm⟩ := L.smooth
  set ε : ℝ := ‖(ϖ : x.K)‖ ^ mL with hεdef
  have hε : 0 < ε := pow_pos (norm_pos_iff.2 ϖ.ne_zero) _
  have hε1 : ε ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_unif_lt hϖ).le
  obtain ⟨tt, htt, hcov⟩ := Metric.totallyBounded_iff.1 (SymplecticTransfer.isCompact_int x.v).totallyBounded ε hε
  have happ : ∀ y : x.K, ∃ τ : x.K, ‖y‖ ≤ 1 → τ ∈ tt ∧ ‖y - τ‖ < ε := fun y => by
    by_cases hy : ‖y‖ ≤ 1
    · have := hcov (show y ∈ {z : x.K | ‖z‖ ≤ 1} from hy)
      rw [Set.mem_iUnion₂] at this
      obtain ⟨τ, hτ, hb⟩ := this
      exact ⟨τ, fun _ => ⟨hτ, by rwa [Metric.mem_ball, dist_eq_norm] at hb⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose τ hτ using happ
  set T' : Set x.K := tt ∪ {0, 1}
  have hT' : T'.Finite := htt.union (Set.toFinite _)
  set MS : Set (Matrix (Fin n) (Fin n) x.K) := {M | ∀ i j, M i j ∈ T'}
  have hMS : MS.Finite := by
    have := hT'.to_subtype
    exact (Set.finite_range (fun f : Fin n → Fin n → T' => (Matrix.of fun i j => (f i j : x.K)))).subset
      (fun M hM => ⟨fun i j => ⟨M i j, hM i j⟩, Matrix.ext fun i j => rfl⟩)
  set GS : Set (x.G n) := {g | g.val ∈ MS}
  have hGS : GS.Finite := hMS.preimage (fun a _ b _ h => Units.ext h)
  refine (hGS.image L.ρ).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  let M : Matrix (Fin n) (Fin n) x.K := fun i j => if i < j then τ (k.val i j) else k.val i j
  have hMb : M.BlockTriangular id := fun i j hij => by
    show (if i < j then τ (k.val i j) else k.val i j) = 0
    have hn : ¬ i < j := not_lt.2 (le_of_lt hij)
    simp only [hn, if_false]; exact hk.1 hij
  have hMd : ∀ i, M i i = 1 := fun i => by simp only [M, lt_irrefl, if_false]; exact hk.2.1 i
  have hMdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hMb]; exact Finset.prod_eq_one fun i _ => hMd i
  let g' : x.G n := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hMdet]; exact one_ne_zero)
  have hg'v : g'.val = M := rfl
  have hMi : ∀ i j, ‖M i j‖ ≤ 1 := fun i j => by
    simp only [M]; split_ifs with h
    · have h1 := hτ _ (hk.2.2 i j)
      have : τ (k.val i j) = k.val i j - (k.val i j - τ (k.val i j)) := by ring
      rw [this]; exact SymplecticTransfer.norm_sub_le_of_le_local (hk.2.2 i j) (le_trans h1.2.le hε1)
    · exact hk.2.2 i j
  have hg' : g' ∈ IntegralUnitriangularSet x n := ⟨hMb, hMd, hMi⟩
  refine ⟨g', fun i j => ?_, ?_⟩
  · show M i j ∈ T'
    simp only [M, T', Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs with h
    · exact Or.inl (hτ _ (hk.2.2 i j)).1
    · right
      by_cases hij : i = j
      · subst hij; right; exact hk.2.1 i
      · left; exact hk.1 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hij))
  · have hkK := mem_integralLinearSubgroup_of_integralUnitriangular hk
    have hg'K := mem_integralLinearSubgroup_of_integralUnitriangular hg'
    set Z : Matrix (Fin n) (Fin n) x.K := (((ϖ : x.K) ^ mL)⁻¹) • (k.val - M) with hZdef
    have hZ : ∀ i j, ‖Z i j‖ ≤ 1 := by
      intro i j
      simp only [Z, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow]
      simp only [M]; split_ifs with h
      · have := (hτ _ (hk.2.2 i j)).2
        rw [inv_mul_le_iff₀ hε, mul_one]; exact this.le
      · simp
    have hW := int_mul (SymplecticTransfer.mem_integralGLSubgroup.1 hg'K).2 hZ
    have hin : InCongruenceSubgroup₂ ϖ mL (lift _ hW) (g'⁻¹ * k) := by
      unfold InCongruenceSubgroup₂; rw [lift_map, Units.val_mul]
      have hk' : k.val = M + ((ϖ : x.K) ^ mL) • Z := by
        rw [hZdef, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ϖ.ne_zero), one_smul, add_sub_cancel]
      rw [hk', Matrix.mul_add, ← hg'v, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_smul]
    have hρ1 := hsm _ _ hin
    show L.ρ g' = L.ρ k
    calc L.ρ g' = L.ρ g' ∘ₗ L.ρ (g'⁻¹ * k) := by rw [hρ1, LinearMap.comp_id]
      _ = L.ρ (g' * (g'⁻¹ * k)) := (L.mul g' (mem_centreCompact_of_mem_integralLinearSubgroup hg'K) _ (mem_centreCompact_of_mem_integralLinearSubgroup (mul_mem (inv_mem hg'K) hkK))).symm
      _ = L.ρ k := by rw [mul_inv_cancel_left]

end ArtinGaloisProofs.TorusConjugationUnipotent
