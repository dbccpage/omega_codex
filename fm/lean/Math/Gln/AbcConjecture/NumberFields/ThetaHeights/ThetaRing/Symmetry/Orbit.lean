module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Grading
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private def levelRoots (M : ℕ) : Finset ℂ := (Finset.range (8 * M ^ 2 + 1)).image (levelRoot M ^ ·)

private theorem levelRoot_pow_mem_levelRoots (M n : ℕ) : levelRoot M ^ n ∈ levelRoots M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    simp [levelRoot]
  · have hN : 8 * M ^ 2 ≠ 0 := by positivity
    have hζ : IsPrimitiveRoot (levelRoot M) (8 * M ^ 2) := by
      have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
      rw [levelRoot]
      convert h using 3
      push_cast
      ring
    refine Finset.mem_image.2 ⟨n % (8 * M ^ 2), Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.mod_lt n (Nat.pos_of_ne_zero hN)
      omega
    · conv_rhs => rw [← Nat.mod_add_div n (8 * M ^ 2), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem levelRoot_pow_smul_mem {M : ℕ} (n : ℕ) {F : BaseRing g} (hF : F ∈ modularRing g M) :
    levelRoot M ^ n • F ∈ modularRing g M := by
  rw [Algebra.smul_def, map_pow]
  exact mul_mem (pow_mem (levelRoot_mem_modularRing M) n) hF

private theorem exists_finset_of_levelRoot_pow {M : ℕ} {F : BaseRing g} (T : Finset (BaseRing g))
    (hT : ∀ G ∈ T, G ∈ modularRing g M)
    (h : ∀ Γ : ThetaSymmetry g M, ∃ G ∈ T, ∃ n : ℕ, F = levelRoot M ^ n • Γ.pullback G) :
    ∃ S : Finset (BaseRing g), (∀ G ∈ S, G ∈ modularRing g M) ∧
      ∀ Γ : ThetaSymmetry g M, ∃ G ∈ S, Γ.pullback G = F := by
  classical
  refine ⟨(levelRoots M ×ˢ T).image fun p => p.1 • p.2, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨c, H⟩, hp, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hc, hH⟩ := Finset.mem_product.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact levelRoot_pow_smul_mem k (hT H hH)
  · obtain ⟨G, hG, n, rfl⟩ := h Γ
    refine ⟨levelRoot M ^ n • G, Finset.mem_image.2 ⟨(levelRoot M ^ n, G), ?_, rfl⟩, map_smul _ _ _⟩
    exact Finset.mem_product.2 ⟨levelRoot_pow_mem_levelRoots M n, hG⟩

private theorem modularJacobian_smul_rows (c : BaseIndex g → ℂ) (F : BaseIndex g → BaseRing g) :
    modularJacobian (fun s => c s • F s) = (∏ s, c s) • modularJacobian F := by
  have h : smoothRing.jacobian (fun s => c s • F s) =
      algebraMap ℂ (BaseRing g) (∏ s, c s) * smoothRing.jacobian F := by
    unfold smoothRing.jacobian
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold modularJacobian
  rw [h]
  simp only [Algebra.smul_def]
  ring

private theorem exists_finset_image₂ {M : ℕ} {F G : BaseRing g} (op : BaseRing g → BaseRing g → BaseRing g)
    (hop : ∀ A B, A ∈ modularRing g M → B ∈ modularRing g M → op A B ∈ modularRing g M)
    (hΓ : ∀ (Γ : ThetaSymmetry g M) A B, Γ.pullback (op A B) = op (Γ.pullback A) (Γ.pullback B))
    (hF : ∃ S : Finset (BaseRing g), (∀ G ∈ S, G ∈ modularRing g M) ∧
      ∀ Γ : ThetaSymmetry g M, ∃ G ∈ S, Γ.pullback G = F)
    (hG : ∃ S : Finset (BaseRing g), (∀ H ∈ S, H ∈ modularRing g M) ∧
      ∀ Γ : ThetaSymmetry g M, ∃ H ∈ S, Γ.pullback H = G) :
    ∃ S : Finset (BaseRing g), (∀ H ∈ S, H ∈ modularRing g M) ∧
      ∀ Γ : ThetaSymmetry g M, ∃ H ∈ S, Γ.pullback H = op F G := by
  classical
  obtain ⟨SF, hSF, hF⟩ := hF
  obtain ⟨SG, hSG, hG⟩ := hG
  refine ⟨(SF ×ˢ SG).image fun p => op p.1 p.2, fun H hH => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨A, B⟩, hp, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
    exact hop A B (hSF A hA) (hSG B hB)
  · obtain ⟨A, hA, hAF⟩ := hF Γ
    obtain ⟨B, hB, hBG⟩ := hG Γ
    refine ⟨op A B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, rfl⟩, ?_⟩
    rw [hΓ, hAF, hBG]
theorem exists_finset_pullback_eq {M : ℕ} {F : BaseRing g} (hF : F ∈ modularRing g M) :
    ∃ S : Finset (BaseRing g), (∀ G ∈ S, G ∈ modularRing g M) ∧
      ∀ Γ : ThetaSymmetry g M, ∃ G ∈ S, Γ.pullback G = F := by
  classical
  refine modularRing_induction (p := fun F => ∃ S : Finset (BaseRing g), (∀ G ∈ S, G ∈ modularRing g M) ∧
      ∀ Γ : ThetaSymmetry g M, ∃ G ∈ S, Γ.pullback G = F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · refine ⟨{algebraMap ℂ (BaseRing g) (levelRoot M)}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _,
      Γ.pullback.commutes _⟩⟩
    rw [Finset.mem_singleton.1 hG]
    exact levelRoot_mem_modularRing M
  · intro q
    refine ⟨{algebraMap ℚ (BaseRing g) q}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hG]
      exact Subalgebra.algebraMap_mem _ q
    · exact RingHom.congr_fun (RingHom.ext_rat (Γ.pullback.toRingHom.comp (algebraMap ℚ (BaseRing g)))
        (algebraMap ℚ (BaseRing g))) q
  · intro c
    refine exists_finset_of_levelRoot_pow (Finset.univ.image (thetaNull M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hG
      exact thetaNull_mem_modularRing M b
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm c)), _, Γ.thetaNull_eq c⟩
  · intro E
    refine exists_finset_of_levelRoot_pow (Finset.univ.image (gradientForm M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hG
      exact gradientForm_mem_modularRing M E'
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm ∘ E)), _, Γ.gradientForm_eq E⟩
  · intro F G hF hG hpF hpG
    exact exists_finset_image₂ (· + ·) (fun _ _ => add_mem) (fun Γ => map_add Γ.pullback) hpF hpG
  · intro F G hF hG hpF hpG
    exact exists_finset_image₂ (· * ·) (fun _ _ => mul_mem) (fun Γ => map_mul Γ.pullback) hpF hpG
  · intro F hF hpF f i
    obtain ⟨SF, hSF, hFS⟩ := hpF
    refine exists_finset_of_levelRoot_pow ((Finset.univ ×ˢ SF).image fun p : Frame g M × BaseRing g =>
      modularJacobian (Function.update (fun s => thetaNull M (p.1 s)) i p.2)) ?_ fun Γ => ?_
    · intro H hH
      obtain ⟨⟨f', G⟩, hp, rfl⟩ := Finset.mem_image.1 hH
      exact modularJacobian_mem_modularRing (hSF G (Finset.mem_product.1 hp).2) f' i
    · obtain ⟨G, hG, hGF⟩ := hFS Γ
      refine ⟨_, Finset.mem_image.2 ⟨(Γ.perm ∘ f, G), Finset.mem_product.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩,
        ∑ s, Function.update (fun s => Γ.exponent (f s)) i 0 s + Γ.volumeExponent, ?_⟩
      have hrow : Function.update (fun s => thetaNull M (f s)) i F = fun s =>
          levelRoot M ^ Function.update (fun s => Γ.exponent (f s)) i 0 s •
            Γ.pullback (Function.update (fun s => thetaNull M ((Γ.perm ∘ f) s)) i G s) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [hGF]
        · simp only [Function.update_of_ne hs, Function.comp_apply]
          exact Γ.thetaNull_eq (f s)
      rw [hrow, modularJacobian_smul_rows, Γ.modularJacobian_pullback, smul_smul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]

end AbcNumberFields.ThetaHeights
