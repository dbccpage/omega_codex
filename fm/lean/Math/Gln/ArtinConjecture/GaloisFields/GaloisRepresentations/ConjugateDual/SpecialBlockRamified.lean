import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.SpecialBlockUnramified
set_option autoImplicit false
open Module Polynomial Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section sp
variable {x : LocalCorrespondence.LF} {m n k : ℕ} {W : WD x m} {U : WD x n} {j : Matrix (Fin n) (Fin m) ℂ}

theorem RF_eq_zero_of_invN_eq_bot {p : ℕ} (V : WD x p) (h : V.inertiaInvariantsKerMonodromy = ⊥) (Φ : x.W) : InertiaInvariantFrobeniusRoots V Φ = 0 := by
  unfold InertiaInvariantFrobeniusRoots
  have hf : finrank ℂ V.inertiaInvariantsKerMonodromy = 0 := by rw [h]; exact finrank_bot ℂ _
  have hm := LinearMap.charpoly_monic ((V.ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ))
  have hd := LinearMap.charpoly_natDegree ((V.ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ))
  rw [hf] at hd
  have e := Polynomial.eq_one_of_monic_natDegree_zero hm hd
  exact (congrArg Polynomial.roots e).trans Polynomial.roots_one

theorem avg_zero {p : ℕ} (V : WD x p) (hinv : V.inv = ⊥) (z : Fin p → ℂ)
    (hz : ∀ i, LocalCorrespondence.LF.deg i = 0 → (V.ρ i)ᵀ *ᵥ z = z) : z = 0 := by
  let S := (ArtinGaloisProofs.SmallParameterLocalFactorBounds.finite_inertia V).toFinset
  have memS : ∀ A, A ∈ S ↔ ∃ w : x.W, LocalCorrespondence.LF.deg w = 0 ∧ V.ρ w = A := fun A => by simp [S]
  let P : Matrix (Fin p) (Fin p) ℂ := ∑ A ∈ S, A
  have hP : ∀ b, P *ᵥ b = 0 := fun b => by
    have : P *ᵥ b ∈ V.inv := by
      rw [mem_inv_iff]
      intro i hi
      rw [Matrix.mulVec_mulVec]
      congr 1
      show V.ρ i * ∑ A ∈ S, A = ∑ A ∈ S, A
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun A => V.ρ i * A) (fun A => V.ρ i⁻¹ * A) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro A hA
        obtain ⟨w, hw, rfl⟩ := (memS A).1 hA
        exact (memS _).2 ⟨i * w, by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, hi, hw, add_zero], map_mul _ _ _⟩
      · intro A hA
        obtain ⟨w, hw, rfl⟩ := (memS A).1 hA
        exact (memS _).2 ⟨i⁻¹ * w, by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, deg_inv, hi, hw, neg_zero, add_zero], map_mul _ _ _⟩
      · intro A _
        rw [← Matrix.mul_assoc, rho_inv_mul, Matrix.one_mul]
      · intro A _
        rw [← Matrix.mul_assoc, rho_mul_inv, Matrix.one_mul]
    rw [hinv] at this
    exact this
  have h1 : (1 : Matrix (Fin p) (Fin p) ℂ) ∈ S := (memS 1).2 ⟨1, by simp [LocalCorrespondence.LF.deg], map_one _⟩
  have hS : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨_, h1⟩)
  refine dotProduct_eq_zero _ fun b => ?_
  have e : z ⬝ᵥ (P *ᵥ b) = (S.card : ℂ) * (z ⬝ᵥ b) := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨w, hw, rfl⟩ := (memS A).1 hA
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hz w hw]
    simp
  rw [hP, dotProduct_zero] at e
  exact (mul_eq_zero.1 e.symm).resolve_left hS

theorem RF_dualWD_eq_map_star_of_ramified_block (hW : W.Irr) (hρ : ∀ w, U.ρ w * j = LocalCorrespondence.LF.nrm (-k / 2) w • (j * W.ρ w))
    (htop : U.N ^ (k + 1) * j = 0) (hb : Function.Bijective (ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb U j k))
    (hWr : ¬ ∀ w, LocalCorrespondence.LF.deg w = 0 → W.ρ w = 1) (Φ : x.W) : InertiaInvariantFrobeniusRoots (dualWeilDeligne₃ U) Φ = (InertiaInvariantFrobeniusRoots U Φ).map star := by
  have hst : ∀ w', ∀ y ∈ W.inv, W.ρ w' *ᵥ y ∈ W.inv := fun w' y hy => by
    rw [mem_inv_iff] at hy ⊢
    intro i hi
    have e : i * w' = w' * (w'⁻¹ * i * w') := by group
    have hd : LocalCorrespondence.LF.deg (w'⁻¹ * i * w') = 0 := by
      rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, deg_inv, hi]; ring
    rw [Matrix.mulVec_mulVec, ← map_mul, e, map_mul, ← Matrix.mulVec_mulVec, hy _ hd]
  have hinvW : W.inv = ⊥ := by
    rcases hW.2 _ hst with h | h
    · exact h
    · exfalso
      refine hWr fun w hw => rho_eq_one_of fun y => ?_
      have : y ∈ W.inv := by rw [h]; trivial
      exact (mem_inv_iff W y).1 this w hw
  have hU : U.inertiaInvariantsKerMonodromy = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    obtain ⟨a, rfl⟩ := hb.2 y
    have ha : ∀ l, a l = 0 := fun l => by
      have : a l ∈ W.inv := by
        rw [mem_inv_iff]
        intro i hi
        have := ((mem_inertiaInvariants_ker_iff U _).1 hy).1 i hi
        rw [rho_mulVec_comb hρ hi] at this
        exact congrFun (hb.1 this) l
      rw [hinvW] at this
      exact this
    rw [show a = 0 from funext ha, map_zero]
  have hD : (dualWeilDeligne₃ U).inertiaInvariantsKerMonodromy = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    obtain ⟨h1, h2⟩ := (mem_inertiaInvariants_ker_iff _ y).1 hy
    have hN : (U.N)ᵀ *ᵥ y = 0 := by
      have e : (dualWeilDeligne₃ U).N *ᵥ y = -((U.N)ᵀ *ᵥ y) := by
        show -(U.N)ᵀ *ᵥ y = _
        rw [Matrix.neg_mulVec]
      rw [e, neg_eq_zero] at h2
      exact h2
    have hz : jᵀ *ᵥ y = 0 := by
      refine avg_zero W hinvW _ fun i hi => ?_
      have hy' : (U.ρ i)ᵀ *ᵥ y = y := by
        have := h1 i⁻¹ (by rw [deg_inv, hi, neg_zero])
        simpa [dualWeilDeligne₃] using this
      have e : j * W.ρ i = U.ρ i * j := by rw [hρ i, nrm_deg0 _ hi, one_smul]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, e, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hy']
    rw [← bottomFunctional_transpose_mulVec_of_ker_monodromy hb htop hN, hz, Matrix.mulVec_zero]
  rw [RF_eq_zero_of_invN_eq_bot _ hD, RF_eq_zero_of_invN_eq_bot _ hU, Multiset.map_zero]

theorem RF_dualWD_eq_map_star_of_essSquareIntegrable {U : WD x n} (hU : U.IsEssentiallyDiscreteParameter 0) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    InertiaInvariantFrobeniusRoots (dualWeilDeligne₃ U) Φ = (InertiaInvariantFrobeniusRoots U Φ).map star := by
  obtain ⟨⟨m, k, W, hW, hn, j, hsp, hρ⟩, hdet⟩ := hU
  have htop := ArtinGaloisProofs.SmallParameterLocalFactorBounds.monodromy_pow_mul_eq_zero hW hn hρ
  have hb := ArtinGaloisProofs.SmallParameterLocalFactorBounds.comb_bij hn hsp htop
  by_cases hWu : ∀ w, LocalCorrespondence.LF.deg w = 0 → W.ρ w = 1
  · have hd : ‖(W.ρ Φ).det‖ = 1 :=
      ArtinGaloisProofs.SmallParameterLocalFactorBounds.norm_det_base hW hn hb hρ Φ hΦ (by rw [hdet, ArtinGaloisProofs.SmallParameterLocalFactorBounds.norm_nrm]; simp)
    exact RF_dualWD_eq_map_star_of_unramified_block hW hρ htop hb hWu hΦ hd
  · exact RF_dualWD_eq_map_star_of_ramified_block hW hρ htop hb hWu Φ

end sp

theorem star_nrm {x : LocalCorrespondence.LF} (t : ℝ) (w : x.W) : star (LocalCorrespondence.LF.nrm (-(t : ℂ)) w) = LocalCorrespondence.LF.nrm (-(t : ℂ)) w := by
  rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, nrm_real, Complex.star_def, Complex.conj_ofReal]

theorem dualRootsConjugateOfSmall_holds : DualRootsConjugateOfSmall := by
  intro x n U hU Φ hΦ
  obtain ⟨k, d, V, t, hV, h1, h2⟩ := hU
  rw [RF_eq_sum_of_isSum (isSum_dual h1) Φ, RF_eq_sum_of_isSum h2 Φ]
  have hmap : ∀ s : Fin k → Multiset ℂ, (∑ i, s i).map star = ∑ i, (s i).map star := fun s => by
    show Multiset.mapAddMonoidHom (star : ℂ → ℂ) (∑ i, s i) = ∑ i, Multiset.mapAddMonoidHom (star : ℂ → ℂ) (s i)
    exact map_sum _ _ _
  rw [hmap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RF_dualWD_eq_map_star_of_essSquareIntegrable (hV i).1 hΦ, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun μ _ => ?_
  simp only [Function.comp_apply, star_mul', star_nrm]

end ArtinGaloisProofs.a12_b41
