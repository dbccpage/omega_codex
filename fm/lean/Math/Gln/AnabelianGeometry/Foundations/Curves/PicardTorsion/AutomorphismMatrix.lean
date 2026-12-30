import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AdditiveMapVector

noncomputable section
open Classical Matrix

namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B

section
variable {l : ℕ} [hl : Fact l.Prime] {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_matrix_of_addHom_killing_integral (T : PicardTorsionBasis l k F) (w : ℕ) (φ : (Fin w → ℚ_[l]) →+ Pic k F)
    (hφ : ∀ v, (∀ i, ‖v i‖ ≤ 1) → φ v = 0) :
    ∃ M : Matrix (Fin T.w) (Fin w) ℚ_[l], ∀ v, φ v = T.b (M *ᵥ v) := by
  have hcol : ∀ j : Fin w, ∃ m : Fin T.w → ℚ_[l], (∀ i, ‖m i‖ ≤ 1) ∧
      ∀ c, φ (Pi.single j c) = T.b (c • m) := by
    intro j
    obtain ⟨m, hm1, hm⟩ := exists_vector_of_addHom_killing_padicInt T (φ.comp (AddMonoidHom.single (fun _ => ℚ_[l]) j))
      (fun c hc => hφ _ (fun i => by
        by_cases h : i = j
        · subst h; simpa using hc
        · simp [h]))
    exact ⟨m, hm1, fun c => by simpa using hm c⟩
  choose m _ hm using hcol
  refine ⟨Matrix.of fun i j => m j i, fun v => ?_⟩
  have e1 : φ v = ∑ j, T.b (v j • m j) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]; simp only [hm]
  have e2 : (Matrix.of fun i j => m j i) *ᵥ v = ∑ j, v j • m j := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e1, e2, map_sum]

theorem matrix_eq_of_torsion_basis_mulVec_eq (T : PicardTorsionBasis l k F) {w : ℕ} (M M' : Matrix (Fin T.w) (Fin w) ℚ_[l])
    (h : ∀ v, T.b (M *ᵥ v) = T.b (M' *ᵥ v)) : M = M' := by
  ext i j
  rw [← sub_eq_zero]
  by_contra hne
  have hpos : 0 < ‖M i j - M' i j‖ := norm_pos_iff.2 hne
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (‖M i j - M' i j‖)⁻¹ (one_lt_prime_real₂ (l := l))
  have hz : T.b ((M - M') *ᵥ Pi.single j (((l : ℚ_[l]) ^ r)⁻¹)) = 0 := by
    rw [Matrix.sub_mulVec, map_sub, h, sub_self]
  have h1 := (T.ker _).1 hz i
  have ec : ((M - M') *ᵥ Pi.single j (((l : ℚ_[l]) ^ r)⁻¹)) i = (M i j - M' i j) * ((l : ℚ_[l]) ^ r)⁻¹ := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [ec] at h1
  rw [norm_mul, norm_inv, padic_norm_prime_pow₂, inv_inv] at h1
  have h0 : (0:ℝ) < (l:ℝ)^r := pow_pos (by linarith [one_lt_prime_real₂ (l := l)]) r
  have : (l:ℝ)^r ≤ (‖M i j - M' i j‖)⁻¹ := by
    rw [le_inv_comm₀ h0 hpos]
    calc ‖M i j - M' i j‖ = ‖M i j - M' i j‖ * (l:ℝ)^r * ((l:ℝ)^r)⁻¹ := by field_simp
      _ ≤ 1 * ((l:ℝ)^r)⁻¹ := by gcongr
      _ = ((l:ℝ)^r)⁻¹ := one_mul _
  linarith

theorem map_b_eq_b_matrix_mulVec (T : PicardTorsionBasis l k F) (f : Pic k F →+ Pic k F) :
    ∀ v, f (T.b v) = T.b ((epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] =>
      ∀ v, f (T.b v) = T.b (M *ᵥ v)) *ᵥ v) := by
  apply epsilon_spec (p := fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v))
  exact exists_matrix_of_addHom_killing_integral T T.w (f.comp T.b) (fun v hv => by simp [(T.ker v).2 hv])

theorem mt_eq_map_of_mulVec_spec (T : PicardTorsionBasis l k F) (f : Pic k F →+ Pic k F) (M : Matrix (Fin T.w) (Fin T.w) ℚ_[l])
    (hM : ∀ v, f (T.b v) = T.b (M *ᵥ v)) : T.mt f = M.map (algebraMap ℚ_[l] ℂ_[l]) := by
  unfold PicardTorsionBasis.mt
  congr 1
  exact matrix_eq_of_torsion_basis_mulVec_eq T _ _ (fun v => by rw [← map_b_eq_b_matrix_mulVec T f v, hM])

end

section
variable {l : ℕ} [hl : Fact l.Prime] {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mt_add₂ (T : PicardTorsionBasis l k F) (f f' : Pic k F →+ Pic k F) :
    T.mt (f + f') = T.mt f + T.mt f' := by
  set M := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v)
  set M' := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f' (T.b v) = T.b (M *ᵥ v)
  have h1 : T.mt f = M.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have h2 : T.mt f' = M'.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  rw [h1, h2, mt_eq_map_of_mulVec_spec T (f + f') (M + M') (fun v => by
    rw [AddMonoidHom.add_apply, map_b_eq_b_matrix_mulVec T f v, map_b_eq_b_matrix_mulVec T f' v, Matrix.add_mulVec, map_add])]
  exact Matrix.map_add _ (map_add _) _ _

theorem mt_comp (T : PicardTorsionBasis l k F) (f f' : Pic k F →+ Pic k F) :
    T.mt (f.comp f') = T.mt f * T.mt f' := by
  set M := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v)
  set M' := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f' (T.b v) = T.b (M *ᵥ v)
  have h1 : T.mt f = M.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have h2 : T.mt f' = M'.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  rw [h1, h2, mt_eq_map_of_mulVec_spec T (f.comp f') (M * M') (fun v => by
    rw [AddMonoidHom.comp_apply, map_b_eq_b_matrix_mulVec T f' v, map_b_eq_b_matrix_mulVec T f, Matrix.mulVec_mulVec])]
  exact Matrix.map_mul

theorem mt_id₂ (T : PicardTorsionBasis l k F) : T.mt (AddMonoidHom.id _) = 1 := by
  rw [mt_eq_map_of_mulVec_spec T _ 1 (fun v => by simp)]
  exact Matrix.map_one _ (map_zero _) (map_one _)

def constAutMul (s s' : ConstantPreservingAut₃ k F) : ConstantPreservingAut₃ k F where
  σ := s.σ * s'.σ
  keep c := by
    obtain ⟨c1, h1⟩ := s'.keep c
    obtain ⟨c2, h2⟩ := s.keep c1
    exact ⟨c2, by change s.σ (s'.σ _) = _; rw [h1, h2]⟩
  keep_symm c := by
    obtain ⟨c1, h1⟩ := s.keep_symm c
    obtain ⟨c2, h2⟩ := s'.keep_symm c1
    refine ⟨c2, ?_⟩
    rw [RingEquiv.symm_apply_eq]
    change _ = s.σ (s'.σ _)
    rw [RingEquiv.symm_apply_eq] at h1 h2
    rw [← h2, ← h1]

theorem hPlace_push_of_eq_one (s : ConstantPreservingAut₃ k F) (h : s.σ = 1) (V : HPlace k F) : HPlace.push s V = V := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap, h]
  rfl

theorem hPlace_push_of_eq_mul (s s' t : ConstantPreservingAut₃ k F) (h : t.σ = s.σ * s'.σ) (V : HPlace k F) :
    HPlace.push t V = HPlace.push s (HPlace.push s' V) := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  have e : t.σ.symm x = s'.σ.symm (s.σ.symm x) := by
    rw [RingEquiv.symm_apply_eq, h]
    change _ = s.σ (s'.σ _)
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  exact Iff.of_eq (congrArg (· ∈ V.1) e)

theorem pic_push_of_eq_one (s : ConstantPreservingAut₃ k F) (h : s.σ = 1) : Pic.push s = AddMonoidHom.id _ := by
  have hd : HDiv.push s = AddMonoidHom.id _ := by
    refine AddMonoidHom.ext fun D => ?_
    have : HPlace.push s = id := funext (hPlace_push_of_eq_one s h)
    simp [HDiv.push, this]
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H D => simp [Pic.push, hd]

theorem pic_push_of_eq_mul (s s' t : ConstantPreservingAut₃ k F) (h : t.σ = s.σ * s'.σ) :
    Pic.push t = (Pic.push s).comp (Pic.push s') := by
  have hd : HDiv.push t = (HDiv.push s).comp (HDiv.push s') := by
    have : HPlace.push t = HPlace.push s ∘ HPlace.push s' := funext (hPlace_push_of_eq_mul s s' t h)
    refine AddMonoidHom.ext fun D => ?_
    simp [HDiv.push, this, ↓Finsupp.mapDomain_comp]
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H D => simp only [Pic.push, hd, AddMonoidHom.comp_apply, QuotientAddGroup.map_mk]; rfl

end

theorem picardTorsion_automorphismMatrix_holds : TM := by
  intro l _ k F _ _ _ T
  refine ⟨fun w φ hφ => ?_, fun f f' => ⟨mt_add₂ T f f', mt_comp T f f'⟩,
    fun s s' => ⟨constAutMul s s', rfl⟩, fun s s' t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨M, hM⟩ := exists_matrix_of_addHom_killing_integral T w φ hφ
    exact ⟨M, hM, fun M' hM' => matrix_eq_of_torsion_basis_mulVec_eq T _ _ (fun v => by rw [← hM', ← hM])⟩
  · have hp := pic_push_of_eq_one s h
    exact ⟨hp, by rw [PicardTorsionBasis.m, hp, mt_id₂]⟩
  · have hp := pic_push_of_eq_mul s s' t h
    exact ⟨hp, by rw [PicardTorsionBasis.m, PicardTorsionBasis.m, PicardTorsionBasis.m, hp, mt_comp]⟩

end PadicSections.G.ArtinSchreierPicard
