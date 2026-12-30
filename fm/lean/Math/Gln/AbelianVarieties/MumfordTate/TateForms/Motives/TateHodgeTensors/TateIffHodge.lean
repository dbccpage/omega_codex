import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SpecialPoints.Density
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateTensors.ComplexStructureInStabiliser
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.StabilizerStable
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.Transport

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem tateAt_of_tateAll {K : IntermediateField ℚ ℂ} {X : GalRep K n} {j : ℕ}
    {W : Submodule ℚ (Ten ℚ J n)} (h : TateAll X j W) {p : ℕ} (hp : p.Prime) {w : Ten ℤ J n}
    (hw : (fun i => (w i : ℚ)) ∈ W) : TateAt X p j w := by
  obtain ⟨F, hF, hT⟩ := h
  exact ⟨F, hF, fun γ hγ ν => hT γ hγ w hw _ (pow_ne_zero _ hp.ne_zero)⟩

theorem tensorDerivation_smul_real (X : Mat ℝ n) (c : ℝ) (w : Ten ℝ J n) : der X (c • w) = c • der X w := by
  funext I
  simp [der, Finset.mul_sum, mul_assoc]

theorem tensorDerivation_eq_zero_of_rat_subspace {X : Mat ℝ n} {W : Submodule ℚ (Ten ℚ J n)}
    (h : ∀ u ∈ W, der X (fun i => algebraMap ℚ ℝ (u i)) = 0) : ∀ v ∈ bc ℝ W, der X v = 0 := by
  obtain ⟨L, hL⟩ := exists_derLin (S := ℝ) (J := J) (n := n)
  intro v hv
  have hle : bc ℝ W ≤ LinearMap.ker (L X) := by
    unfold bc
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hL]
    exact h u hu
  have h' := hle hv
  rwa [LinearMap.mem_ker, hL] at h'

theorem exists_int_multiple_rat_tensor (q : Ten ℚ J n) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ u : Ten ℤ J n, (fun i => (u i : ℚ)) = (b : ℚ) • q := by
  obtain ⟨⟨b, hb⟩, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  have hq' : ∀ i, ∃ y : ℤ, (y : ℚ) = (b : ℚ) * q i := by
    intro i
    obtain ⟨y, hy⟩ := hq i
    exact ⟨y, by simpa [zsmul_eq_mul] using hy⟩
  choose u hu using hq'
  refine ⟨b, nonZeroDivisors.ne_zero hb, u, ?_⟩
  funext i
  simp [hu i]

theorem symplectic_mul_complexStructure {k a : Mat ℝ (g + g)} (ha : IsSymplecticMatrix a) : a * FrameComplexStructure₅ (k * a) = FrameComplexStructure₅ k * a := by
  unfold FrameComplexStructure₅
  rw [Matrix.mul_inv_rev]
  have h1 : a * a⁻¹ = 1 := symplectic_matrix_mul_inv_cancel ha
  calc a * (a⁻¹ * k⁻¹ * StandardAlternatingMatrix₂ ℝ g * (k * a)) = (a * a⁻¹) * (k⁻¹ * StandardAlternatingMatrix₂ ℝ g * k * a) := by
        simp only [Matrix.mul_assoc]
    _ = k⁻¹ * StandardAlternatingMatrix₂ ℝ g * k * a := by rw [h1, Matrix.one_mul]

theorem symplecticLie_complexStructure {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) : IsInSymplecticLieAlgebra (FrameComplexStructure₅ k) := by
  have hE : IsInSymplecticLieAlgebra (StandardAlternatingMatrix₂ ℝ g) := by
    unfold IsInSymplecticLieAlgebra
    rw [symplecticForm_transpose, Matrix.neg_mul, neg_add_cancel]
  have h := IsInSymplecticLieAlgebra.conj hE (IsSymplecticMatrix.inv hk)
  rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hk.isUnit)] at h

theorem complexify_matrix_sub_one (A : Mat ℝ n) : cx (A - 1) = cx A - 1 := by
  ext i j
  by_cases h : i = j <;> simp [cx, Matrix.one_apply, h]

theorem complexify_matrix_eq_map (A : Mat ℝ n) : cx A = A.map (algebraMap ℝ ℂ) := by
  ext i j
  simp [cx]

theorem tate_iff_isHodgeTensor (hF : Facts g) (hg : 0 < g) {j : ℕ}
    (hB : ∀ P : Pt g, ∃ W : Submodule ℚ (Ten ℚ J (g + g)), IsTate P.X j W)
    (hC : ∀ k : Mat ℝ (g + g), IsSymplecticMatrix k → Special k → ∃ (P : Pt g) (p : ℕ), P.k = k ∧ p.Prime ∧
      ∀ w : Ten ℤ J (g + g), TateAt P.X p j w ↔ IsHodgeTensor (FrameComplexStructure₅ k) j w)
    (P : Pt g) {p : ℕ} (hp : p.Prime) (w : Ten ℤ J (g + g)) :
    TateAt P.X p j w ↔ IsHodgeTensor (FrameComplexStructure₅ P.k) j w := by
  obtain ⟨r₀, hr₀, htr⟩ := transport hF hg J
  constructor
  · intro hw
    obtain ⟨W, hW⟩ := hB P
    have hW' := hW
    obtain ⟨hTA, hTp⟩ := hW'
    have hwW : (fun i => (w i : ℚ)) ∈ W := hTp p hp w hw
    have hJ := P.complexStructure_mem_stabiliser hW (P.stable hF hg hTA)
    obtain ⟨a, haG, hnm, hsp⟩ := exists_special P.sp hJ hr₀
    have ha : IsSymplecticMatrix a := (mem_stabilizerGroup_iff.mp haG).1
    obtain ⟨P', p', hk', hp', hiff⟩ := hC (P.k * a) (IsSymplecticMatrix.mul P.sp ha) hsp
    have hstep : Step (bc ℝ W) r₀ P.k P'.k := by
      rw [hk']
      refine ⟨P.sp, IsSymplecticMatrix.mul P.sp ha, hnm, cx a, ?_, ?_, ?_⟩
      · rw [complexify_matrix_eq_map]
        exact (map_mem_stabilizerGroup_baseChange_iff (S := ℂ) (W := bc ℝ W) (T := a)).mpr haG
      · rw [← complexifyMatrix_inv, ← complexifyMatrix_mul₂, ← complexifyMatrix_mul₂, ← complexify_matrix_sub_one, matrixNorm_complexify]
        exact hnm
      · rw [← complexifyMatrix_mul₂]
        exact ⟨1, isUnit_one, (Matrix.one_mul _).symm⟩
    have hT : ∀ u : Ten ℤ J (g + g), (fun i => (u i : ℚ)) ∈ W → IsHodgeTensor (FrameComplexStructure₅ (P.k * a)) j u := by
      intro u hu
      obtain ⟨W1, hW1⟩ := hB P'
      obtain ⟨hTA1, hTp1⟩ := hW1
      have h3 := htr P P' j W hTA hstep u hu
      have hu1 := hTp1 3 Nat.prime_three u h3
      exact (hiff u).mp (tateAt_of_tateAll hTA1 hp' hu1)
    have hkill : ∀ v ∈ bc ℝ W, der (FrameComplexStructure₅ (P.k * a)) v = 0 := by
      apply tensorDerivation_eq_zero_of_rat_subspace
      intro q hq
      obtain ⟨b, hb, u, hu⟩ := exists_int_multiple_rat_tensor q
      have huW : (fun i => (u i : ℚ)) ∈ W := by
        rw [hu]
        exact W.smul_mem _ hq
      have h0 : der (FrameComplexStructure₅ (P.k * a)) (fun i => (u i : ℝ)) = 0 := by
        rcases hT u huW with h | ⟨_, h⟩
        · subst h
          funext I
          simp [der]
        · exact h
      have hcast : (fun i => (u i : ℝ)) = (b : ℝ) • fun i => algebraMap ℚ ℝ (q i) := by
        funext i
        have e := congrArg (fun x : ℚ => (x : ℝ)) (congrFun hu i)
        simp only [Pi.smul_apply, smul_eq_mul] at e ⊢
        push_cast at e ⊢
        simpa using e
      rw [hcast, tensorDerivation_smul_real] at h0
      exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast hb)
    have ew : (fun i => (w i : ℝ)) = fun i => algebraMap ℚ ℝ ((w i : ℚ)) := by
      funext i
      simp
    have hwR : (fun i => (w i : ℝ)) ∈ bc ℝ W := by
      rw [ew]
      exact (algebraMap_mem_baseChange_iff (S := ℝ) (W := W) (w := fun i => (w i : ℚ))).mpr hwW
    rcases hT w hwW with h0 | ⟨hc, _⟩
    · exact Or.inl h0
    refine Or.inr ⟨hc, ?_⟩
    have hv : ev (fun i => (w i : ℝ)) a ∈ bc ℝ W := (mem_stabilizerGroup_iff.mp haG).2 _ hwR
    have h1 := der_ev (symplectic_mul_complexStructure (k := P.k) ha) (fun i => (w i : ℝ))
    rw [hkill _ hv] at h1
    have h2 := congrArg (fun x => ev x a⁻¹) h1
    try simp only at h2
    rw [tensorEval_tensorEval_inv ha] at h2
    rw [← h2]
    funext I
    simp [ev]
  · intro hw
    rcases hw with h0 | ⟨hc, hd⟩
    · subst h0
      obtain ⟨W0, hW0⟩ := hB P
      obtain ⟨hTA0, _⟩ := hW0
      have e : (fun i => ((0 : Ten ℤ J (g + g)) i : ℚ)) = 0 := by
        funext i
        simp
      exact tateAt_of_tateAll hTA0 hp (by rw [e]; exact W0.zero_mem)
    obtain ⟨L, hL⟩ := exists_derLin (S := ℝ) (J := J) (n := g + g)
    let W' : Submodule ℚ (Ten ℚ J (g + g)) :=
      LinearMap.ker (((L (FrameComplexStructure₅ P.k)).restrictScalars ℚ).comp
        ((Algebra.linearMap ℚ ℝ).compLeft (J → Fin (g + g))))
    have hmem : ∀ q, q ∈ W' ↔ der (FrameComplexStructure₅ P.k) (fun i => algebraMap ℚ ℝ (q i)) = 0 := by
      intro q
      rw [← hL]
      rfl
    have hkill' : ∀ v ∈ bc ℝ W', der (FrameComplexStructure₅ P.k) v = 0 := tensorDerivation_eq_zero_of_rat_subspace (fun q hq => (hmem q).mp hq)
    have hJ : FrameComplexStructure₅ P.k ∈ stabL (bc ℝ W') :=
      mem_stabilizerLie_iff.mpr ⟨symplecticLie_complexStructure P.sp, fun v hv => by rw [hkill' v hv]; exact (bc ℝ W').zero_mem⟩
    have hr1 : (0 : ℝ) < min (r₀ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    obtain ⟨a, haG, hnm, hsp⟩ := exists_special P.sp hJ hr1
    have ha : IsSymplecticMatrix a := (mem_stabilizerGroup_iff.mp haG).1
    have haG' : a⁻¹ ∈ stabG (bc ℝ W') := inv_mem_stabilizerGroup haG
    obtain ⟨P', p', hk', hp', hiff⟩ := hC (P.k * a) (IsSymplecticMatrix.mul P.sp ha) hsp
    obtain ⟨W1, hW1⟩ := hB P'
    obtain ⟨hTA1, hTp1⟩ := hW1
    have hTA : TateAll P'.X j W' := by
      obtain ⟨F, hFd, hF1⟩ := hTA1
      refine ⟨F, hFd, fun γ hγ u hu N hN => hF1 γ hγ u ?_ N hN⟩
      apply hTp1 p' hp' u
      rw [hiff u]
      refine Or.inr ⟨hc, ?_⟩
      have eu : (fun i => (u i : ℝ)) = fun i => algebraMap ℚ ℝ ((u i : ℚ)) := by
        funext i
        simp
      have huR : (fun i => (u i : ℝ)) ∈ bc ℝ W' := by
        rw [eu]
        exact (algebraMap_mem_baseChange_iff (S := ℝ) (W := W') (w := fun i => (u i : ℚ))).mpr hu
      have hv : ev (fun i => (u i : ℝ)) a⁻¹ ∈ bc ℝ W' := (mem_stabilizerGroup_iff.mp haG').2 _ huR
      rw [← tensorEval_inv_tensorEval ha (fun i => (u i : ℝ)), der_ev (symplectic_mul_complexStructure (k := P.k) ha),
        hkill' _ hv]
      funext I
      simp [ev]
    have e1 : P.k * a * a⁻¹ = P.k := by rw [Matrix.mul_assoc, symplectic_matrix_mul_inv_cancel ha, Matrix.mul_one]
    have hM : nm (P.k * (P.k * a)⁻¹ - 1) ≤ r₀ := by
      have hle : nm (P.k * a * P.k⁻¹ - 1) ≤ 1 / 2 := hnm.trans (min_le_right _ _)
      have h2 := (matrixNorm_inv_sub_one_le hle).2
      have heq : (P.k * a * P.k⁻¹)⁻¹ = P.k * (P.k * a)⁻¹ := by
        rw [Matrix.mul_inv_rev,
          Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp P.sp.isUnit)]
      rw [heq] at h2
      have h3 : min (r₀ / 2) (1 / 2) ≤ r₀ / 2 := min_le_left _ _
      linarith
    have hstep : Step (bc ℝ W') r₀ P'.k P.k := by
      rw [hk']
      refine ⟨IsSymplecticMatrix.mul P.sp ha, P.sp, hM, cx a⁻¹, ?_, ?_, ?_⟩
      · rw [complexify_matrix_eq_map]
        exact (map_mem_stabilizerGroup_baseChange_iff (S := ℂ) (W := bc ℝ W') (T := a⁻¹)).mpr haG'
      · rw [← complexifyMatrix_mul₂, e1, ← complexifyMatrix_inv, ← complexifyMatrix_mul₂, ← complexify_matrix_sub_one, matrixNorm_complexify]
        exact hM
      · rw [← complexifyMatrix_mul₂, e1]
        exact ⟨1, isUnit_one, (Matrix.one_mul _).symm⟩
    have ew : (fun i => algebraMap ℚ ℝ ((w i : ℚ))) = fun i => (w i : ℝ) := by
      funext i
      simp
    have hwW' : (fun i => (w i : ℚ)) ∈ W' := by
      rw [hmem]
      rw [ew]
      exact hd
    have h3 := htr P' P j W' hTA hstep w hwW'
    obtain ⟨W0, hW0⟩ := hB P
    obtain ⟨hTA0, hTp0⟩ := hW0
    exact tateAt_of_tateAll hTA0 hp (hTp0 3 Nat.prime_three w h3)

end MumfordTateTateForms
