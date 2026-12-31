import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.CentralPart
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem tensor_derivation_sub_smul {S : Type} [CommRing S] (X Y : Mat S n) (c : S) (w : Ten S J n) :
    der (X - c • Y) w = der X w - c • der Y w := by
  obtain ⟨L, hL⟩ := exists_derLin (S := S) (J := J) (n := n)
  rw [← hL, ← hL, ← hL, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]

theorem tensor_derivation_smul_tensor {S : Type} [CommRing S] (X : Mat S n) (c : S) (w : Ten S J n) :
    der X (c • w) = c • der X w := by
  obtain ⟨L, hL⟩ := exists_derLin (S := S) (J := J) (n := n)
  rw [← hL, ← hL, map_smul]

theorem tensor_derivation_zero_matrix {S : Type} [CommRing S] (w : Ten S J n) : der (0 : Mat S n) w = 0 := by
  obtain ⟨L, hL⟩ := exists_derLin (S := S) (J := J) (n := n)
  rw [← hL, map_zero, LinearMap.zero_apply]

theorem tensor_eval_smul₂ {S : Type} [CommRing S] (T : Mat S n) (c : S) (w : Ten S J n) :
    ev (c • w) T = c • ev w T := by
  funext I
  simp [ev, Finset.mul_sum, mul_assoc]

theorem rat_tensor_clear_denominators (v : Ten ℚ J n) : ∃ (D : ℕ) (v' : Ten ℤ J n), D ≠ 0 ∧ ∀ i, (v' i : ℚ) = D * v i := by
  classical
  refine ⟨∏ k, (v k).den, fun i => (((∏ k, (v k).den) / (v i).den : ℕ) : ℤ) * (v i).num, ?_, fun i => ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => (v i).den_nz
  · obtain ⟨c, hc⟩ : (v i).den ∣ ∏ k, (v k).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    dsimp only
    rw [hc, Nat.mul_div_cancel_left _ (v i).pos]
    have e : ((v i).num : ℚ) = v i * (v i).den := (Rat.mul_den_eq_num (v i)).symm
    push_cast
    rw [e]
    ring

theorem tensor_eval_cancel {S : Type} [Field S] [CharZero S] {T : Mat S n} {a : S} {v : Ten ℚ J n}
    {v' : Ten ℤ J n} {D : ℕ} (hD : D ≠ 0) (hv : ∀ i, (v' i : ℚ) = D * v i) :
    ev (fun i => (v' i : S)) T = a • (fun i => (v' i : S)) ↔
      ev (fun i => algebraMap ℚ S (v i)) T = a • fun i => algebraMap ℚ S (v i) := by
  have e : (fun i => (v' i : S)) = (D : S) • fun i => algebraMap ℚ S (v i) := by
    funext i
    have := congrArg (algebraMap ℚ S) (hv i)
    simpa using this
  have hD' : (D : S) ≠ 0 := Nat.cast_ne_zero.mpr hD
  rw [e, tensor_eval_smul₂, smul_comm a (D : S)]
  exact (smul_right_injective _ hD').eq_iff

theorem lmC59_key {S : Type} [Field S] [CharZero S] {W : Submodule ℚ (Ten ℚ J (g + g))}
    {x : Mat ℚ (g + g)} (h : ∀ y ∈ stabL W, x * y = y * x) {X : Mat S (g + g)} {x₀ c : S}
    (hE : Xᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * X = x₀ • StandardAlternatingMatrix₂ S g)
    (hW : ∀ w ∈ W, der X (fun i => algebraMap ℚ S (w i)) = c • fun i => algebraMap ℚ S (w i))
    {w : Ten ℚ J (g + g)} (hw : w ∈ W) :
    der X (fun i => algebraMap ℚ S (der x w i)) = c • fun i => algebraMap ℚ S (der x w i) := by
  set y : Mat S (g + g) := X - (x₀ / 2) • (1 : Mat S (g + g)) with hy_def
  have hy : IsInSymplecticLieAlgebra y := by
    have e : yᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * y =
        (Xᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * X) - (x₀ / 2 + x₀ / 2) • StandardAlternatingMatrix₂ S g := by
      simp only [hy_def, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_smul]
      abel
    show yᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * y = 0
    rw [e, hE, add_halves, sub_self]
  have hyL : y ∈ stabL (bc S W) := by
    refine ⟨hy, fun v hv => ?_⟩
    obtain ⟨L, hL⟩ := exists_derLin (S := S) (J := J) (n := g + g)
    have hle : bc S W ≤ (bc S W).comap (L y) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, rfl⟩
      show L y _ ∈ bc S W
      rw [hL, hy_def, tensor_derivation_sub_smul, hW u hu, der_one, smul_smul, ← sub_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    have := hle hv
    rwa [Submodule.mem_comap, hL] at this
  have hmem := hyL
  rw [stabilizerLie_baseChange_eq_span (S := S) W] at hmem
  have hcomm : ∀ z ∈ Submodule.span S ((fun X : Mat ℚ (g + g) => X.map (algebraMap ℚ S)) '' stabL W),
      x.map (algebraMap ℚ S) * z = z * x.map (algebraMap ℚ S) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y0, hy0, rfl⟩ := hz
      rw [← Matrix.map_mul, ← Matrix.map_mul, h y0 hy0]
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
    | smul r a _ ha => rw [mul_smul_comm, smul_mul_assoc, ha]
  have hxX : x.map (algebraMap ℚ S) * X = X * x.map (algebraMap ℚ S) := by
    have e : X = y + (x₀ / 2) • (1 : Mat S (g + g)) := by rw [hy_def, sub_add_cancel]
    have := hcomm y hmem
    rw [e, mul_add, add_mul, this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hdm : (fun i => algebraMap ℚ S (der x w i)) =
      der (x.map (algebraMap ℚ S)) (fun i => algebraMap ℚ S (w i)) :=
    der_map (algebraMap ℚ S) w x
  have hc := der_comm X (x.map (algebraMap ℚ S)) (fun i => algebraMap ℚ S (w i))
  rw [← hxX, sub_self, tensor_derivation_zero_matrix, hW w hw, tensor_derivation_smul_tensor] at hc
  rw [hdm]
  exact (sub_eq_zero.mp hc.symm).symm

theorem symplecticMatrix_castAdd_natAdd_self {S : Type} [Ring S] (i : Fin g) :
    StandardAlternatingMatrix₂ S g (Fin.castAdd g i) (Fin.natAdd g i) = 1 := by
  rw [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, one_apply_eq]

theorem padic_norm_le_of_toZModPow_two_eq_zero₂ {p : ℕ} [Fact p.Prime] {z : ℤ_[p]} (hz : PadicInt.toZModPow 2 z = 0) :
    ‖(z : ℚ_[p])‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
  have h1 : z ∈ (Ideal.span {(p : ℤ_[p]) ^ 2} : Ideal ℤ_[p]) := by
    rw [← PadicInt.ker_toZModPow]; exact (RingHom.mem_ker).mpr hz
  have := (PadicInt.norm_le_pow_iff_mem_span_pow z 2).mpr h1
  rw [PadicInt.padic_norm_e_of_padicInt]
  simpa [_root_.zpow_neg, zpow_natCast] using this

theorem Pt.mem_stabL (P : Pt g) {j : ℕ} {W : Submodule ℚ (Ten ℚ J (g + g))} (hW : IsTate P.X j W)
    {x : Mat ℚ (g + g)} (hx : IsInSymplecticLieAlgebra x) (h : ∀ y ∈ stabL W, x * y = y * x) : x ∈ stabL W := by
  refine ⟨hx, fun w hw => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : der x w = 0 := by
      funext I; simp [der]
    rw [this]; exact W.zero_mem
  obtain ⟨R, hR⟩ := P.X.exists_padic 3
  obtain ⟨F₁, hF₁, hT⟩ := hW.1
  obtain ⟨F₂, hF₂, hK⟩ := P.cont (3 ^ 2) (by norm_num)
  obtain ⟨D, v, hD, hv⟩ := rat_tensor_clear_denominators (der x w)
  haveI := hF₁
  haveI := hF₂
  have hvW : (fun i => (v i : ℚ)) ∈ W := by
    refine hW.2 3 Nat.prime_three v ⟨F₁ ⊔ F₂, inferInstance, fun γ hγ ν => ?_⟩
    have hγ₁ : ∀ z ∈ F₁, γ z = z := fun z hz => hγ z ((le_sup_left : F₁ ≤ F₁ ⊔ F₂) hz)
    have hγ₂ : ∀ z ∈ F₂, γ z = z := fun z hz => hγ z ((le_sup_right : F₂ ≤ F₁ ⊔ F₂) hz)
    have hr : P.X.r (3 ^ 2) γ = 1 := hK γ hγ₂
    obtain ⟨c, hc⟩ : ∃ c : ℤ_[3], c = (cyclotomicCharacter ℂ 3 γ.toRingEquiv : ℤ_[3]) := ⟨_, rfl⟩
    have hR1 : ∀ a b, ‖((R γ).map ((↑) : ℤ_[3] → ℚ_[3]) - 1) a b‖ ≤ ((3 : ℝ) ^ 2)⁻¹ := by
      intro a b
      have e : ((R γ).map ((↑) : ℤ_[3] → ℚ_[3]) - 1) a b = (((R γ - 1) a b : ℤ_[3]) : ℚ_[3]) := by
        change ((R γ a b : ℤ_[3]) : ℚ_[3]) - (1 : Mat ℚ_[3] (g + g)) a b =
          (((R γ - 1) a b : ℤ_[3]) : ℚ_[3])
        rw [Matrix.sub_apply, PadicInt.coe_sub, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> rfl
      rw [e]
      apply padic_norm_le_of_toZModPow_two_eq_zero₂
      have := congrArg (fun M => M a b) (hR γ 2)
      simp only [hr, Matrix.map_apply] at this
      rw [Matrix.sub_apply, map_sub, this, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    have hχ : P.X.χ (3 ^ 2) γ = 1 := by
      have hs := P.similitude (N := 3 ^ 2) (by norm_num) γ
      rw [hr] at hs
      simp only [transpose_one, one_mul, mul_one] at hs
      have := congrArg (fun M => M (Fin.castAdd g ⟨0, hg⟩) (Fin.natAdd g ⟨0, hg⟩)) hs
      simp only [Matrix.smul_apply, symplecticMatrix_castAdd_natAdd_self, smul_eq_mul, mul_one] at this
      exact this.symm
    have hu : ‖(c : ℚ_[3]) - 1‖ ≤ ((3 : ℝ) ^ 2)⁻¹ := by
      rw [← PadicInt.coe_one, ← PadicInt.coe_sub]
      apply padic_norm_le_of_toZModPow_two_eq_zero₂
      rw [map_sub, map_one, hc, P.X.chi_eq 3 γ 2, hχ, sub_self]
    have hZ : (R γ)ᵀ * StandardAlternatingMatrix₂ ℤ_[3] g * R γ = c • StandardAlternatingMatrix₂ ℤ_[3] g := by
      ext a b
      refine PadicInt.ext_of_toZModPow.mp fun ν => ?_
      have hs := P.similitude (N := 3 ^ ν) (by positivity) γ
      rw [← hR γ ν, ← P.X.chi_eq 3 γ ν, ← hc, ← symplecticForm_map (PadicInt.toZModPow ν),
        ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul] at hs
      have := congrArg (fun M => M a b) hs
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this, Matrix.smul_apply, smul_eq_mul, map_mul]
    have hEs : ((R γ).map ((↑) : ℤ_[3] → ℚ_[3]))ᵀ * StandardAlternatingMatrix₂ ℚ_[3] g * (R γ).map ((↑) : ℤ_[3] → ℚ_[3])
        = (c : ℚ_[3]) • StandardAlternatingMatrix₂ ℚ_[3] g := by
      have := congrArg (fun M => M.map PadicInt.Coe.ringHom) hZ
      simp only [Matrix.map_mul, Matrix.transpose_map, symplecticForm_map] at this
      have e2 : (c • StandardAlternatingMatrix₂ ℤ_[3] g).map PadicInt.Coe.ringHom = (c : ℚ_[3]) • StandardAlternatingMatrix₂ ℚ_[3] g := by
        rw [← symplecticForm_map PadicInt.Coe.ringHom]
        ext a b
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
        rfl
      rw [e2] at this
      exact this
    obtain ⟨X, x₀, hiff⟩ := exists_padic_log 3 ((R γ).map ((↑) : ℤ_[3] → ℚ_[3])) (c : ℚ_[3]) hR1 hu
    have hE : Xᵀ * StandardAlternatingMatrix₂ ℚ_[3] g + StandardAlternatingMatrix₂ ℚ_[3] g * X = x₀ • StandardAlternatingMatrix₂ ℚ_[3] g := by
      have h2 := (hiff (Fin 2) 1 (fun i : Fin 2 → Fin (g + g) => StandardAlternatingMatrix₂ ℚ_[3] g (i 0) (i 1))).mp (by
        rw [ev_two, hEs, pow_one]; rfl)
      rw [der_two] at h2
      ext a b
      have := congrFun h2 ![a, b]
      simpa using this
    have hWfix : ∀ u ∈ W, der X (fun i => algebraMap ℚ ℚ_[3] (u i)) =
        ((j : ℚ_[3]) * x₀) • fun i => algebraMap ℚ ℚ_[3] (u i) := by
      intro u hu
      obtain ⟨D', u', hD', hu'⟩ := rat_tensor_clear_denominators u
      have hu'W : (fun i => (u' i : ℚ)) ∈ W := by
        have : (fun i => (u' i : ℚ)) = (D' : ℚ) • u := by funext i; simp [hu']
        rw [this]; exact W.smul_mem _ hu
      have hfix := (fixMod_iff P.X (hR γ) j u').mp fun ν => hT γ hγ₁ u' hu'W (3 ^ ν) (by positivity)
      rw [← hc, tensor_eval_cancel hD' hu'] at hfix
      exact (hiff J j _).mp hfix
    have hk := lmC59_key h hE hWfix hw
    have hfin := (hiff J j _).mpr hk
    rw [← tensor_eval_cancel hD hv] at hfin
    exact (fixMod_iff P.X (hR γ) j v).mpr (by rw [← hc]; exact hfin) ν
  have e : der x w = (D : ℚ)⁻¹ • (fun i => (v i : ℚ)) := by
    funext i
    simp [hv, hD]
  rw [e]
  exact W.smul_mem _ hvW

theorem conj_mul_conj_of_left_inverse {m : ℕ} {a b X Y : Mat ℝ m} (hba : b * a = 1) :
    a * (X * b) * (a * (Y * b)) = a * (X * Y * b) := by
  simp only [mul_assoc]
  rw [← mul_assoc b a, hba, one_mul]

theorem conj_conj_inverse_cancel {m : ℕ} {a b X : Mat ℝ m} (hab : a * b = 1) : a * (b * (X * a)) * b = X := by
  rw [← mul_assoc a b, hab, one_mul, mul_assoc, hab, mul_one]

theorem symplecticLie_sub {S : Type} [CommRing S] {A B : Mat S (g + g)} (hA : IsInSymplecticLieAlgebra A) (hB : IsInSymplecticLieAlgebra B) :
    IsInSymplecticLieAlgebra (A - B) := by
  have hA' : Aᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * A = 0 := hA
  have hB' : Bᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * B = 0 := hB
  have e : (A - B)ᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * (A - B) =
      (Aᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * A) - (Bᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * B) := by
    rw [transpose_sub, sub_mul, mul_sub]; abel
  show (A - B)ᵀ * StandardAlternatingMatrix₂ S g + StandardAlternatingMatrix₂ S g * (A - B) = 0
  rw [e, hA', hB', sub_self]

theorem commute_of_symplectic_lie_preserves_form {S : Type} [CommRing S] {Y B : Mat S (g + g)} (hY : IsInSymplecticLieAlgebra Y)
    (h : Yᵀ * (StandardAlternatingMatrix₂ S g * B) + StandardAlternatingMatrix₂ S g * B * Y = 0) : Y * B = B * Y := by
  have hY' : Yᵀ * StandardAlternatingMatrix₂ S g = -(StandardAlternatingMatrix₂ S g * Y) := eq_neg_of_add_eq_zero_left hY
  have e : StandardAlternatingMatrix₂ S g * (B * Y - Y * B) = 0 := by
    rw [← mul_assoc, hY', neg_mul, neg_add_eq_sub] at h
    rw [mul_sub, ← mul_assoc, ← mul_assoc]
    exact h
  have h2 := congrArg (StandardAlternatingMatrix₂ S g * ·) e
  simp only [mul_zero, ← mul_assoc, symplecticForm_mul_self, neg_one_mul, neg_eq_zero] at h2
  exact (sub_eq_zero.mp h2).symm

theorem Pt.complexStructure_mem_stabiliser (P : Pt g) {j : ℕ} {W : Submodule ℚ (Ten ℚ J (g + g))} (hW : IsTate P.X j W)
    (h : Stable (stabL (bc ℝ W)) P.k) : FrameComplexStructure₅ P.k ∈ stabL (bc ℝ W) := by
  obtain ⟨L, hL⟩ := exists_submodule_eq_stabilizerLie (bc ℝ W)
  have mL : ∀ X, X ∈ L ↔ X ∈ stabL (bc ℝ W) := fun X => by rw [← hL, SetLike.mem_coe]
  have hik : P.k * P.k⁻¹ = 1 := symplectic_matrix_mul_inv_cancel P.sp
  have hki : P.k⁻¹ * P.k = 1 := symplectic_matrix_inv_mul_cancel P.sp
  let cj : Mat ℝ (g + g) →ₗ[ℝ] Mat ℝ (g + g) :=
    (LinearMap.mulLeft ℝ P.k⁻¹).comp (LinearMap.mulRight ℝ P.k)
  have mL' : ∀ X, X ∈ L.comap cj ↔ P.k⁻¹ * (X * P.k) ∈ L := fun X => by
    rw [Submodule.mem_comap]; rfl
  have back : ∀ X, P.k⁻¹ * (P.k * (X * P.k⁻¹) * P.k) = X := by
    intro X
    simp only [mul_assoc]
    rw [hki, mul_one, ← mul_assoc, hki, one_mul]
  have hl : ∀ X ∈ L.comap cj, ∀ Y ∈ L.comap cj, X * Y - Y * X ∈ L.comap cj := by
    intro X hX Y hY
    rw [mL'] at hX hY ⊢
    have := commutator_mem_stabilizerLie ((mL _).mp hX) ((mL _).mp hY)
    rw [conj_mul_conj_of_left_inverse hik, conj_mul_conj_of_left_inverse hik] at this
    rw [sub_mul, mul_sub]; exact (mL _).mpr this
  have ht : ∀ X ∈ L.comap cj, Xᵀ ∈ L.comap cj := by
    intro X hX
    rw [mL'] at hX ⊢
    have := h.1 _ ((mL _).mp hX)
    rw [conj_conj_inverse_cancel hik] at this
    rw [← mul_assoc]; exact (mL _).mpr this
  have hN : Nrm (L.comap cj) (StandardAlternatingMatrix₂ ℝ g) := by
    intro X hX
    rw [mL'] at hX ⊢
    have := h.2 _ ((mL _).mp hX)
    rw [FrameComplexStructure₅, mul_assoc P.k⁻¹ (StandardAlternatingMatrix₂ ℝ g), conj_mul_conj_of_left_inverse hik, conj_mul_conj_of_left_inverse hik] at this
    rw [sub_mul, mul_sub]; exact (mL _).mpr this
  obtain ⟨Y', hY', hcY⟩ := exists_central_part hl ht hN
  have hYL : P.k⁻¹ * (Y' * P.k) ∈ L := (mL' Y').mp hY'
  set Y := P.k⁻¹ * (Y' * P.k) with hYdef
  have hZform : FrameComplexStructure₅ P.k - Y = P.k⁻¹ * ((StandardAlternatingMatrix₂ ℝ g - Y') * P.k) := by
    rw [hYdef, FrameComplexStructure₅, mul_assoc, sub_mul, mul_sub]
  have hZc : ∀ X ∈ stabL (bc ℝ W), (FrameComplexStructure₅ P.k - Y) * X = X * (FrameComplexStructure₅ P.k - Y) := by
    intro X hX
    have hX' : P.k * (X * P.k⁻¹) ∈ L.comap cj := by rw [mL', back]; exact (mL X).mpr hX
    have hc := hcY _ hX'
    have eX : X = P.k⁻¹ * (P.k * (X * P.k⁻¹) * P.k) := (back X).symm
    rw [hZform, eX, conj_mul_conj_of_left_inverse hik, conj_mul_conj_of_left_inverse hik, hc]
  have hEsp : IsInSymplecticLieAlgebra (StandardAlternatingMatrix₂ ℝ g) := by
    show (StandardAlternatingMatrix₂ ℝ g)ᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * StandardAlternatingMatrix₂ ℝ g = 0
    rw [symplecticForm_transpose, neg_mul, neg_add_cancel]
  have hJsp : IsInSymplecticLieAlgebra (FrameComplexStructure₅ P.k) := by
    have := IsInSymplecticLieAlgebra.conj hEsp (IsSymplecticMatrix.inv P.sp)
    rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp P.sp.isUnit)] at this
    exact this
  have hZsp : IsInSymplecticLieAlgebra (FrameComplexStructure₅ P.k - Y) := symplecticLie_sub hJsp ((mL Y).mp hYL).1
  have hZsp' : (FrameComplexStructure₅ P.k - Y)ᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * (FrameComplexStructure₅ P.k - Y) = 0 := hZsp

  obtain ⟨d, b, -, -, hlin, -, -⟩ := exists_rational_basis_stabilizerLie W
  have hbL : ∀ m, qr (b m) ∈ stabL (bc ℝ W) := fun m => by
    rw [← hlin]; exact Submodule.subset_span ⟨m, rfl⟩
  have hq_alg : ∀ T : Mat ℚ (g + g), T.map (algebraMap ℚ ℝ) = qr T := fun T => by
    ext a c; simp [qr]
  have castE : ∀ a c, ((StandardAlternatingMatrix₂ ℚ g a c : ℚ) : ℝ) = StandardAlternatingMatrix₂ ℝ g a c := fun a c => by
    rw [← symplecticForm_map (Rat.castHom ℝ)]; rfl
  have castEb : ∀ m a c, (((StandardAlternatingMatrix₂ ℚ g * b m) a c : ℚ) : ℝ) = (StandardAlternatingMatrix₂ ℝ g * qr (b m)) a c := by
    intro m a c; simp [Matrix.mul_apply, qr, castE]
  let w : ∀ _ : Option (Fin d), (Fin 2 → Fin (g + g)) → ℚ := fun t =>
    t.elim (fun i => StandardAlternatingMatrix₂ ℚ g (i 0) (i 1)) (fun m i => (StandardAlternatingMatrix₂ ℚ g * b m) (i 0) (i 1))
  have hw0 : w none = fun i => StandardAlternatingMatrix₂ ℚ g (i 0) (i 1) := rfl
  have hw1 : ∀ m, w (some m) = fun i => (StandardAlternatingMatrix₂ ℚ g * b m) (i 0) (i 1) := fun m => rfl
  have hder : ∀ t, der (FrameComplexStructure₅ P.k - Y) (fun i => (w t i : ℝ)) = 0 := by
    rintro (_ | m)
    · rw [hw0, show (fun i : Fin 2 → Fin (g + g) => ((StandardAlternatingMatrix₂ ℚ g (i 0) (i 1) : ℚ) : ℝ)) =
        fun i => StandardAlternatingMatrix₂ ℝ g (i 0) (i 1) from funext fun i => castE _ _, der_two, hZsp']
      rfl
    · rw [hw1, show (fun i : Fin 2 → Fin (g + g) => (((StandardAlternatingMatrix₂ ℚ g * b m) (i 0) (i 1) : ℚ) : ℝ)) =
        fun i => (StandardAlternatingMatrix₂ ℝ g * qr (b m)) (i 0) (i 1) from funext fun i => castEb _ _ _, der_two]
      have hc := hZc _ (hbL m)
      have e0 : (FrameComplexStructure₅ P.k - Y)ᵀ * (StandardAlternatingMatrix₂ ℝ g * qr (b m)) + StandardAlternatingMatrix₂ ℝ g * qr (b m) * (FrameComplexStructure₅ P.k - Y) = 0 := by
        rw [← mul_assoc, eq_neg_of_add_eq_zero_left hZsp', neg_mul, mul_assoc, mul_assoc, ← hc]
        exact neg_add_cancel _
      rw [e0]; rfl
  have hspan := der_baseChange (F := ℝ) (J := fun _ : Option (Fin d) => Fin 2) w hder
  have hZL : FrameComplexStructure₅ P.k - Y ∈ L := by
    refine (Submodule.span_le.mpr ?_) hspan
    rintro _ ⟨Y0, hY0, rfl⟩
    have hY0' : ∀ t, der Y0 (w t) = 0 := hY0
    have hYsp : IsInSymplecticLieAlgebra Y0 := by
      have h0 := hY0' none
      rw [hw0, der_two] at h0
      show Y0ᵀ * StandardAlternatingMatrix₂ ℚ g + StandardAlternatingMatrix₂ ℚ g * Y0 = 0
      ext a c
      simpa using congrFun h0 ![a, c]
    have hYb : ∀ m, Y0 * b m = b m * Y0 := by
      intro m
      have h0 := hY0' (some m)
      rw [hw1, der_two] at h0
      apply commute_of_symplectic_lie_preserves_form hYsp
      ext a c
      simpa using congrFun h0 ![a, c]
    have hspanc : ∀ z ∈ lin (fun i => qr (b i)), qr Y0 * z = z * qr Y0 := by
      intro z hz
      unfold lin at hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨m, rfl⟩ := hz; rw [← qr_mul, ← qr_mul, hYb m]
      | zero => simp
      | add a c _ _ ha hc => rw [mul_add, add_mul, ha, hc]
      | smul r a _ ha => rw [mul_smul_comm, smul_mul_assoc, ha]
    have hYc : ∀ y ∈ stabL W, Y0 * y = y * Y0 := by
      intro y hy
      have hyR := (map_mem_stabilizerLie_baseChange_iff (S := ℝ)).mpr hy
      rw [hq_alg, ← hlin] at hyR
      have hq := hspanc _ hyR
      rw [← qr_mul, ← qr_mul] at hq
      exact Matrix.map_injective Rat.cast_injective hq
    have hYst := P.mem_stabL hW hYsp hYc
    have := (map_mem_stabilizerLie_baseChange_iff (S := ℝ)).mpr hYst
    rw [hq_alg] at this
    rw [SetLike.mem_coe, mL]
    exact this
  rw [← mL, ← sub_add_cancel (FrameComplexStructure₅ P.k) Y]
  exact L.add_mem hZL hYL

end MumfordTateTateForms
