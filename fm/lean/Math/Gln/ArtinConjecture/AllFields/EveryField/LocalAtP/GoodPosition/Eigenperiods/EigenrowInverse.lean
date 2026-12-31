import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.Eigencolumns
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.ScalarChange
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable (F : Frame K) {A : weil K → Matrix ν ν (Per p R)} {h : ν → ℤ} {δ : ν → Kˣ →ₜ* Rˣ} {V : MatRep K.fixingSubgroup ν C} {κ : ℕ}

theorem ord_tri (o : IsOrd V h) : Tri (fun w => (V (weilToGalois w)).map (algebraMap C (Per p C))) h (ch o) where
  cont := (o.cont.comp weilToGalois.continuous).matrix_map Per.isClosedEmbedding_algebraMap.continuous
  mul v w := by ext; simp [Matrix.mul_apply, smul_algebraMap]
  inj := ord_inj o
  tri w i j k := by simp [o.tri _ _ _ k]
  diag w i := by simp [diag_galK_eq_ch o]
  dom := pos_noH2_avoids_ch_div o

theorem ord_bd (o : IsOrd V h) (le : ∀ i j, h i - h j ≤ κ) (i j) (σ : Emb p K) (k : ℕ) (e : wt ⇑(ch o i / ch o j) σ = k) : k ≤ κ := by
  have := char0 p C
  rw [wt_ch_div, ← Int.cast_natCast, Int.cast_inj] at e
  have := le i j; omega

theorem v2_of_val {V : K.fixingSubgroup → Matrix ν ν C} {l} {k : ℤ} (x : ν → Per p C)
    (e : ∀ w i, ∑ j, V (weilToGalois w) i j • w.1 • x j = (V (weilToGalois w) l l * nrm C w ^ k) • x i) (ne : ∀ w, V (weilToGalois w) l l ≠ 0)
    (v : ∀ σ, ∃ i, val F σ (x i) ≠ 0) : V2 V l k := by
  refine ⟨x, e, fun w => ?_⟩
  obtain ⟨σ, u, rfl⟩ : ∃ (σ : Emb p K) (u : weil K), F.pt σ * u.1 = w := by
    let σ : Emb p K := (gal w).toAlgHom.comp K.val
    refine ⟨σ, ⟨(F.pt σ)⁻¹ * w, fun x => ?_⟩, mul_inv_cancel_left ..⟩
    exact (gal (F.pt σ)).symm_apply_eq.2 (F.gal_pt σ x).symm
  by_contra! z
  simp only [mul_smul, fontaineMap_pt_smul_eq_val] at z
  obtain ⟨i, hi⟩ := v σ
  have n : nrm C u ^ k ≠ 0 := zpow_ne_zero _ (by rw [nrm, ← xz_apply]; exact Units.ne_zero _)
  simpa [z, hi, ne, n] using congrArg (val F σ) (e u i)

variable [HasQuad K] (hp : p ≠ 2)
include hp

theorem Tri.inverse (T : Tri A h δ) {x y : ν → ν → Per p R}
    (hx : ∀ j, x j j = lk R F (fun _ => κ) ∧ (∀ l, h l < h j → x j l = 0) ∧
      ∀ w, A w *ᵥ (w.1 • x j) = (algebraMap _ R (mono 1 (recip w)) ^ κ * δ j (recip w)) • x j)
    (hy : ∀ i, y i i = lk R F (fun _ => κ) ∧ (∀ l, h i < h l → y i l = 0) ∧
      ∀ w, (δ i (recip w) : R) • w.1 • y i = algebraMap _ R (mono 1 (recip w)) ^ κ • (y i ᵥ* A w)) :
    (Matrix.of x)ᵀ * .of y = lk R F (fun _ => 2 * κ) • 1 := by
  have e : .of y * (Matrix.of x)ᵀ = lk R F (fun _ => 2 * κ) • (1 : Matrix ν ν (Per p R)) := by
    ext i j
    change y i ⬝ᵥ x j = _
    obtain le | lt := le_or_gt (h i) (h j)
    · rw [dotProduct, Fintype.sum_eq_single j]
      · obtain rfl | ne := eq_or_ne i j
        · simp [(hx i).1, (hy i).1, ← ellMonomial_add, two_mul, Pi.add_def]
        · simp [ne, (hy i).2.1 j (le.lt_of_ne (T.inj.ne ne))]
      · intro l ne
        obtain k | k := (T.inj.ne ne).lt_or_gt
        · simp [(hx j).2.1 l k]
        · simp [(hy i).2.1 l (le.trans_lt k)]
    rw [Matrix.smul_apply, Matrix.one_apply_ne (ne_of_apply_ne h lt.ne'), smul_zero]
    refine eq_zero_of_twistedCoboundary_eq_zero hp (m := fun _ => κ + κ) (T.dom i j lt).2.2 fun w => ?_
    have : w.1 • (y i ⬝ᵥ x j) = (w.1 • y i) ⬝ᵥ (w.1 • x j) := by simp [dotProduct, Finset.smul_sum]
    rw [characterCoboundary_apply, div_div, div_eq_inv_mul, mul_val, mul_smul, this, ← smul_dotProduct, (hy i).2.2, smul_dotProduct,
      ← Matrix.dotProduct_mulVec, (hx j).2.2, dotProduct_smul, ← xz_const, xz_add, mul_comm (δ j)]
    simp only [smul_smul, ← mul_val, mul_assoc, inv_mul_cancel]; simp
  have r : IsLeftRegular (Matrix.of y).det := .of_mul (a := (Matrix.of x)ᵀ.det) <| by
    rw [mul_comm, ← Matrix.det_mul, e, Matrix.det_smul, Matrix.det_one, mul_one]
    exact IsLeftRegular.pow _ (eigen_ellMonomial R F _ hp).emb.injective
  exact (Matrix.isRegular_of_isLeftRegular_det r).left (by simp only [← Matrix.mul_assoc, e]; simp)

theorem exists_log {η : Kˣ →ₜ* Cˣ} {r : K.fixingSubgroup →ₜ* Matrix Unit Unit C} (hr : ∀ w, r (weilToGalois w) = ofChar η w) (o : AvoidsH2Collisions η)
    (a : ∀ m, Avoids η (mono m)) (pos : 0 < κ) (hw : ∀ σ : Emb p K, wt η σ = κ) :
    ∃ L : cocycles r →ₗ[C] Per p C, (∀ σ, ∃ b, val F σ (L b) ≠ 0) ∧
      ∀ b w, dd (η / xz C fun _ : Emb p K => κ) w (L b) = lk C F (fun _ => κ) * algebraMap C _ (b.1 (weilToGalois w) ()) := by
  classical
  obtain ⟨L, hL⟩ := (LinearMap.pi (dd (η / xz C fun _ : Emb p K => κ))).exists_leftInverse_of_injective <|
    LinearMap.ker_eq_bot'.2 fun z e => eq_zero_of_twistedCoboundary_eq_zero hp a (congrFun e)
  let T : cocycles r →ₗ[C] weil K → Per p C :=
    { toFun b w := lk C F (fun _ => κ) * algebraMap C _ (b.1 (weilToGalois w) ())
      map_add' _ _ := by ext; simp [mul_add]
      map_smul' _ _ := by ext; simp [Algebra.smul_def, mul_left_comm] }
  have key (b y) (e : ∀ w, dd (η / xz C fun _ : Emb p K => κ) w y = lk C F (fun _ => κ) * algebraMap C _ ((b : cocycles r).1 (weilToGalois w) ())) :
    (L ∘ₗ T) b = y := (congrArg L (funext e).symm).trans (LinearMap.congr_fun hL y)
  refine ⟨L ∘ₗ T, fun σ => ?_, fun b => ?_⟩
  · obtain ⟨y, d, ne⟩ : ∃ y, (∀ w, lk C F (fun _ => κ) ∣ dd (η / xz C fun _ : Emb p K => κ) w y) ∧ val F σ y ≠ 0 := by
      obtain ⟨s, c, P, v, -⟩ := exp_spec F hp (hw σ)
      refine ⟨(∏ τ ∈ {σ}ᶜ, F.ell C τ ^ κ) * s, fun w => ?_, ?_⟩
      · rw [polar_shift F hp (k := fun _ => κ) (shift_iff.2 (div_mul_cancel ..).symm) P rfl, ← mul_assoc, lk,
          Fintype.prod_eq_prod_compl_mul σ]
        exact dvd_mul_right ..
      · rw [map_mul, v, mul_one, val_prod F hp, map_ne_zero, Ne, per_prod F hp]; simp
    choose c hc using d
    have E := eigen_ellMonomial C F (fun _ => κ) hp
    have m := E.mem_cob (c := fun w _ => c w) hc
    rw [div_mul_cancel] at m
    obtain ⟨b, hb, e⟩ := exists_ofGal hr (cls _ fun w _ => c w)
    obtain ⟨x, hx⟩ := (cls_eq_iff (gal_mem hr hb) m).1 e
    use ⟨b, hb⟩
    rw [key _ (y + lk C F (fun _ => κ) * x ()) fun w => by
      rw [map_add, hc, E.characterCoboundary_eigen_mul, div_mul_cancel, ← cob_char x w (), hx]; simp [mul_sub]]
    rwa [map_add, map_mul, lk, val_prod F hp, (per_prod F hp _).2 ⟨Finset.mem_univ _, pos.ne'⟩, map_zero, zero_mul, add_zero]
  · have := kill F hp (k := 0) (j := fun _ => κ) (c := fun w i => algebraMap C _ (b.1 (weilToGalois w) i)) o a
    rw [show η / xz C (fun σ => ((0 : Emb p K → ℕ) σ : ℤ)) = η by simp [xz]] at this
    obtain ⟨y, hy⟩ := this (fun σ => ⟨pos, hw σ⟩) (gal_mem hr b.2)
    rwa [key b y hy]

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
