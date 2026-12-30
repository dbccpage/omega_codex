import Gln.ArtinConjecture.GaloisFields.Adeles.VolumeGrowth.BoundedElementsKey
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanDecompositionKey
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem one_add_bound (U D : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) (X e : ℝ) (hX : 0 ≤ X)
    (hU : ∀ i j (w : InfinitePlace k), ‖U i j w‖ ≤ X) (hD : ∀ i j (w : InfinitePlace k), ‖D i j w‖ ≤ e)
    (h : r * X * e ≤ 1) : ∀ i j (w : InfinitePlace k), ‖(1 + U * D) i j w‖ ≤ 2 := by
  intro i j w
  rw [add_ent]
  have h1 := one_ent (k := k) i j w
  have h2 := mul_ent U D X e hX hU hD i j w
  have h3 := norm_add_le ((1 : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) i j w) ((U * D) i j w)
  linarith

def cell (δ : ℝ) (x : GL (Fin r) (InfiniteAdeles k)) : Fin r → Fin r → InfinitePlace k → ℤ × ℤ := fun i j w =>
  (⌊(InfinitePlace.Completion.extensionEmbedding w (x.val i j w)).re / δ⌋,
   ⌊(InfinitePlace.Completion.extensionEmbedding w (x.val i j w)).im / δ⌋)

theorem floor_close (a b δ : ℝ) (hδ : 0 < δ) (h : ⌊a / δ⌋ = ⌊b / δ⌋) : |a - b| < δ := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
  exact this

theorem cell_close (δ : ℝ) (hδ : 0 < δ) (x p : GL (Fin r) (InfiniteAdeles k)) (h : cell δ x = cell δ p) (i j : Fin r)
    (w : InfinitePlace k) : ‖x.val i j w - p.val i j w‖ ≤ 2 * δ := by
  have h1 := congrArg Prod.fst (congrFun (congrFun (congrFun h i) j) w)
  have h2 := congrArg Prod.snd (congrFun (congrFun (congrFun h i) j) w)
  simp only [cell] at h1 h2
  have c1 := floor_close _ _ δ hδ h1
  have c2 := floor_close _ _ δ hδ h2
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
  rw [← dist_eq_norm, ← hi.dist_eq, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

theorem floor_mem (y X δ : ℝ) (hδ : 0 < δ) (hy : |y| ≤ X) :
    ⌊y / δ⌋ ∈ Finset.Icc (-⌈X / δ⌉) ⌈X / δ⌉ := by
  have hc := Int.le_ceil (X / δ)
  have h1 : -(X / δ) ≤ y / δ := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le hy) hδ.le
  have h2 : y / δ ≤ X / δ := div_le_div_of_nonneg_right (le_of_abs_le hy) hδ.le
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]; push_cast; linarith
  · exact (Int.floor_mono h2).trans (Int.floor_le_ceil _)

theorem cover (hr : 0 < r) : ∃ C₀ : ℝ, ∃ B₀ : ℕ, ∀ X : ℝ, 1 ≤ X → ∃ P : Finset (GL (Fin r) (InfiniteAdeles k)),
    (P.card : ℝ) ≤ C₀ * X ^ B₀ ∧ ∀ x ∈ BoundedArchimedeanElements (k := k) X, ∃ p ∈ P, p⁻¹ * x ∈ BoundedArchimedeanElements (k := k) 2 := by
  refine ⟨(121 * (r : ℝ) ^ 2) ^ (Fintype.card (InfinitePlace k) * r * r), 4 * Fintype.card (InfinitePlace k) * r * r,
    fun X hX => ?_⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = 1 / (4 * r * X) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hXδ : X / δ = 4 * r * X ^ 2 := by rw [hδd]; field_simp
  obtain ⟨M, hMd⟩ : ∃ M : ℤ, M = ⌈X / δ⌉ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMd]; exact Int.ceil_nonneg (by positivity)
  have hM1 : (M : ℝ) < 4 * r * X ^ 2 + 1 := by rw [hMd, ← hXδ]; exact Int.ceil_lt_add_one _
  let I := Finset.Icc (-M) M
  have hIc : ((I.card : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
    have h0 : (0 : ℤ) ≤ M + 1 - -M := by omega
    have h1 : ((I.card : ℕ) : ℤ) = M + 1 - -M := by simp only [I, Int.card_Icc]; exact Int.toNat_of_nonneg h0
    have h2 := congrArg (fun z : ℤ => (z : ℝ)) h1
    push_cast at h2; linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hrX : 1 ≤ r * X ^ 2 := by nlinarith
  have hI : ((I.card : ℕ) : ℝ) ≤ 11 * r * X ^ 2 := by rw [hIc]; nlinarith
  let box : Finset (Fin r → Fin r → InfinitePlace k → ℤ × ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Fintype.piFinset fun _ => I ×ˢ I
  let sel : (Fin r → Fin r → InfinitePlace k → ℤ × ℤ) → GL (Fin r) (InfiniteAdeles k) := fun c =>
    if h : ∃ x ∈ BoundedArchimedeanElements (k := k) X, cell δ x = c then h.choose else 1
  refine ⟨box.image sel, ?_, ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    have hcard : box.card = (((I.card * I.card) ^ Fintype.card (InfinitePlace k)) ^ r) ^ r := by
      simp [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_product]
    rw [hcard]
    push_cast
    calc ((((I.card : ℝ) * I.card) ^ Fintype.card (InfinitePlace k)) ^ r) ^ r
        ≤ ((((11 * r * X ^ 2 : ℝ) * (11 * r * X ^ 2)) ^ Fintype.card (InfinitePlace k)) ^ r) ^ r := by
          gcongr
      _ = (121 * (r : ℝ) ^ 2) ^ (Fintype.card (InfinitePlace k) * r * r) *
          X ^ (4 * Fintype.card (InfinitePlace k) * r * r) := by ring
  · intro x hx
    have hcx : cell δ x ∈ box := by
      simp only [box, Fintype.mem_piFinset, Finset.mem_product]
      intro i j w
      have hn := (hx i j w).1
      have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
      have e : ‖InfinitePlace.Completion.extensionEmbedding w (x.val i j w)‖ = ‖x.val i j w‖ := by
        rw [← dist_zero_right, ← dist_zero_right (x.val i j w),
          ← map_zero (InfinitePlace.Completion.extensionEmbedding w), hi.dist_eq]
      rw [← e] at hn
      have a1 := (Complex.abs_re_le_norm (InfinitePlace.Completion.extensionEmbedding w (x.val i j w))).trans hn
      have a2 := (Complex.abs_im_le_norm (InfinitePlace.Completion.extensionEmbedding w (x.val i j w))).trans hn
      refine ⟨?_, ?_⟩
      · have := floor_mem _ X δ hδ a1; rw [← hMd] at this; exact this
      · have := floor_mem _ X δ hδ a2; rw [← hMd] at this; exact this
    have hex : ∃ y ∈ BoundedArchimedeanElements (k := k) X, cell δ y = cell δ x := ⟨x, hx, rfl⟩
    refine ⟨hex.choose, Finset.mem_image.2 ⟨cell δ x, hcx, dif_pos hex⟩, ?_⟩
    obtain ⟨hpA, hpc⟩ := hex.choose_spec
    have hXe : r * X * (2 * δ) ≤ 1 := by
      have : r * X * (2 * δ) = 1 / 2 := by rw [hδd]; field_simp; ring
      linarith
    intro i j w
    constructor
    · have e1 : ((hex.choose)⁻¹ * x).val = 1 + ((hex.choose)⁻¹).val * (x.val - (hex.choose).val) := by
        rw [Units.val_mul, mul_sub, Units.inv_mul]; abel
      rw [e1]
      exact one_add_bound _ _ X (2 * δ) (by linarith) (fun i j w => (hpA i j w).2)
        (fun i j w => by rw [sub_ent]; exact cell_close δ hδ x _ hpc.symm i j w) hXe i j w
    · have e2 : (((hex.choose)⁻¹ * x)⁻¹ : GL (Fin r) (InfiniteAdeles k)).val = 1 + (x⁻¹).val * ((hex.choose).val - x.val) := by
        rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_sub, Units.inv_mul]; abel
      rw [e2]
      exact one_add_bound _ _ X (2 * δ) (by linarith) (fun i j w => (hx i j w).2)
        (fun i j w => by rw [sub_ent]; exact cell_close δ hδ _ x hpc i j w) hXe i j w

end ArtinGaloisProofs.ArchimedeanDecompositionKey
