import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.PeriodFamilyDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Uniqueness.SemilinearAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Uniqueness.SenTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] (F : Frame K) {V : MatRep K.fixingSubgroup ν C} {h : ν → ℤ} {i j : ν} {k : ℕ}

theorem xz_nrm (k : ℤ) (w : weil K) : (xz C (fun _ => k) (recip w) : C) = nrm C w ^ k := by
  simp only [xz_apply, nrm, mono, Pi.one_apply, zpow_one, Finset.prod_zpow, map_zpow₀]
theorem nrm_ne (w : weil K) : nrm C w ≠ 0 := by rw [← zpow_one (nrm C w), ← xz_nrm]; exact Units.ne_zero _

theorem line (hp : p ≠ 2) (y : Per p C) : (∀ w : weil K, w.1 • y = nrm C w ^ k • y) ↔ ∃ a : C, y = a • lk C F fun _ => k := by
  simp only [lk, ← F.eigen_iff hp]; simp only [nrm, mono, Pi.one_apply, zpow_one, Finset.prod_pow, map_pow]
theorem weil_smul_periodPower (hp : p ≠ 2) (w : weil K) : w.1 • lk C F (fun _ => k) = nrm C w ^ k • lk C F fun _ => k :=
  (line F hp _).2 ⟨1, (one_smul ..).symm⟩ w

variable (o : IsOrd V h)
include o

theorem inj : h.Injective := fun i j e => by_contra fun n => by simpa [e] using o.gap n
theorem low (g) : Low h 0 (V g) := by simpa [Low] using o.tri g
theorem diag_mul (g g' i) : V (g * g') i i = V g i i * V g' i i := by rw [map_mul, (low o g).left (inj o) (low o g') (by simp)]
theorem diag_ne (g i) : V g i i ≠ 0 := fun e => by simpa [e] using diag_mul o g g⁻¹ i

def diagonalCharacter (i : ν) : K.fixingSubgroup →ₜ* Cˣ :=
  ⟨MonoidHom.toHomUnits ⟨⟨(V · i i), by simp⟩, (diag_mul o · · i)⟩,
    Units.continuous_iff.2 ⟨o.cont.matrix_elem i i, (o.cont.matrix_elem i i).comp continuous_inv⟩⟩

@[irreducible] def ch (i : ν) : Kˣ →ₜ* Cˣ := onUnits (diagonalCharacter o i)
theorem diagonalCharacter_apply (w) : (ch o i (recip w) : C) = V (weilToGalois w) i i := by rw [ch, onUnits_recip]; rfl

theorem weight_diagonalCharacter (σ : Emb p K) : wt (ch o i) σ = h i := by
  refine (wt_congr ((LocalCharacterWeights.eventually_norm p K).mono fun u n => ?_) σ).trans (wt_xz fun _ => h i)
  obtain ⟨w, rfl⟩ := recip_surjective u
  rw [Units.ext_iff, diagonalCharacter_apply, xz_nrm, o.wt w ((BlockBundleRank.ord_recip w).symm.trans (BlockBundleRank.ord_eq_zero.2 n))]

theorem wt_ratio (σ : Emb p K) : wt ⇑(ch o i / ch o j) σ = (h i - h j : ℤ) := by rw [wt_div, weight_diagonalCharacter, weight_diagonalCharacter, Int.cast_sub]
theorem pos_ratio (l : h j < h i) (σ) : Pos (ch o i / ch o j) σ := (BlockBundleRank.pos_iff (wt_ratio o σ)).2 (sub_pos.2 l)

open scoped GalAux in
theorem norm_diagonalCharacter (u) : ‖(ch o i u : C)‖ = 1 := by
  obtain ⟨w, rfl⟩ := recip_surjective u
  rw [ch, onUnits_recip]
  generalize diagonalCharacter o i = χ
  obtain ⟨M, b⟩ := (isCompact_range (Units.continuous_val.comp (map_continuous χ)).norm).bddAbove
  have this (g) : ‖(χ g : C)‖ ≤ 1 := not_lt.1 fun l => by
    obtain ⟨n, l⟩ := pow_unbounded_of_one_lt M l
    exact l.not_ge (b ⟨g ^ n, by simp⟩)
  exact (this _).antisymm ((inv_le_one₀ (by simp)).1 (by simpa using this (weilToGalois w)⁻¹))

theorem collision {m} {n : ℕ} (e : ch o i / ch o j = BlockBundleRank.X C m * BlockBundleRank.Abs K C ^ n) : h i = h j + n := by
  have := char0 p C
  obtain rfl : m = fun _ => h i - h j := funext fun σ => Int.cast_injective (α := C) (by
    rw [← wt_ratio o σ, e, wt_mul, wt_pow, BlockBundleRank.wt_X, BlockBundleRank.wt_Abs, mul_zero, add_zero])
  have lt : ‖(p : C)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap']; exact Padic.norm_p_lt_one
  have p0 : (p : C) ≠ 0 := NeZero.ne _
  have k := congr(‖($e (BlockBundleRank.P K) : C)‖)
  rw [div_val, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_diagonalCharacter, norm_diagonalCharacter, inv_one, one_mul, BlockBundleRank.mul_val, BlockBundleRank.X_P,
    ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val, BlockBundleRank.Abs_val, absK, ← BlockBundleRank.ord, BlockBundleRank.ord_P, map_zpow₀, map_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_add₀ p0, norm_zpow, eq_comm, zpow_eq_one_iff_right₀ (norm_nonneg _) lt.ne, Finset.sum_const, Finset.card_univ,
    BlockBundleRank.card_emb, nsmul_eq_mul] at k
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne') (by linear_combination k)

theorem ratio_ne (n : i ≠ j) (m) : ch o i / ch o j ≠ BlockBundleRank.X C m := fun e =>
  n (inj o (by simpa using collision (n := 0) o (e.trans (by rw [pow_zero, mul_one]))))

variable {f : K.fixingSubgroup → C}

theorem gal_cls (ct : Continuous f) (mul : ∀ g g', f (g * g') = V g i i * f g' + f g * V g' j j) :
    ∃ b ∈ Z1 (ofChar (ch o i / ch o j)), (∀ w, b w () = (↑(ch o j (recip w))⁻¹ : C) • algebraMap C _ (f (weilToGalois w))) ∧
      (cls (ofChar (ch o i / ch o j)) b = 0 → ∃ a, ∀ g, f g = V g i i * a - a * V g j j) := by
  have n := diag_ne o
  have ci := (o.cont.matrix_elem j j).inv₀ (n · j)
  obtain ⟨r, hr⟩ : ∃ r : K.fixingSubgroup →ₜ* Matrix Unit Unit C, ∀ g a b, r g a b = (V g j j)⁻¹ * V g i i :=
    ⟨⟨⟨⟨fun g => .of fun _ _ => (V g j j)⁻¹ * V g i i, by ext; simp⟩, fun g g' => by ext; simp [-map_mul, diag_mul o, Matrix.mul_apply]; ring⟩,
      continuous_matrix fun _ _ => ci.mul (o.cont.matrix_elem i i)⟩, fun _ _ _ => rfl⟩
  have e (w) : r (weilToGalois w) = ofChar (ch o i / ch o j) w := by ext; rw [hr, ofChar_apply, div_val]; simp [diagonalCharacter_apply]
  have z : (fun g _ => (V g j j)⁻¹ * f g) ∈ Blk.cocycles r := ⟨continuous_pi fun _ => ci.mul ct, fun g g' => by
    ext; simp [-map_mul, diag_mul o, mul, Matrix.mulVec, dotProduct, hr]; field_simp [n]; ring⟩
  refine ⟨_, gal_mem e z, fun w => by simp [diagonalCharacter_apply, Algebra.smul_def], fun k => ((ofGal_eq_zero e z).1 k).imp' (· ()) fun a k g => ?_⟩
  have := congr($(k g) ())
  have := n g j
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, hr, Fintype.sum_unique, PUnit.default_eq_unit] at *
  grind

variable (hp : p ≠ 2)
include hp

theorem neg_split [HasQuad K] (l : h i < h j) (ct : Continuous f) (mul : ∀ g g', f (g * g') = V g i i * f g' + f g * V g' j j)
    (dr : ∀ σ (k : ℕ), Triv (F.ell C σ ^ k) (ch o i) (ch o j) fun w => algebraMap C _ (f (weilToGalois w))) :
    ∃ a, ∀ g, f g = V g i i * a - a * V g j j := by
  obtain ⟨b, m, e, z⟩ := gal_cls o ct mul
  obtain ⟨k, hk⟩ := Int.le.dest (show h i - h j ≤ 1 by omega)
  choose x b' d using triv_iff.1 (triv_lk_of_forall_triv_pow F hp (dr · k))
  simp only [← e] at d
  obtain ⟨m', e'⟩ := (eigen_ellMonomial C F (fun _ => k) hp).mem_of (c := fun w _ => b' w) m d
  obtain ⟨δ, s⟩ := BlockBundleRank.exists_up (ch o i / ch o j) fun _ => k
  rw [← shift_iff.1 s] at m'
  have w (σ : Emb p K) : wt δ σ = (1 : ℕ) := by rw [shift_wt s, wt_ratio]; simpa using congr(($hk : C))
  have E := eq_div_of_mul_eq' (BlockBundleRank.shift_iff.1 s).symm
  obtain ⟨B, hB⟩ := F.exists_basis_exp hp (fun σ => ⟨1, one_pos, w σ⟩)
    (fun m _ => BlockBundleRank.avoids2.2 fun e => by
      rw [e, mul_div_right_comm, ← BlockBundleRank.X_sub, ← pow_one (BlockBundleRank.Abs K C)] at E
      have := collision o E; omega)
    fun m => BlockBundleRank.avoids0.2 fun e => by rw [e, ← BlockBundleRank.X_sub] at E; exact ratio_ne o (ne_of_apply_ne h l.ne) _ E
  have : F.shift s = 0 := B.ext fun σ => by rw [hB]; exact shift_exp_zero F hp s (w σ) (by omega)
  exact z (by rw [← e', ← shift_cls F s m', this]; rfl)

theorem no_period (n : i ≠ j) (k : ℤ) {y : Per p C} (e : ∀ w, V (weilToGalois w) i i • w.1 • y = nrm C w ^ k • V (weilToGalois w) j j • y) : y = 0 := by
  by_contra ne
  obtain ⟨m, E⟩ := exists_mono (δ := ch o i / (xz C (fun _ => k) * ch o j)) hp (fun w =>
    (Units.isUnit _).smul_eq_zero.1 ((smul_twistedCoboundary_div w).trans (by rw [BlockBundleRank.mul_val, diagonalCharacter_apply, diagonalCharacter_apply, xz_nrm, e, mul_smul, sub_self]))) ne
  rw [div_mul_eq_div_div_swap, div_eq_iff_eq_mul, ← xz_neg, ← xz_add] at E
  exact ratio_ne o n _ (E.trans (ContinuousMonoidHom.ext fun u => Units.ext ((xz_apply ..).trans (BlockBundleRank.X_val u).symm)))

variable {y : ν → Per p C}

omit hp in
theorem sum_lead {A : Matrix ν ν C} (t : Low h 0 A) (z : ∀ a, h j < h a → y a = 0) : ∑ a, A a j • y a = A j j • y j :=
  Fintype.sum_eq_single j fun a n => ((inj o).ne n).lt_or_gt.elim (fun _ => by rw [t a j (by omega), zero_smul]) fun l => by rw [z a l, smul_zero]

theorem row_zero (e : ∀ w b, h j ≤ h b → V (weilToGalois w) i i • w.1 • y b = nrm C w ^ k • ∑ a, V (weilToGalois w) a b • y a) (z : h j ≤ h i → y i = 0) :
    y j = 0 := by
  induction j using down h with | _ j ih
  obtain rfl | n := eq_or_ne i j
  · exact z le_rfl
  exact no_period o hp n k fun w => by
    rw [e w j le_rfl, zpow_natCast, sum_lead o (low o _) fun a l => ih a l (fun w b _ => e w b (by omega)) fun _ => z (by omega)]

omit o hp in
variable (V i k) in
def rows : Submodule C (ν → Per p C) where
  carrier := {y | ∀ w j, V (weilToGalois w) i i • w.1 • y j = nrm C w ^ k • ∑ a, V (weilToGalois w) a j • y a}
  zero_mem' := by simp
  add_mem' a b w j := by simp only [Pi.add_apply, smul_add, a w j, b w j, Finset.sum_add_distrib]
  smul_mem' t y a w j := by simp only [Pi.smul_apply, smul_comm w.1 t, smul_comm (_ : C) t, a w j, ← Finset.smul_sum]

theorem row_tri (e : y ∈ rows V i k) (j) (l : h i < h j) : y j = 0 := row_zero o hp (fun w b _ => e w b) (absurd · l.not_ge)
theorem row_eq_zero (e : y ∈ rows V i k) (z : y i = 0) : y = 0 := funext fun _ => row_zero o hp (fun w b _ => e w b) fun _ => z

theorem row_lead (e : y ∈ rows V i k) : ∃ a : C, (y ≠ 0 → a ≠ 0) ∧ y i = a • lk C F fun _ => k :=
  ((line F hp (y i)).1 fun w => smul_right_injective _ (diag_ne o (weilToGalois w) i) (by
    beta_reduce; rw [e w i, sum_lead o (low o _) (row_tri o hp e), smul_comm])).imp fun a k =>
      ⟨mt fun z => row_eq_zero o hp e (by rw [k, z, zero_smul]), k⟩

theorem row_line (e : y ∈ rows V i k) (ne : y ≠ 0) {z} (e' : z ∈ rows V i k) : ∃ a : C, z = a • y := by
  obtain ⟨F⟩ := nonempty_frame K hp
  obtain ⟨a, n, ha⟩ := row_lead F o hp e
  obtain ⟨b, -, hb⟩ := row_lead F o hp e'
  exact ⟨b / a, sub_eq_zero.1 (row_eq_zero o hp (sub_mem e' (Submodule.smul_mem _ _ e)) (by simp [ha, hb, smul_smul, n ne]))⟩

end ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
