import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.CayleyHamilton
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Splitting

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G]
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d)

section sec

variable {r : ℝ} {B}

theorem idempotentBundleSections_add_mem {v w} (hv : v ∈ idempotentBundleSections (B.e r) r) (hw : w ∈ idempotentBundleSections (B.e r) r) :
    v + w ∈ idempotentBundleSections (B.e r) r :=
  ⟨fun i => Subring.add_mem _ (hv.1 i) (hw.1 i), by rw [Matrix.mulVec_add, hv.2, hw.2]⟩

theorem idempotentBundleSections_sub_mem {v w} (hv : v ∈ idempotentBundleSections (B.e r) r) (hw : w ∈ idempotentBundleSections (B.e r) r) :
    v - w ∈ idempotentBundleSections (B.e r) r :=
  ⟨fun i => Subring.sub_mem _ (hv.1 i) (hw.1 i), by rw [Matrix.mulVec_sub, hv.2, hw.2]⟩

theorem idempotentBundleSections_smul_mem {f} (hf : f ∈ tateAlgebraEqualRadius C' g r) {w} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    f • w ∈ idempotentBundleSections (B.e r) r :=
  ⟨fun i => Subring.mul_mem _ hf (hw.1 i), by rw [Matrix.mulVec_smul, hw.2]⟩

theorem C_mem_tateAlgebraEqualRadius₂ (a : C') : (MvPowerSeries.C a : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r :=
  MvPowerSeries.isRestricted_C _ a

theorem idempotentBundleSections_C_smul_mem (a : C') {w} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w ∈ idempotentBundleSections (B.e r) r :=
  idempotentBundleSections_smul_mem (C_mem_tateAlgebraEqualRadius₂ a) hw

theorem normalizedShiftedConnection_mem_sections {x la' : C'} (hr : r ∈ admissibleNormRadii C' p) {w} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    normalizedShiftedConnection B x la' w ∈ idempotentBundleSections (B.e r) r :=
  idempotentBundleSections_C_smul_mem _ (idempotentBundleSections_sub_mem (B.connectionMem r hr w hw) (idempotentBundleSections_C_smul_mem _ hw))

theorem idempotent_mulVec_mem_sections (hr : r ∈ admissibleNormRadii C' p) {w : Fin B.n → MvPowerSeries (Fin g) C'}
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) : (B.e r).mulVec w ∈ idempotentBundleSections (B.e r) r := by
  refine ⟨fun i => ?_, ?_⟩
  · change (∑ j, B.e r i j * w j) ∈ tateAlgebraEqualRadius C' g r
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (B.e_mem r hr i j) (hw j)
  · rw [Matrix.mulVec_mulVec, B.e_idem r hr]

end sec

abbrev uniformPolyradius (g : ℕ) (r : ℝ) : Fin g → ℝ := fun _ => r

def tateVectorToSeries {n : ℕ} {r : ℝ} (w : Fin n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) : Fin n → MvPowerSeries (Fin g) C' :=
  fun i => (w i : MvPowerSeries (Fin g) C')

theorem tateVectorToSeries_mem {n : ℕ} {r : ℝ} (w : Fin n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) :
    ∀ i, tateVectorToSeries w i ∈ tateAlgebraEqualRadius C' g r := fun i => (w i).2

variable {r : ℝ} (hr : r ∈ admissibleNormRadii C' p)

def bundleIdempotentTate : Matrix (Fin B.n) (Fin B.n) (polyradiusTateAlgebra C' g (uniformPolyradius g r)) :=
  fun i j => ⟨B.e r i j, B.e_mem r hr i j⟩

theorem bundleIdempotentTate_map : (bundleIdempotentTate B hr).map Subtype.val = B.e r := by
  ext i j; rfl

theorem tateVectorToSeries_mulVec (w : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) :
    tateVectorToSeries ((bundleIdempotentTate B hr).mulVec w) = (B.e r).mulVec (tateVectorToSeries w) := by
  funext i
  simp [tateVectorToSeries, Matrix.mulVec, dotProduct, bundleIdempotentTate]


theorem tateVectorToSeries_sec {w : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)} (hw : (bundleIdempotentTate B hr).mulVec w = w) :
    tateVectorToSeries w ∈ idempotentBundleSections (B.e r) r :=
  ⟨tateVectorToSeries_mem w, by rw [← tateVectorToSeries_mulVec B hr, hw]⟩

theorem tateVectorToSeries_injective : Function.Injective (tateVectorToSeries (C' := C') (g := g) (n := B.n) (r := r)) := by
  intro v w h
  funext i
  exact Subtype.ext (congrFun h i)

variable (hd : ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r ∧
  polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r)

def scaledDerivationTate (la' : C') : polyradiusTateAlgebra C' g (uniformPolyradius g r) →+ polyradiusTateAlgebra C' g (uniformPolyradius g r) where
  toFun f := ⟨MvPowerSeries.C la'⁻¹ * d f, Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₂ _) (hd f f.2).1⟩
  map_zero' := by ext1; simp
  map_add' f h := by ext1; simp [mul_add]

def scaledConnectionTate (x la' : C') : (Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) →+
    (Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) where
  toFun w := fun i => ⟨normalizedShiftedConnection B x la' ((B.e r).mulVec (tateVectorToSeries w)) i,
    (normalizedShiftedConnection_mem_sections hr (idempotent_mulVec_mem_sections hr (tateVectorToSeries_mem w))).1 i⟩
  map_zero' := by
    funext i; apply Subtype.ext
    have h0 : tateVectorToSeries (0 : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) = 0 := by funext j; rfl
    simp [h0, normalizedShiftedConnection, shiftedConnection]
  map_add' v w := by
    funext i; apply Subtype.ext
    have : tateVectorToSeries (v + w) = tateVectorToSeries v + tateVectorToSeries w := by funext j; simp [tateVectorToSeries]
    simp only [this, Matrix.mulVec_add, normalizedShiftedConnection, shiftedConnection, map_add, smul_add, Pi.add_apply,
      Subring.coe_add]
    simp only [smul_sub, smul_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem tateVectorToSeries_scaledConnectionTate (x la' : C') (w) :
    tateVectorToSeries (scaledConnectionTate B hr x la' w) = normalizedShiftedConnection B x la' ((B.e r).mulVec (tateVectorToSeries w)) := rfl

theorem rpow_neg_half_eq_inv_sqrt (hp : 0 < p) : ((p : ℝ) ^ (-(1 / 2 : ℝ))) = (Real.sqrt p)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg p), ← Real.sqrt_eq_rpow]

include hr in
theorem admissible_radius_pos (hp : 0 < p) : 0 < r := by
  have h := hr.1
  rw [rpow_neg_half_eq_inv_sqrt hp] at h
  exact lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp))) h

include hr in
theorem inv_radius_le_sqrt_prime (hp : 0 < p) : r⁻¹ ≤ Real.sqrt p := by
  have h := hr.1
  rw [rpow_neg_half_eq_inv_sqrt hp] at h
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  calc r⁻¹ ≤ ((Real.sqrt p)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hs) h
    _ = Real.sqrt p := inv_inv _

theorem scaledConnectionTate_fix (x la' : C') {v : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)}
    (hv : (bundleIdempotentTate B hr).mulVec v = v) :
    tateVectorToSeries (scaledConnectionTate B hr x la' v) = normalizedShiftedConnection B x la' (tateVectorToSeries v) := by
  rw [tateVectorToSeries_scaledConnectionTate, ← tateVectorToSeries_mulVec B hr, hv]

theorem scaledConnectionTate_mem (x la' : C') (v : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) :
    (bundleIdempotentTate B hr).mulVec (scaledConnectionTate B hr x la' v) = scaledConnectionTate B hr x la' v := by
  apply tateVectorToSeries_injective B
  rw [tateVectorToSeries_mulVec B hr, tateVectorToSeries_scaledConnectionTate]
  exact (normalizedShiftedConnection_mem_sections hr (idempotent_mulVec_mem_sections hr (tateVectorToSeries_mem v))).2

theorem scaledConnectionTate_iter (x la' : C') {v : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)}
    (hv : (bundleIdempotentTate B hr).mulVec v = v) (k : ℕ) :
    tateVectorToSeries ((scaledConnectionTate B hr x la')^[k] v) = (normalizedShiftedConnection B x la')^[k] (tateVectorToSeries v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    apply scaledConnectionTate_fix
    cases k with
    | zero => exact hv
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact scaledConnectionTate_mem B hr x la' _

theorem bundleIdempotentTate_col (j : Fin B.n) :
    (bundleIdempotentTate B hr).mulVec (fun l => bundleIdempotentTate B hr l j) = fun l => bundleIdempotentTate B hr l j := by
  apply tateVectorToSeries_injective B
  rw [tateVectorToSeries_mulVec B hr]
  funext l
  have := congrFun (congrFun (B.e_idem r hr) l) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, tateVectorToSeries, bundleIdempotentTate] using this

def bundleOperatorData (hp : 0 < p) (x la' : C') (hla : (p : ℝ) < ‖la'‖) (n0 : ℕ)
    (hdec : ∀ j i, polyradiusGaussNorm (fun _ : Fin g => r)
      ((normalizedShiftedConnection B x la')^[n0 + 1] (fun l => B.e r l j) i) ≤ 1) :
    gaussPointOperatorData (C' := C') (uniformPolyradius g r) B.n B.m where
  e := bundleIdempotentTate B hr
  e_idem := by
    refine Matrix.ext fun i j => Subtype.ext ?_
    have := congrFun (congrFun (B.e_idem r hr) i) j
    simpa [Matrix.mul_apply, bundleIdempotentTate] using this
  e_tr := by
    apply Subtype.ext
    have := B.e_rank r hr
    simpa [Matrix.trace, bundleIdempotentTate] using this
  D := scaledDerivationTate hd la'
  D_leib a b := by
    apply Subtype.ext
    show MvPowerSeries.C la'⁻¹ * d ((a : MvPowerSeries (Fin g) C') * (b : MvPowerSeries (Fin g) C')) =
      MvPowerSeries.C la'⁻¹ * d (a : MvPowerSeries (Fin g) C') * (b : MvPowerSeries (Fin g) C') +
        (a : MvPowerSeries (Fin g) C') * (MvPowerSeries.C la'⁻¹ * d (b : MvPowerSeries (Fin g) C'))
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  ε0 := Real.sqrt p / ‖la'‖
  ε0_nn := div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  ε0_le := by
    have hla0 : 0 < ‖la'‖ := lt_of_le_of_lt (Nat.cast_nonneg p) hla
    rw [div_le_one hla0]
    refine le_trans ?_ hla.le
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  D_le f := by
    have hr0 := admissible_radius_pos hr hp
    have hrh : ∀ _ : Fin g, 0 < r := fun _ => hr0
    change polyradiusGaussNorm (fun _ : Fin g => r) (MvPowerSeries.C la'⁻¹ * d f) ≤ _
    rw [polyradiusGaussNorm_mul hrh (C_mem_tateAlgebraEqualRadius₂ _) (hd f f.2).1, polyradiusGaussNorm_C, norm_inv]
    have h1 := (hd f f.2).2
    have hg : 0 ≤ polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C') :=
      polyradiusGaussNorm_nonneg _ _
    calc ‖la'‖⁻¹ * polyradiusGaussNorm (fun _ : Fin g => r) (d f)
        ≤ ‖la'‖⁻¹ * (polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C') / r) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖la'‖⁻¹ * (r⁻¹ * polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C')) := by
          rw [div_eq_inv_mul]
      _ ≤ ‖la'‖⁻¹ * (Real.sqrt p * polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C')) := by
          gcongr; exact inv_radius_le_sqrt_prime hr hp
      _ = Real.sqrt p / ‖la'‖ * polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C') := by
          ring
  U := scaledConnectionTate B hr x la'
  U_mem w _ := by
    apply tateVectorToSeries_injective B
    rw [tateVectorToSeries_mulVec B hr, tateVectorToSeries_scaledConnectionTate]
    exact (normalizedShiftedConnection_mem_sections hr (idempotent_mulVec_mem_sections hr (tateVectorToSeries_mem w))).2
  U_leib f w hw := by
    apply tateVectorToSeries_injective B
    have hsec := tateVectorToSeries_sec B hr hw
    have hfw : (bundleIdempotentTate B hr).mulVec (f • w) = f • w := by rw [Matrix.mulVec_smul, hw]
    have e1 : tateVectorToSeries (f • w) = (f : MvPowerSeries (Fin g) C') • tateVectorToSeries w := by
      funext i; simp [tateVectorToSeries]
    have e2 : ∀ (h : polyradiusTateAlgebra C' g (uniformPolyradius g r)) (v : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)),
        tateVectorToSeries (h • v) = (h : MvPowerSeries (Fin g) C') • tateVectorToSeries v := by
      intro h v; funext i; simp [tateVectorToSeries]
    have e3 : ∀ v v' : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r),
        tateVectorToSeries (v + v') = tateVectorToSeries v + tateVectorToSeries v' := by
      intro v v'; funext i; simp [tateVectorToSeries]
    rw [e3, e2, e2, tateVectorToSeries_scaledConnectionTate, tateVectorToSeries_scaledConnectionTate, ← tateVectorToSeries_mulVec B hr, ← tateVectorToSeries_mulVec B hr, hfw, hw, e1]
    simp only [normalizedShiftedConnection, shiftedConnection]
    rw [B.nabla_leibniz r hr _ f.2 _ hsec]
    simp only [scaledDerivationTate, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  n0 := n0
  decay j i := by
    have h := congrFun (scaledConnectionTate_iter B hr x la' (bundleIdempotentTate_col B hr j) (n0 + 1)) i
    have hc : tateVectorToSeries (fun l => bundleIdempotentTate B hr l j) = fun l => B.e r l j := rfl
    rw [hc] at h
    change polyradiusGaussNorm (fun _ : Fin g => r) (tateVectorToSeries _ i) ≤ 1
    rw [h]
    exact hdec j i

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
