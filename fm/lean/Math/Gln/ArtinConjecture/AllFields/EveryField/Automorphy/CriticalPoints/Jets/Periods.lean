import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.ExpLog
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.ScalarChange
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open scoped Matrix
open scoped TensorProduct Topology
open NormedSpace (exp)
variable {p : ℕ} [Fact p.Prime] {O C : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [Algebra O C] {n : ℕ} {E 𝒦 : PField p}
  [FiniteDimensional ℚ_[p] 𝒦] {R : ArtinLocalAlgebra C}

theorem log_mem (hp : 2 < p) (F : Subfield ℂ_[p]) (cl : IsClosed (F : Set ℂ_[p])) {l : ℂ_[p]} (h : ‖l‖ ≤ (p : ℝ)⁻¹) {q : ℕ} (ne : q ≠ 0) (m : exp l ^ q ∈ F) : l ∈ F := by
  have d := ((hasDerivAt_exp_zero_of_radius_pos (Metric.pos_of_mem_eball (An.WeightCharacter.mem_radius hp h))).comp_of_eq 0 (hasDerivAt_mul_const l) (zero_mul l).symm).tendsto_slope_zero
  have t : Tendsto (fun k : ℕ => ((q * p ^ k : ℕ) : ℂ_[p])) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (An.WeightCharacter.norm_p.trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.le)))).const_mul (q : ℂ_[p]),
    .of_forall fun k => Nat.cast_ne_zero.2 (mul_ne_zero ne (NeZero.ne _))⟩
  rw [one_mul] at d
  refine cl.mem_of_tendsto (d.comp t) (.of_forall fun k => ?_)
  simp only [comp_apply, zero_add, zero_mul, NormedSpace.exp_zero, An.WeightCharacter.exp_nat hp h, pow_mul]
  exact F.mul_mem (inv_mem (natCast_mem _ _)) (sub_mem (pow_mem m _) (one_mem _))

theorem pow_jet (hE : IntermediateField.normalClosure ℚ_[p] 𝒦 (PadicAlgCl p) ≤ E) {B : Dom E} {w : B} {X} (h : EveryFieldAutomorphy.IsPow D.toConst w X) (nu : ¬ IsUnit w) {f : B →+* R}
    (lin : ∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = algebraMap C R (algebraMap (PadicAlgCl p) C a)) {s : L.Blk.weil 𝒦} {l : ℂ_[p]} (le : ‖l‖ ≤ ‖(p : ℂ_[p])‖)
    (e : exp l ^ (p ^ 2 - 1) = (EveryFieldAutomorphy.chi D.toConst s : ℂ_[p]) ^ (p ^ 2 - 1)) {m} (z : f w ^ m = 0) :
    f (X (L.Blk.weilToGalois s)) = ∑ k ∈ .range m, (algebraMap _ C l ^ k / k.factorial) • f w ^ k := by
  have hp : 2 < p := by have := D.B.seven_le; omega
  have le' := le.trans_eq An.WeightCharacter.norm_p
  have := B.fd
  let j := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp E.val
  have mem := log_mem hp j.toRingHom.fieldRange (LinearMap.range j.toLinearMap).closed_of_finiteDimensional le' (q := p ^ 2 - 1) (Nat.sub_ne_zero_of_lt (by nlinarith))
    (by rw [e]; exact Subfield.pow_mem j.toRingHom.fieldRange ⟨⟨EveryFieldAutomorphy.chi D.toConst s, mul_mem (prod_mem fun σ _ => zpow_mem (hE (AlgHom.fieldRange_le_normalClosure σ ⟨_, rfl⟩)) _) (zpow_mem (natCast_mem _ _) _)⟩, rfl⟩ _)
  have (k : ℕ) : ∃ c : IntegerSubring₂ E, algebraMap _ ℂ_[p] c.1 = l ^ k / k.factorial := by
    obtain ⟨c, (e : algebraMap _ ℂ_[p] c.1 = _)⟩ := div_mem (pow_mem mem k) (natCast_mem _ k.factorial)
    exact ⟨⟨c, c.2, by rw [← norm_algebraMap' ℂ_[p] c.1, e]; exact (An.WeightCharacter.norm_term' hp le' k).trans (An.WeightCharacter.sqrt_pow_le k)⟩, e⟩
  choose c hc using this
  obtain ⟨Y, dv⟩ : ∃ Y, ∀ m, w ^ m ∣ ∑ k ∈ .range m, algebraMap _ B (c k) * w ^ k - Y := by
    obtain ⟨F, x⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal B) (fun _ : Unit => w) fun _ => nu
    refine ⟨F (PowerSeries.mk c), fun m => ?_⟩
    have : PowerSeries.X ^ m ∣ ∑ k ∈ .range m, c k • PowerSeries.X ^ k - PowerSeries.mk c := PowerSeries.X_pow_dvd_iff.2 fun i l => by simp [PowerSeries.coeff_X_pow, l]
    simpa only [PowerSeries.X, map_pow, map_sub, map_sum, Algebra.smul_def, map_mul, F.commutes, x] using map_dvd F this
  obtain rfl : X (L.Blk.weilToGalois s) = Y := sub_eq_zero.1 <| B.dense _ fun b _ => by
    let g := (algebraMap _ ℂ_[p]).comp b.f
    have ng (a) : ‖g a‖ = ‖b.f a‖ := norm_algebraMap' ℂ_[p] (b.f a)
    have gc (k) : g (algebraMap _ B (c k)) = _ := (congrArg _ (b.lin _)).trans (hc k)
    rw [map_sub, sub_eq_zero]
    refine (algebraMap _ ℂ_[p]).injective ((h.2 b s l le e).trans (tendsto_nhds_unique (b := g Y) (An.WeightCharacter.hasSum_exp hp (An.WeightCharacter.mul_le ((ng w).trans_le (b.le w)) le')).tendsto_sum_nat ?_))
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun m => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (b.lt w nu)))
    obtain ⟨a, e⟩ := dv m
    have e := congrArg g e
    simp only [map_sub, map_sum, map_mul, map_pow, gc, div_mul_eq_mul_div, ← mul_pow, mul_comm l] at e
    rw [e, norm_mul, norm_pow, ng, ng]; exact mul_le_of_le_one_right (by positivity) (b.le a)
  have k := map_dvd f (dv m)
  rw [map_pow, z, zero_dvd_iff, map_sub, sub_eq_zero] at k
  simp only [← k, map_sum, map_mul, lin, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C, hc, map_div₀, map_pow, map_natCast, Algebra.smul_def]

open L.Crys.CrystallineLifts (co)
theorem hasPeriod_diagonalConj {W W' : 𝒦.fixingSubgroup → Mat n R} (h : HasPeriod C W) (d : Fin (n + 1) → Rˣ) (e : ∀ s i k, W' s i k = d i * W s i k * ↑(d k)⁻¹) : HasPeriod C W' := by
  obtain ⟨k, X, h, r, i, ne⟩ := h
  refine ⟨k, fun i => (d i).1 • X i, fun w i => ?_, r, i, ?_⟩
  · rw [smul_comm, ← h, Finset.smul_sum]
    simp only [map_smul, smul_smul, e, Units.inv_mul_cancel_right]
  · have (a : R) (x : R ⊗[C] L.Blk.Per p C) : co r.toLinearMap (a • x) = r a • co r.toLinearMap x := by
      induction x with
      | zero => simp
      | add _ _ a b => simp [a, b]
      | tmul => simp [TensorProduct.smul_tmul', mul_smul]
    rw [this]; exact smul_ne_zero ((d i).isUnit.map r).ne_zero ne

open L.Blk (Per) in
theorem period_base {T : Type} [CommRing T] [IsLocalRing T] [Algebra ℂ_[p] T] [Module.Finite ℂ_[p] T] {W : 𝒦.fixingSubgroup → Mat n T} (h : HasPeriod ℂ_[p] W)
    (f : T →+* R) (lin : ∀ c, f (algebraMap ℂ_[p] T c) = algebraMap C R (algebraMap _ C c)) : HasPeriod C fun s => (W s).map f := by
  obtain ⟨k, X, h, r, i, ne⟩ := h
  have tw := IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C
  have hom : L.Blk.IsHom p (algebraMap ℂ_[p] C) := L.Blk.IsLin.isHom (fun a => (tw a).symm) (continuous_algebraMap ..)
  obtain ⟨Φ, e⟩ : ∃ Φ : T ⊗[ℂ_[p]] Per p ℂ_[p] →+ R ⊗[C] Per p C, ∀ a x, Φ (a ⊗ₜ x) = f a ⊗ₜ L.Blk.Per.map hom x :=
    ⟨TensorProduct.liftAddHom (.mk' (fun a => .mk' (fun x => f a ⊗ₜ L.Blk.Per.map hom x) (by simp [TensorProduct.tmul_add])) fun _ _ => by ext; simp [TensorProduct.add_tmul])
      fun c a x => by simp only [AddMonoidHom.mk'_apply]; rw [L.Blk.Per.map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, map_mul, lin, Algebra.smul_def], fun _ _ => rfl⟩
  have res (a) : R.r (f a) = algebraMap _ C (r a) := by
    simpa [lin, sub_eq_zero] using (((Form.nil_of_r (S := ⟨T, r⟩) (a := a - algebraMap _ T (r a)) (by simp)).map f).map R.r).eq_zero
  have key (x) : (∀ a : T, Φ (a • x) = f a • Φ x) ∧ (∀ w, Φ (periodTensorAction _ T w x) = periodTensorAction C R w (Φ x)) ∧ co R.r.toLinearMap (Φ x) = L.Blk.Per.map hom (co r.toLinearMap x) := by
    induction x with
    | zero => simp
    | add _ _ a b => simp only [smul_add, map_add, a, b, implies_true, and_self]
    | tmul => simp [TensorProduct.smul_tmul', e, periodTensorAction, res]
  refine ⟨k, fun i => Φ (X i), fun w i => ?_, R.r, i, fun z => ne (periodCoord_ext fun y => (algebraMap _ C).injective ?_)⟩
  · have := congrArg Φ (h w i)
    rw [← algebraMap_smul T (nrm _ w ^ k), (key _).1, lin, algebraMap_smul, map_pow, nrm, ← tw] at this
    simpa only [map_sum, key, nrm, Matrix.map_apply] using this
  · rw [← periodCoord_map hom, ← (key _).2.2, z]; simp only [map_zero]

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
