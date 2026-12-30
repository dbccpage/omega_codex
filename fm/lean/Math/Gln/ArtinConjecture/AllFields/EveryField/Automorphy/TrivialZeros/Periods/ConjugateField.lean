import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Defs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Matrix TensorProduct ArtinSoluble.L.Blk.Sen
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K K' : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] {C S ν : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S] [Fintype ν] [DecidableEq ν]

theorem local_of_finite {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] [IsLocalRing A] [Nontrivial B] [Module.Finite O B]
    (f : A →ₐ[O] B) : IsLocalHom f :=
  have : Algebra.IsIntegral f.range B := .tower_top O
  ⟨fun a u => (IsLocalHom.of_surjective f.rangeRestrict.toRingHom f.rangeRestrict_surjective).1 a
    (((algebraMap_isIntegral_iff.2 this).isLocalHom Subtype.val_injective).1 _ u)⟩

theorem mono_one (s : weil K) : mono 1 (recip s) = algebraMap ℚ_[p] _ (((cyc s.1 : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ deg s.1) := by
  rw [← algNorm_recip, Algebra.norm_eq_prod_embeddings]; exact Finset.prod_congr (by congr!) (by simp)

theorem eps_eq (s : weil K) : mono 1 (recip s) * absK (recip s) = algebraMap ℚ_[p] _ ((cyc s.1 : ℤ_[p]) : ℚ_[p]) := by
  have v (a : ℤ_[p]ˣ) : a.1.valuation = 0 := by have := PadicInt.valuation_mul a.ne_zero a⁻¹.ne_zero; rw [a.mul_inv, PadicInt.valuation_one] at this; omega
  rw [mono_one, absK, algNorm_recip, Padic.valuation_mul (by simp) (zpow_ne_zero _ (NeZero.ne _))]
  simp [v, zpow_ne_zero _ (NeZero.ne (p : PadicAlgCl p))]

theorem inertia_pow (f : ℤ_[p] →+* C) (le : ∀ a, ‖f a‖ ≤ 1) {s : weil K} (h : deg s.1 = 0) (n : ℤ) : f ↑(cyc s.1 ^ n) = algebraMap _ C (mono (fun _ => n) (recip s)) := by
  have c : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => by
    obtain rfl | ne := eq_or_ne x 0
    · simp
    have : ‖(p : C)‖ = ‖(p : ℤ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap']; simp
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow, this, PadicInt.norm_units, one_mul (_ * _)]
    gcongr; exact le _
  have e := PadicInt.denseRange_natCast.equalizer (h := fun a : ℤ_[p] => algebraMap ℚ_[p] C a) c ((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val) (by ext; simp)
  rw [show mono (fun _ => n) (recip s) = mono 1 (recip s) ^ n by simp [mono, Finset.prod_zpow], mono_one, h, zpow_zero, mul_one, map_zpow₀]
  exact (map_zpow (f.toMonoidHom.comp (Units.coeHom _)) _ n).trans (congrArg (· ^ n) (congrFun e _))

theorem period_conj [Module.Finite C S] {W : MatRep K.fixingSubgroup ν S} (per : HasPeriod C W) {φ : K'.fixingSubgroup → K.fixingSubgroup} (a : PadicAbsoluteGaloisGroup₂ p) (e : ∀ s, (φ s).1 = a * s * a⁻¹) :
    HasPeriod C fun s => W (φ s) := by
  obtain ⟨k, X, inv, r, i, ne⟩ := per
  obtain ⟨w, hw⟩ := exists_weil_emb (a.symm.toAlgHom.comp K.val)
  obtain ⟨h, hh⟩ : ∃ h : K.fixingSubgroup, h.1 = a * gal w := ⟨⟨_, fun x => (congrArg a (hw x)).trans (a.apply_symm_apply _)⟩, rfl⟩
  have mul (g h) (Y : ν → S ⊗[C] Per p C) (i) : ∑ j, W g i j • ∑ l, W h j l • Y l = ∑ l, W (g * h) i l • Y l := by
    simp only [map_mul, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]; exact Finset.sum_comm
  have act (v w : Weil p) (x) : periodTensorAction C S v (periodTensorAction C S w x) = periodTensorAction C S (v * w) x := by
    induction x with
    | zero => simp only [map_zero]
    | tmul a b => simp [periodTensorAction, mul_smul]
    | add x y a b => simp only [map_add, a, b]
  have co (a : S) (x : S ⊗[C] Per p C) : Crys.CrystallineLifts.co r.toLinearMap (a • x) = r a • Crys.CrystallineLifts.co r.toLinearMap x := by
    induction x with
    | zero => simp only [smul_zero, map_zero]
    | tmul a b => simp [TensorProduct.smul_tmul', mul_smul]
    | add x y a b => simp only [smul_add, map_add, a, b]
  refine ⟨k, fun i => ∑ j, W h i j • periodTensorAction C S w (X j), fun s i => ?_, r, ?_⟩
  · have g : gal (w⁻¹ * s.1 * w) = (h⁻¹ * (φ (weilToGalois s) * h)).1 := by
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hh, e, show (weilToGalois s).1 = gal s.1 from rfl]; group
    obtain ⟨v, hv, g⟩ : ∃ v : weil K, w * v.1 = s.1 * w ∧ h * weilToGalois v = φ (weilToGalois s) * h :=
      ⟨⟨w⁻¹ * s.1 * w, show gal _ ∈ K.fixingSubgroup from g ▸ Subtype.prop _⟩, by group, eq_inv_mul_iff_mul_eq.1 (Subtype.ext g)⟩
    have n : nrm C s = nrm C v := by rw [nrm, nrm, mono_one, mono_one, eq_inv_mul_iff_mul_eq.2 hv]; simp
    have key (j) := congrArg (periodTensorAction C S w) (inv v j)
    simp only [map_sum, map_smul, AlgHom.map_smul_of_tower, act] at key ⊢
    rw [mul, ← g, ← mul, ← hv, n, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [key, smul_comm]
  by_contra! z
  have := congrArg (Crys.CrystallineLifts.co r.toLinearMap) (mul h⁻¹ h (fun j => periodTensorAction C S w (X j)) i)
  rw [map_sum] at this
  simp only [co, z, smul_zero, Finset.sum_const_zero, inv_mul_cancel, map_one, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  rw [periodTensorAction, Crys.CrystallineLifts.coord_tensorMap] at this
  exact ne ((smul_eq_zero_iff_eq w).1 this.symm)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
