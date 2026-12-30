import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
open scoped NumberField Pointwise Classical WithZeroTopology Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.L
open F
section abs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w}
lemma continuous_localNorm₂ (hf : Ex c f) : letI := f.toAlgebra; Continuous (Algebra.norm (FinitePlaceCompletion v) : FinitePlaceCompletion w → FinitePlaceCompletion v) := by
  let _ := f.toAlgebra
  have := hf.smul
  have := hf.fin
  let b := Module.finBasis (FinitePlaceCompletion v) (FinitePlaceCompletion w)
  have : Continuous (Algebra.leftMulMatrix b).toLinearMap := LinearMap.continuous_of_finiteDimensional _
  exact this.matrix_det.congr fun a => (Algebra.norm_eq_matrix_det b a).symm
lemma localNorm_integral (hf : Ex c f) {b : FinitePlaceCompletion w} (hb : Valued.v b ≤ 1) :
    letI := f.toAlgebra; Valued.v (Algebra.norm (FinitePlaceCompletion v) b) ≤ 1 := by
  let _ := f.toAlgebra
  have := hf.fin
  have : IsScalarTower ℤ (FinitePlaceCompletion v) (FinitePlaceCompletion w) := AddCommGroup.intIsScalarTower
  have : CharZero (FinitePlaceCompletion v) := algebraRat.charZero _
  refine int_dense ((closed_le v 1).preimage (continuous_localNorm₂ hf)) (fun a => int_le ?_) hb
  exact Algebra.isIntegral_norm _ (a.isIntegral_coe.algebraMap)
lemma ord_nonneg_iff₂ {a : (FinitePlaceCompletion v)ˣ} : 0 ≤ od a ↔ Valued.v (a : FinitePlaceCompletion v) ≤ 1 := by
  rw [completion_valued_eq_exp_neg_ord₂, ← exp_zero, exp_le_exp, neg_nonpos]
lemma ord_norm_of_valued_eq_pow (hf : Ex c f) {e : ℕ} (he : ∀ a, Valued.v (f a) = Valued.v a ^ e) (b : (FinitePlaceCompletion w)ˣ) :
    letI := f.toAlgebra
    e * od (Units.map (Algebra.norm (FinitePlaceCompletion v)) b) = Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w) * od b := by
  let _ := f.toAlgebra
  have := hf.fin
  let n : (FinitePlaceCompletion w)ˣ →* (FinitePlaceCompletion v)ˣ := Units.map (Algebra.norm (FinitePlaceCompletion v))
  have h0 : ∀ u, 0 ≤ od u → 0 ≤ od (n u) := fun u hu => ord_nonneg_iff₂.2 (localNorm_integral hf (ord_nonneg_iff₂.1 hu))
  obtain ⟨π, hπ⟩ := ex_pi v
  let p : (FinitePlaceCompletion w)ˣ := Units.map f.toMonoidHom π
  have h1 : od p = e := completion_ord_eq_iff.2 ((he π).trans (by rw [completion_ord_eq_iff.1 hπ, ← exp_nsmul]; simp))
  have h2 : od (n p) = Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w) := by
    rw [show n p = π ^ (Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w) : ℤ) from
      Units.ext ((Algebra.norm_algebraMap (π : FinitePlaceCompletion v)).trans (by simp)), completion_ord_zpow, hπ, mul_one]
  have a1 := h0 (b ^ (e : ℤ) * p ^ (-od b)) (by rw [completion_ord_mul, completion_ord_zpow, completion_ord_zpow, h1]; linarith)
  have a2 := h0 (b ^ (-e : ℤ) * p ^ (od b)) (by rw [completion_ord_mul, completion_ord_zpow, completion_ord_zpow, h1]; linarith)
  rw [map_mul, map_zpow, map_zpow, completion_ord_mul, completion_ord_zpow, completion_ord_zpow, h2] at a1 a2
  change e * od (n b) = _
  linarith
lemma ex_val (hf : Ex c f) {e : ℕ} (h : ∀ a, w.valuation L (c a) = v.valuation K a ^ e) (a : FinitePlaceCompletion v) :
    Valued.v (f a) = Valued.v a ^ e := by
  rw [← map_pow]
  exact dense_ext ((cont_val w).comp hf.1) ((cont_val v).comp (continuous_pow e))
    (fun a => by simp only [Function.comp, hf.2, map_pow, val_alg, h]) a
end abs
variable {x y z : Pt}
lemma localNorm_trans₂ (h : x.IsLocalExtension y) (h' : y.IsLocalExtension z) (c : z.K) : x.nm y (y.nm z c) = x.nm z c := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le h).ex
  obtain ⟨g, hg⟩ := (liesOver_inclusion_of_le h').ex
  rw [localNorm_eq₂ h.1 hf, localNorm_eq₂ h'.1 hg, localNorm_eq₂ (h.1.trans h'.1) (hg.comp hf)]
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : IsScalarTower x.K y.K z.K := .of_algebraMap_eq fun _ => rfl
  exact Algebra.norm_norm
lemma val_e (h : x.IsLocalExtension y) (a : x.k) :
    y.v.valuation y.k (inc h.1 a) = x.v.valuation x.k a ^ (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) := by
  let _ := (inc h.1).toAlgebra
  have : IsScalarTower x.k y.k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : y.v.asIdeal.LiesOver x.v.asIdeal := ⟨(liesOver_inclusion_of_le h).symm⟩
  have := y.v.isPrime
  refine (HeightOneSpectrum.valuation_liesOver y.k x.v y.v a).symm.trans (congrArg _ ?_)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ x.v.ne_bot, ← y.ov, ← h.2,
    ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, ← Subgroup.inf_relIndex_right (Gal y.k), LocalInertiaGroup, LocalInertiaGroup, inf_left_comm,
    inf_eq_left.2 (Gal_anti h.1)]
lemma relIndex_eq_inertia_relIndex_mul (h : x.IsLocalExtension y) {f : ℕ} (f0 : 0 < f) (hf : GaloisComparison.qq y.k x.P = GaloisComparison.qq x.k x.P ^ f) :
    y.D.relIndex x.D = (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) * f := by
  rw [← relIndex_weilGroup_eq_relIndex_inertia_mul h.1 f0 hf, weilGroup_eq_inf_gal h.1, Subgroup.inf_relIndex_left, ab_D h, Subgroup.inf_relIndex_left]
  exact relIndex_eq_of_mul weilGroup_le_loc fun g hg => exists_mem_weilGroup_inv_mul_mem_gal y.k hg
lemma ord_localNorm (h : x.IsLocalExtension y) {f : ℕ} (f0 : 0 < f) (hf : GaloisComparison.qq y.k x.P = GaloisComparison.qq x.k x.P ^ f)
    {a : x.Kˣ} {b : y.Kˣ} (e : (a : x.K) = x.nm y b) : od a = f * od b := by
  obtain ⟨g, hg⟩ := (liesOver_inclusion_of_le h).ex
  have h1 := ord_norm_of_valued_eq_pow hg (ex_val hg (val_e h)) b
  have h2 := locDeg h ((isExt_iff h.1).2 hg)
  let _ := g.toAlgebra
  have := hg.fin
  have h3 : 0 < Module.finrank x.K y.K := Module.finrank_pos
  rw [← show a = Units.map (Algebra.norm x.K) b from Units.ext (e.trans (localNorm_eq₂ h.1 hg b))] at h1
  rw [relIndex_eq_inertia_relIndex_mul h f0 hf] at h2
  rw [h2] at h3
  erw [h2] at h1
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right h3).ne') (h1.trans ?_)
  push_cast; ring
end WeilDeligneTheory.L
