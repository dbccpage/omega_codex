import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PowerSeriesLift.MatrixOrder
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TruncatedPointLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy PowerSeries
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n j : ℕ} {y : Arc p n}

theorem exists_irreducibleBaseSolution_coeff_eq (hN : ¬ p ∣ n + 1) {S : Set (Place p)} (hS : pPlaces p ⊆ S) (full : Full n D S) (hj : 2 ≤ j)
    (hy : IsFirstOrderSurjectiveSolution D (pPlaces p) (j + 1) (.span {PowerSeries.X ^ (j + 1)}) y) :
    ∃ y' : Arc p n, IsFirstOrderSurjectiveSolution D S j ⊥ y' ∧
      ∀ g ∈ D.k, ∀ m < j, (y' g).map (PowerSeries.coeff m) = (y g).map (PowerSeries.coeff m) := by
  have hN' : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  have Γk : ∀ g ∈ D.Γ, g ∈ D.k := fun g hg => D.K_le_k (D.Γ_le_K hg)
  have := isCNL_powerSeries₂ (k := ZMod p)
  have := finite_residueField (k := ZMod p)
  have hp : ¬ IsUnit (p : PowerSeries (ZMod p)) := by
    rw [isUnit_iff_constantCoeff, map_natCast, ZMod.natCast_self]; simp
  set R := PowerSeries (ZMod p) with hR
  set I : Ideal R := Ideal.span {PowerSeries.X ^ j} with hI
  have hXj : (PowerSeries.X ^ j : R) ∈ I := Ideal.mem_span_singleton_self _
  have ccI : ∀ {a : R}, a ∈ I → constantCoeff a = 0 := fun {a} ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [zero_pow (show j ≠ 0 by omega)]
  have res0 : ∀ {a : Mat n R}, IsResiduallyTrivial a → a.map constantCoeff = 1 := fun {a} ha => by
    ext i l
    have := ha i l
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases e : i = l <;> simp [Matrix.one_apply, e]
  have hJ : Ideal.span {(PowerSeries.X ^ (j + 1) : R)} • (⊤ : Submodule R (Mat n R)) ≤
      I • (order (ZMod p) n).toSubmodule := fun e he => by
    obtain ⟨M, -, rfl⟩ := mem_smul_iff.1 he
    rw [pow_succ, mul_smul]
    exact Submodule.smul_mem_smul hXj (smul_X_mem_order M)
  have Cg : ∀ {a b : Mat n R}, Cong (Ideal.span {(PowerSeries.X ^ (j + 1) : R)} • ⊤) a b →
      Cong (I • (order (ZMod p) n).toSubmodule) a b := fun {_ _} ⟨e, he, h⟩ => ⟨e, hJ he, h⟩
  have hc : IsPar D S (fun _ => I) (⊥ : Submodule R (Mat n R)) (fun _ : 𝔾 p => (1 : Mat n R)) :=
    { cont := IsCont.const _
      res := fun _ _ i l => by simp
      mul := fun _ _ _ _ => ⟨0, zero_mem _, by simp⟩
      pol := fun _ _ => ⟨0, zero_mem _, by simp⟩
      unr := fun _ _ _ _ _ => ⟨0, zero_mem _, by simp⟩
      chart := fun _ _ _ => ⟨0, zero_mem _, 0, zero_mem _, by simp⟩ }
  have hx : IsPar D S (fun _ => I) (I • (order (ZMod p) n).toSubmodule) y :=
    { cont := hy.cont
      res := hy.res
      mul := fun g hg h hh => Cg (hy.mul g hg h hh)
      pol := fun g hg => Cg (hy.pol g hg)
      unr := fun w hw g hg hk => Cg (hy.unr w (fun h => hw (hS h)) g hg hk)
      chart := fun q hq ho => by
        by_cases hp' : q.w ∈ pPlaces p
        · obtain ⟨e, he, h⟩ := hy.chart q hp' ho
          refine ⟨e, Submodule.smul_mono_left ?_ he, Cg h⟩
          rw [Ideal.span_singleton_le_span_singleton]
          exact pow_dvd_pow _ (Nat.le_succ j)
        · exact ⟨0, zero_mem _, by simpa using Cg (hy.unr q.w hp' q.τ ho.isTau.1.1 ho.isTau.1.2)⟩ }
  have ho : IsOrder D (order (ZMod p) n) (fun _ : 𝔾 p => (1 : Mat n R)) y :=
    { gen := order_gen
      transpose := fun _ => transpose_mem_order
      normal := fun _ _ a ha => by simpa using ha
      mem := fun g hg => by
        simpa using mem_order_of_cc 1 ((res0 (hy.res g hg)).trans (map_one _).symm)
      span := span_eq_order hN' _ (by
          rintro _ ⟨g, hg, rfl⟩
          exact mem_order_of_cc 1 ((res0 (hy.res g (Γk g hg))).trans (map_one _).symm))
        fun M hM => by
          obtain ⟨g, hg, e⟩ := hy.onto M hM
          exact ⟨y g, ⟨g, hg, rfl⟩, res0 (hy.res g (Γk g hg)), e⟩
      wild := hy.wild }
  obtain ⟨x', hx', hxy, hw⟩ := full R hp (order (ZMod p) n) I (fun _ => I) (fun _ => 1) y
    (fun _ => ⟨le_rfl, fun h => by simpa using ccI (h ▸ Submodule.mem_top : (1 : R) ∈ I), fun _ _ => rfl⟩) ho hc hx
  have eqv : ∀ {a b : Mat n R}, Cong (⊥ : Submodule R (Mat n R)) a b → a = b := fun {_ _} ⟨e, he, h⟩ => by
    rw [(Submodule.mem_bot R).1 he, add_zero, one_mul] at h; exact h
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have πX : π (PowerSeries.X ^ j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hXj
  have πe : ∀ e ∈ I • (order (ZMod p) n).toSubmodule, π.mapMatrix e = 0 := fun e he => by
    obtain ⟨M, -, rfl⟩ := mem_smul_iff.1 he
    ext i l; simp [πX]
  have πxy : ∀ g ∈ D.k, π.mapMatrix (x' g) = π.mapMatrix (y g) := fun g hg => by
    obtain ⟨e, he, h⟩ := hxy g hg
    rw [h, map_mul, map_add, map_one, πe e he, add_zero, one_mul]
  have πd : ∀ g ∈ D.k, π (x' g).det = 1 := fun g hg => by
    rw [RingHom.map_det, πxy g hg, ← RingHom.map_det, ← sub_eq_zero, ← map_one π, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    refine (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ j))) (hy.det g hg)
  have cd : ∀ g ∈ D.k, constantCoeff (x' g).det = 1 := fun g hg => by
    have := Ideal.Quotient.eq.1 ((πd g hg).trans (map_one π).symm)
    simpa [sub_eq_zero] using ccI this
  have xu : ∀ g ∈ D.k, IsUnit (x' g) := fun g hg => by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, cd g hg]; exact isUnit_one
  let r : 𝔾 p → R := fun g => root (n + 1) (x' g).det
  let y' : Arc p n := fun g => r g • x' g
  have πr : ∀ g ∈ D.k, π (r g) = 1 := fun g hg => by
    rw [← map_one π]
    refine Ideal.Quotient.eq.2 ?_
    have := root_sub_mem (N := n + 1) hN' (cd g hg) (map_one _)
      (Ideal.Quotient.eq.1 ((πd g hg).trans (map_one π).symm))
    rwa [root_one hN'] at this
  have πy : ∀ g ∈ D.k, π.mapMatrix (y' g) = π.mapMatrix (y g) := fun g hg => by
    rw [← πxy g hg]; ext i l; simp [y', πr g hg]
  have coe : ∀ g ∈ D.k, ∀ m < j, (y' g).map (PowerSeries.coeff m) = (y g).map (PowerSeries.coeff m) := by
    intro g hg m hm
    ext i l
    have := congrFun (congrFun (πy g hg) i) l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at this
    simpa [sub_eq_zero] using this m hm
  refine ⟨y', ?_, coe⟩
  have bot : ∀ {a b : Mat n R}, a = b → Cong ((⊥ : Ideal R) • (⊤ : Submodule R (Mat n R))) a b :=
    fun {_ _} h => ⟨0, zero_mem _, by simp [h]⟩
  have y1 : ∀ g ∈ D.k, x' g = 1 → y' g = 1 := fun g _ h => by simp [y', r, h, root_one hN']
  exact
  { cont := by
      refine IsCont.smul (isCont_root hN' (fun g => cd _ g.2) ?_) hx'.cont
      exact IsCont.det fun i l => (hx'.cont.apply i).apply l
    res := fun g hg i l => by
      rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
      have h₀ := congrFun (congrFun (coe g hg 0 (by omega)) i) l
      simp only [Matrix.map_apply, coeff_zero_eq_constantCoeff_apply] at h₀
      have h₁ := congrFun (congrFun (res0 (hy.res g hg)) i) l
      simp only [Matrix.map_apply] at h₁
      rw [Matrix.sub_apply, map_sub, h₀, h₁]
      by_cases e : i = l <;> simp [Matrix.one_apply, e]
    mul := fun g hg h hh => bot (by
      have e := eqv (hx'.mul g hg h hh)
      simp only [y', r, e, Matrix.det_mul, root_mul hN' (cd g hg) (cd h hh), smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm])
    pol := fun g hg => bot (by
      have e := eqv (hx'.pol g hg)
      have ed : (x' (complexConjugation p * g * complexConjugation p)).det * (x' g).det = 1 := by
        simpa using congrArg Matrix.det e
      have cs : constantCoeff (x' (complexConjugation p * g * complexConjugation p)).det = 1 := by
        simpa [cd g hg] using congrArg constantCoeff ed
      simp only [y', r, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, e]
      rw [mul_comm, ← root_mul hN' cs (cd g hg), ed, root_one hN', one_smul])
    unr := fun w hw g hg hk => bot (y1 g hk (eqv (hx'.unr w hw g hg hk)))
    chart := fun q hq ho' => by
      obtain ⟨e, he, h⟩ := hx'.chart q hq ho'
      have h := eqv h
      refine ⟨(r q.τ - 1) • (1 : Mat n R) + r q.τ • e, ?_, bot ?_⟩
      · have le : Algebra.adjoin R {x' q.φ} ≤ Algebra.adjoin R {y' q.φ} := by
          obtain ⟨u, hu⟩ : IsUnit (r q.φ) := isUnit_root _
          refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
          have := Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton R (y' q.φ)) (↑u⁻¹ : R)
          simpa [y', ← hu, smul_smul] using this
        refine add_mem (Submodule.smul_mem_smul ?_ (one_mem (Algebra.adjoin R {y' q.φ})))
          (Submodule.smul_mem _ _ (Submodule.smul_mono le_rfl (fun _ hz => le hz) he))
        exact Ideal.Quotient.eq.1 ((πr q.τ ho'.isTau.1.2).trans (map_one π).symm)
      · show r q.τ • x' q.τ = _
        rw [h, smul_add, sub_smul, one_smul]; abel
    det := fun g hg => by
      rw [Submodule.mem_bot, sub_eq_zero]
      simp only [y', r, Matrix.det_smul, Fintype.card_fin]
      exact root_pow hN' (cd g hg)
    wild := fun w hw' g hg hk => by
      refine y1 g hk ?_
      obtain ⟨γ, hγ, e, he, h⟩ := hw w hw'
      have hk' : γ * g * γ⁻¹ ∈ D.k := mul_mem (mul_mem hγ hk) (inv_mem hγ)
      have hu : IsUnit (1 + e) := by
        have : constantCoeff (1 + e).det = 1 := by
          have : π (1 + e).det = 1 := by
            rw [RingHom.map_det, map_add, map_one, πe e he, add_zero, Matrix.det_one]
          simpa [sub_eq_zero] using ccI (Ideal.Quotient.eq.1 (this.trans (map_one π).symm))
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, this]; exact isUnit_one
      have h1 : x' (γ * g * γ⁻¹) = 1 := hu.mul_left_injective.eq_iff.1 (by
        show x' (γ * g * γ⁻¹) * (1 + e) = 1 * (1 + e)
        rw [h _ (Place.conj_mem_D_smul.2 hg) hk', mul_one, one_mul])
      have h2 := eqv (hx'.mul _ hk' γ hγ)
      rw [inv_mul_cancel_right, h1, one_mul] at h2
      have h3 := eqv (hx'.mul γ hγ g hk)
      rw [h2] at h3
      exact (xu γ hγ).mul_right_injective (by simpa using h3.symm)
    onto := fun M hM => by
      obtain ⟨g, hg, e⟩ := hy.onto M hM
      exact ⟨g, hg, (coe g (Γk g hg) 1 (by omega)).trans e⟩ }

end ArtinAllFieldsProofs.TruncatedPointLifting
