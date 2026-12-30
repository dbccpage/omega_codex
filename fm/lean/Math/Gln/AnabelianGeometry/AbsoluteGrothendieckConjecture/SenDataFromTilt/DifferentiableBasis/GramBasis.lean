import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Statement
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology
  Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_baseGaloisGroup_smul (σ : baseGaloisGroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ :=
  norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x

theorem baseGaloisGroup_smul_mul (q : baseGaloisGroup p) (x y : ℂ_[p]) : q • (x * y) = q • x * q • y :=
  smul_mul' q x y

theorem baseGaloisGroup_smul_sum₂ {ι : Type} (q : baseGaloisGroup p) (s : Finset ι) (f : ι → ℂ_[p]) :
    q • ∑ i ∈ s, f i = ∑ i ∈ s, q • f i :=
  Finset.smul_sum

theorem baseGaloisGroup_smul_sub (q : baseGaloisGroup p) (x y : ℂ_[p]) : q • (x - y) = q • x - q • y :=
  smul_sub q x y

theorem baseGaloisGroup_mul_smul (g q : baseGaloisGroup p) (x : ℂ_[p]) : (g * q) • x = g • q • x :=
  mul_smul g q x

theorem baseGaloisGroup_smul_zero (q : baseGaloisGroup p) : q • (0 : ℂ_[p]) = 0 := smul_zero q

theorem smul_eq_of_isFixedBySubgroup {H : Subgroup (baseGaloisGroup p)} {x : ℂ_[p]} (hx : isFixedBySubgroup p H x)
    {σ : baseGaloisGroup p} (hσ : σ ∈ H) : σ • x = x := hx σ hσ

theorem fix_intro {H : Subgroup (baseGaloisGroup p)} {x : ℂ_[p]} (hx : ∀ σ ∈ H, σ • x = x) :
    isFixedBySubgroup p H x := hx

theorem norm_det_le_one_of_entries_le_one {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ_[p])
    (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _))

theorem adj_le_one {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ_[p])
    (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : n) : ‖M.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one_of_entries_le_one p _ (fun a b => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h a b

theorem smul_trace_eq_of_mem_cyclotomicCharKer {H' : Subgroup (baseGaloisGroup p)} {Q : Finset (baseGaloisGroup p)} (hQ : isCosetRepresentatives p H' Q)
    (x : ℂ_[p]) (hx : isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) x) (g : baseGaloisGroup p) (hg : g ∈ cyclotomicCharKer p) :
    g • ∑ q ∈ Q, q • x = ∑ q ∈ Q, q • x := by
  classical
  rw [baseGaloisGroup_smul_sum₂]
  have hex : ∀ q ∈ Q, ∃ q', q' ∈ Q ∧ q'⁻¹ * (g * q) ∈ H' :=
    fun q hq => (hQ.2 _ (mul_mem hg (hQ.1 q hq))).exists
  choose! f hf using hex
  have hval : ∀ q ∈ Q, g • q • x = f q • x := by
    intro q hq
    have h1 := (hf q hq).2
    have h2 : (f q)⁻¹ * (g * q) ∈ cyclotomicCharKer p :=
      mul_mem (inv_mem (hQ.1 _ (hf q hq).1)) (mul_mem hg (hQ.1 q hq))
    have h3 : ((f q)⁻¹ * (g * q)) • x = x := smul_eq_of_isFixedBySubgroup p hx ⟨h1, h2⟩
    calc g • q • x = (f q * ((f q)⁻¹ * (g * q))) • x := by
          rw [← baseGaloisGroup_mul_smul]; congr 1; group
      _ = f q • x := by rw [baseGaloisGroup_mul_smul, h3]
  rw [Finset.sum_congr rfl hval]
  have hinj : Set.InjOn f Q := by
    intro a ha b hb hab
    have ha' := (hf a ha).2
    have hb' := (hf b hb).2
    rw [hab] at ha'
    have hab' : a⁻¹ * b ∈ H' := by
      have := mul_mem (inv_mem ha') hb'
      simpa [mul_assoc] using this
    have hu := hQ.2 b (hQ.1 b hb)
    have e1 : a ∈ Q ∧ a⁻¹ * b ∈ H' := ⟨ha, hab'⟩
    have e2 : b ∈ Q ∧ b⁻¹ * b ∈ H' := ⟨hb, by simp⟩
    exact hu.unique e1 e2
  have himg : Q.image f = Q :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; exact (hf a ha).1)
      (by rw [Finset.card_image_of_injOn hinj])
  calc ∑ q ∈ Q, f q • x = ∑ q ∈ Q.image f, q • x := (Finset.sum_image (f := fun q => q • x) hinj).symm
    _ = ∑ q ∈ Q, q • x := by rw [himg]

theorem fixedBasisBoundedCoords_holds : fixedBasisBoundedCoords p := by
  classical
  intro H' Q d b ep _hH' _hn hQ hcard hb hep hdet
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Matrix (Fin d) (Fin d) ℂ_[p],
      Gm = Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j) := ⟨_, rfl⟩
  rw [← hGm] at hdet
  have hGij : ∀ i j, Gm i j = ∑ q ∈ Q, q • (b i * b j) := fun i j => by rw [hGm]; rfl
  have hdet0 : Gm.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hdet
    exact absurd hdet (not_le.mpr (by positivity))
  have hfixb : ∀ i, isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (b i) := fun i => (hb i).2
  have hfixmul : ∀ x y : ℂ_[p], isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) x →
      isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y → isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (x * y) :=
    fun x y hx hy => fix_intro p (fun σ hσ => by
      rw [baseGaloisGroup_smul_mul, smul_eq_of_isFixedBySubgroup p hx hσ, smul_eq_of_isFixedBySubgroup p hy hσ])
  have hGfix : ∀ (g : baseGaloisGroup p), g ∈ cyclotomicCharKer p → ∀ i j, g • Gm i j = Gm i j :=
    fun g hg i j => by rw [hGij]; exact smul_trace_eq_of_mem_cyclotomicCharKer p hQ _ (hfixmul _ _ (hfixb i) (hfixb j)) g hg
  have hGsymm : ∀ i j, Gm i j = Gm j i := fun i j => by rw [hGij, hGij]; simp only [mul_comm]
  have hqc : ∀ (c x : ℂ_[p]), c ∈ cyclotomicTowerClosure p → ∑ q ∈ Q, q • (c * x) = c * ∑ q ∈ Q, q • x := by
    intro c x hc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [baseGaloisGroup_smul_mul, smul_eq_of_isFixedBySubgroup p hc (hQ.1 q hq)]
  have htrcomb : ∀ (c : Fin d → ℂ_[p]), (∀ i, c i ∈ cyclotomicTowerClosure p) → ∀ j,
      ∑ q ∈ Q, q • ((∑ i, c i * b i) * b j) = (Gm *ᵥ c) j := by
    intro c hc j
    have e1 : (Gm *ᵥ c) j = ∑ i, Gm j i * c i := rfl
    rw [e1]
    calc ∑ q ∈ Q, q • ((∑ i, c i * b i) * b j)
        = ∑ q ∈ Q, ∑ i, c i * q • (b i * b j) := by
          refine Finset.sum_congr rfl (fun q hq => ?_)
          rw [Finset.sum_mul, baseGaloisGroup_smul_sum₂]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [mul_assoc, baseGaloisGroup_smul_mul, smul_eq_of_isFixedBySubgroup p (hc i) (hQ.1 q hq)]
      _ = ∑ i, c i * Gm i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hGij, Finset.mul_sum]
      _ = ∑ i, Gm j i * c i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hGsymm, mul_comm]
  refine ⟨?_, ?_⟩
  · intro y hy
    set t : Fin d → ℂ_[p] := fun j => ∑ q ∈ Q, q • (y * b j) with ht
    set c : Fin d → ℂ_[p] := Gm⁻¹ *ᵥ t with hc
    have hunit : IsUnit Gm.det := isUnit_iff_ne_zero.mpr hdet0
    have hcKI : ∀ i, c i ∈ cyclotomicTowerClosure p := by
      intro i
      show isFixedBySubgroup p _ (c i)
      intro g hg
      let φ : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (baseGaloisGroup p) ℂ_[p] g
      have hφG : φ.mapMatrix Gm = Gm := by
        ext a b'; exact hGfix g hg a b'
      have hφt : ∀ j, φ (t j) = t j := fun j =>
        smul_trace_eq_of_mem_cyclotomicCharKer p hQ _ (hfixmul _ _ hy (hfixb j)) g hg
      have hφdet : φ Gm.det = Gm.det := by rw [RingHom.map_det, hφG]
      have hφadj : ∀ a b', φ (Gm.adjugate a b') = Gm.adjugate a b' := by
        intro a b'
        have := congrFun (congrFun (RingHom.map_adjugate φ Gm) a) b'
        rw [hφG] at this
        simpa using this
      show φ (c i) = c i
      simp only [hc, Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv',
        Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_inv₀, hφdet, hφadj, hφt]
    refine ⟨c, fun i => ⟨hcKI i, ?_⟩, ?_⟩
    ·
      have hGle : ∀ a b', ‖Gm a b'‖ ≤ 1 := by
        intro a b'
        rw [hGij]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun q _ => ?_)
        rw [norm_baseGaloisGroup_smul, norm_mul]
        exact mul_le_one₀ (hb a).1 (norm_nonneg _) (hb b').1
      have htle : ∀ j, ‖t j‖ ≤ ‖y‖ := by
        intro j
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun q _ => ?_)
        rw [norm_baseGaloisGroup_smul, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hb j).1
      have hdinv : ‖(Gm.det)⁻¹‖ ≤ (p : ℝ) ^ ep := by
        rw [norm_inv]
        have hpos : 0 < (p : ℝ) ^ (-ep) := by positivity
        calc ‖Gm.det‖⁻¹ ≤ ((p : ℝ) ^ (-ep))⁻¹ := inv_anti₀ hpos hdet
          _ = (p : ℝ) ^ ep := by rw [Real.rpow_neg hp0.le, inv_inv]
      simp only [hc, Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv',
        Matrix.smul_apply, smul_eq_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun j _ => ?_)
      rw [norm_mul, norm_mul]
      calc ‖(Gm.det)⁻¹‖ * ‖Gm.adjugate i j‖ * ‖t j‖ ≤ (p : ℝ) ^ ep * 1 * ‖y‖ := by
            gcongr
            · exact adj_le_one p Gm hGle i j
            · exact htle j
        _ = (p : ℝ) ^ ep * ‖y‖ := by ring
    ·
      set z := y - ∑ i, c i * b i with hz
      have hzfix : isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) z := by
        refine fix_intro p (fun σ hσ => ?_)
        rw [hz, baseGaloisGroup_smul_sub, smul_eq_of_isFixedBySubgroup p hy hσ, baseGaloisGroup_smul_sum₂]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [baseGaloisGroup_smul_mul, smul_eq_of_isFixedBySubgroup p (hcKI i) hσ.2, smul_eq_of_isFixedBySubgroup p (hfixb i) hσ]
      have hGc : Gm *ᵥ c = t := by
        rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      have htrz : ∀ j, ∑ q ∈ Q, q • (z * b j) = 0 := by
        intro j
        have e1 := htrcomb c hcKI j
        rw [hGc] at e1
        rw [hz, sub_mul]
        simp only [baseGaloisGroup_smul_sub, Finset.sum_sub_distrib]
        rw [e1, ht, sub_self]
      let e : Fin d ≃ {x // x ∈ Q} := (Q.equivFinOfCardEq hcard).symm
      let M : Matrix (Fin d) (Fin d) ℂ_[p] := Matrix.of fun k i => ((e k : baseGaloisGroup p)) • b i
      have hsumQ : ∀ f : baseGaloisGroup p → ℂ_[p], ∑ k, f (e k) = ∑ q ∈ Q, f q := by
        intro f
        rw [Equiv.sum_comp e (fun x => f x), Finset.sum_coe_sort Q f]
      have hMG : Mᵀ * M = Gm := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
        rw [hGij, ← hsumQ]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [baseGaloisGroup_smul_mul]
      have hMdet : M.det ≠ 0 := by
        intro h0
        apply hdet0
        rw [← hMG, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero]
      have hw : (fun k => (e k : baseGaloisGroup p) • z) ᵥ* M = 0 := by
        ext j
        simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
        rw [← htrz j, ← hsumQ (fun q => q • (z * b j))]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [baseGaloisGroup_smul_mul]
      have hw0 := Matrix.eq_zero_of_vecMul_eq_zero hMdet hw
      obtain ⟨q0, ⟨hq0, hq0'⟩, -⟩ := hQ.2 1 (one_mem _)
      have hq0H : q0 ∈ H' := by simpa using hq0'
      have hz0 : q0 • z = z := smul_eq_of_isFixedBySubgroup p hzfix ⟨hq0H, hQ.1 q0 hq0⟩
      have := congrFun hw0 (e.symm ⟨q0, hq0⟩)
      simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
      rw [hz0] at this
      rw [hz] at this
      exact (sub_eq_zero.mp this)
  · intro c hc h0
    have hGc : Gm *ᵥ c = 0 := by
      ext j
      rw [← htrcomb c hc j, h0, zero_mul]
      simp only [baseGaloisGroup_smul_zero, Finset.sum_const_zero, Pi.zero_apply]
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet0 hGc

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
