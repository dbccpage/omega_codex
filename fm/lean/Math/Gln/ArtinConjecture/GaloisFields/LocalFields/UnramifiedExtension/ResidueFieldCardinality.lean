import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtension.TeichmullerLifts
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.unrOne

variable {x y : LocalCorrespondence.LF}

theorem le_exp (g : WithZero (Multiplicative ℤ)) (h : g < 1) : g ≤ WithZero.exp (-1) := by
  rcases eq_or_ne g 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

def φ0 (f : x.K →+* y.K) (hf : Continuous f) : OO x →+* OO y where
  toFun a := ⟨f a, (mem_valuationRing_iff_norm_le_one₃ _).2 ((ExtensionUniformizerNorm.le_iff f hf).2 (nO a))⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem φ0_coe (f : x.K →+* y.K) (hf : Continuous f) (a : OO x) : ((φ0 f hf a : OO y) : y.K) = f a := rfl

instance φ0_loc (f : x.K →+* y.K) (hf : Continuous f) : IsLocalHom (φ0 f hf) := ⟨fun a h => by
  rw [isUnit_valuationRing_iff_norm_eq_one] at h ⊢
  rw [φ0_coe] at h
  refine le_antisymm (nO a) (not_lt.1 fun h' => ?_)
  have := (ExtensionUniformizerNorm.lt_iff f hf).2 h'
  rw [h] at this
  exact lt_irrefl _ this⟩

theorem unif_div {ϖ' : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ') (t : y.K) (ht : ‖t‖ < 1) : ‖t / (ϖ' : y.K)‖ ≤ 1 := by
  rw [nle, map_div₀, h]
  rw [nlt] at ht
  rw [div_le_one₀ (by simp)]
  exact le_exp _ ht

theorem unif_lt {ϖ' : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ') : ‖(ϖ' : y.K)‖ < 1 := by
  rw [nlt, h, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem unr (e : LocalCorrespondence.Ext x y) (n : ℕ) (hn : 0 < n) (hd : e.deg = n) (ϖ : x.Kˣ) (ϖ' : y.Kˣ)
    (h' : (ϖ' : y.K) = e.f ϖ) (hϖ' : RamanujanSelberg.Unif y.v ϖ') :
    y.q = x.q ^ n ∧ letI := e.f.toAlgebra; ∀ a : y.K, a ∈ Submodule.span x.K (Set.range (tch (y := y))) := by
  let _ : Algebra x.K y.K := e.f.toAlgebra
  have hsm : ∀ (c : x.K) (b : y.K), c • b = e.f c * b := fun c b => by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hfr : Module.finrank x.K y.K = n := hd
  have : FiniteDimensional x.K y.K := Module.finite_of_finrank_pos (hfr ▸ hn)
  let f := e.f
  have hf : Continuous f := e.cont
  let _ : Algebra (kk x) (kk y) := (IsLocalRing.ResidueField.map (φ0 f hf)).toAlgebra
  have hmap : ∀ a : OO x, algebraMap (kk x) (kk y) (IsLocalRing.residue (OO x) a) =
      IsLocalRing.residue (OO y) (φ0 f hf a) := fun a => IsLocalRing.ResidueField.map_residue _ a
  let _ := Fintype.ofFinite (kk x)
  let _ := Fintype.ofFinite (kk y)
  have : Module.Finite (kk x) (kk y) := Module.Finite.of_finite
  set F := Module.finrank (kk x) (kk y) with hF
  have hcard : y.q = x.q ^ F := by
    rw [← card_residueField_eq_q y, ← card_residueField_eq_q x]
    exact Module.card_eq_pow_finrank
  let bb := Module.finBasis (kk x) (kk y)
  let a : Fin F → y.K := fun i => tch (bb i)
  have hind : LinearIndependent x.K a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    by_contra hne
    have : Nonempty (Fin F) := ⟨i0⟩
    obtain ⟨j, hj⟩ := Finite.exists_max (fun i => ‖g i‖)
    have hgj : g j ≠ 0 := fun h0 => by
      have := hj i0
      rw [h0, norm_zero] at this
      exact hne (norm_le_zero_iff.1 this)
    have hdle : ∀ i, ‖g i / g j‖ ≤ 1 := fun i => by
      rw [norm_div, div_le_one (norm_pos_iff.2 hgj)]
      exact hj i
    let dO : Fin F → OO x := fun i => ⟨g i / g j, (mem_valuationRing_iff_norm_le_one₃ _).2 (hdle i)⟩
    have hs : ∑ i, φ0 f hf (dO i) * tO (bb i) = 0 := by
      apply Subtype.ext
      have e1 : ∑ i, f (g i / g j) * a i = f (g j)⁻¹ * ∑ i, g i • a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsm, div_eq_mul_inv, map_mul, map_inv₀]
        ring
      have e0 : ((∑ i, φ0 f hf (dO i) * tO (bb i) : OO y) : y.K) = ∑ i, f (g i / g j) * a i := by
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
        rfl
      rw [e0, e1, hg, mul_zero, ZeroMemClass.coe_zero]
    have hr := congrArg (IsLocalRing.residue (OO y)) hs
    rw [map_sum, map_zero] at hr
    have hr2 : ∑ i, IsLocalRing.residue (OO x) (dO i) • bb i = 0 := by
      rw [← hr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, hmap, map_mul, residue_teichmullerLift]
    have h0 := (Fintype.linearIndependent_iff.1 bb.linearIndependent) _ hr2 j
    have h1 : dO j = 1 := Subtype.ext (by simp [dO, div_self hgj])
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  have hFn : F ≤ n := by
    have := hind.fintype_card_le_finrank
    rwa [Fintype.card_fin, hfr] at this
  have hϖ0 : (ϖ' : y.K) ≠ 0 := ϖ'.ne_zero
  have hlt := unif_lt hϖ'
  let V := Submodule.span x.K (Set.range a)
  have happ : ∀ b : y.K, ‖b‖ ≤ 1 → ∀ N : ℕ, ∃ v ∈ V, ‖b - v‖ ≤ ‖(ϖ' : y.K)‖ ^ N := by
    intro b hb N
    induction N with
    | zero => exact ⟨0, V.zero_mem, by simpa using hb⟩
    | succ N ih =>
      obtain ⟨v, hv, hbv⟩ := ih
      have hpN : (ϖ' : y.K) ^ N ≠ 0 := pow_ne_zero _ hϖ0
      set t := (b - v) / (ϖ' : y.K) ^ N with ht
      have htle : ‖t‖ ≤ 1 := by
        rw [ht, norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 hϖ0) _)]
        exact hbv
      let tO' : OO y := ⟨t, (mem_valuationRing_iff_norm_le_one₃ _).2 htle⟩
      let r := IsLocalRing.residue (OO y) tO'
      have hc : ∀ i, ∃ c : OO x, IsLocalRing.residue (OO x) c = bb.repr r i := fun i =>
        IsLocalRing.residue_surjective _
      choose c hc using hc
      let sO := tO' - ∑ i, φ0 f hf (c i) * tO (bb i)
      have hs0 : IsLocalRing.residue (OO y) sO = 0 := by
        simp only [sO, map_sub, map_sum, map_mul, ← hmap, hc, residue_teichmullerLift]
        rw [sub_eq_zero]
        refine (bb.sum_repr r).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [Algebra.smul_def]
      have hsv : ((sO : OO y) : y.K) = t - ∑ i, f (c i) * a i := by
        simp [sO, tO', φ0_coe, a, tch]
      have hslt : ‖t - ∑ i, f (c i) * a i‖ < 1 := by
        rw [← hsv]
        exact (res_zero _).1 hs0
      have hsle : ‖t - ∑ i, f (c i) * a i‖ ≤ ‖(ϖ' : y.K)‖ := by
        have := unif_div hϖ' _ hslt
        rw [norm_div, div_le_one (norm_pos_iff.2 hϖ0)] at this
        exact this
      refine ⟨v + ∑ i, ((ϖ : x.K) ^ N * c i) • a i, V.add_mem hv (V.sum_mem fun i _ =>
        V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)), ?_⟩
      have e1 : ∑ i, ((ϖ : x.K) ^ N * c i) • a i = (ϖ' : y.K) ^ N * ∑ i, f (c i) * a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsm, map_mul, map_pow, ← h', mul_assoc]
      have e2 : b - v = (ϖ' : y.K) ^ N * t := by
        rw [ht, mul_div_cancel₀ _ hpN]
      have e3 : b - (v + ∑ i, ((ϖ : x.K) ^ N * c i) • a i) =
          (ϖ' : y.K) ^ N * (t - ∑ i, f (c i) * a i) := by
        rw [e1, mul_sub, ← e2]
        ring
      rw [e3, norm_mul, norm_pow, pow_succ]
      exact mul_le_mul_of_nonneg_left hsle (pow_nonneg (norm_nonneg _) _)
  have : ContinuousSMul x.K y.K := ⟨by
    have : (fun p : x.K × y.K => p.1 • p.2) = fun p => f p.1 * p.2 := funext fun p => hsm p.1 p.2
    rw [this]
    exact (hf.comp continuous_fst).mul continuous_snd⟩
  have : FiniteDimensional x.K V := FiniteDimensional.span_of_finite x.K (Set.finite_range _)
  have hcl : IsClosed (V : Set y.K) := Submodule.closed_of_finiteDimensional V
  have hint : ∀ b : y.K, ‖b‖ ≤ 1 → b ∈ V := fun b hb => by
    suffices hc : b ∈ closure (V : Set y.K) by rwa [hcl.closure_eq] at hc
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt
    obtain ⟨v, hv, hbv⟩ := happ b hb N
    exact ⟨v, hv, by rw [dist_eq_norm]; exact lt_of_le_of_lt hbv hN⟩
  have htop : V = ⊤ := by
    refine eq_top_iff.2 fun b _ => ?_
    rcases eq_or_ne b 0 with rfl | hb0
    · exact V.zero_mem
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hb0)) hlt
    have h1 : ‖b * (ϖ' : y.K) ^ N‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      have := mul_lt_mul_of_pos_left hN (norm_pos_iff.2 hb0)
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hb0)] at this
      exact this.le
    have h2 : b = ((ϖ : x.K)⁻¹) ^ N • (b * (ϖ' : y.K) ^ N) := by
      rw [hsm, map_pow, map_inv₀, ← h', inv_pow, ← mul_assoc, mul_comm _ b, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hϖ0), mul_one]
    rw [h2]
    exact V.smul_mem _ (hint _ h1)
  have hnF : n ≤ F := by
    have h1 := finrank_range_le_card (R := x.K) a
    rw [Fintype.card_fin] at h1
    have h2 : Module.finrank x.K V = n := by
      rw [htop, finrank_top, hfr]
    exact h2 ▸ h1
  refine ⟨by rw [hcard, le_antisymm hFn hnF], fun b => ?_⟩
  have hb : b ∈ V := htop ▸ Submodule.mem_top
  refine Submodule.span_mono ?_ hb
  exact Set.range_subset_iff.2 fun i => ⟨bb i, rfl⟩

end ArtinGaloisProofs.unrOne
