import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Freeness
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.DualBasis

open NumberField
noncomputable section
namespace MumfordTateTateForms.LU

section Lemmas₂
variable {p : ℕ} [Fact p.Prime]

lemma norm_algebraMap_padicComplex₂ (x : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ := norm_algebraMap' ℂ_[p] x

lemma norm_intCast_padicComplex (a : ℤ) : ‖(a : ℂ_[p])‖ = ‖(a : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) a, norm_algebraMap_padicComplex₂]

lemma norm_natCast_p_padicComplex₂ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap_padicComplex₂, Padic.norm_p]

lemma norm_intCast_le_inv_pow_iff_dvd₂ (a : ℤ) (r : ℕ) : ‖(a : ℂ_[p])‖ ≤ ((p : ℝ) ^ r)⁻¹ ↔ ((p : ℤ) ^ r) ∣ a := by
  rw [norm_intCast_padicComplex, ← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast]

lemma norm_intCast_lt_one_iff_dvd₂ (a : ℤ) : ‖(a : ℂ_[p])‖ < 1 ↔ (p : ℤ) ∣ a := by
  rw [norm_intCast_padicComplex, ← PadicInt.norm_int_lt_one_iff_dvd, PadicInt.norm_def, PadicInt.coe_intCast]

lemma norm_intCast_padicComplex_le_one (a : ℤ) : ‖(a : ℂ_[p])‖ ≤ 1 := by
  rw [norm_intCast_padicComplex]; exact Padic.norm_int_le_one a

lemma exists_unit_mul_eq_mul_of_norm_intCast_le (a a' : ℤ) (h : ‖(a : ℂ_[p])‖ ≤ ‖(a' : ℂ_[p])‖) :
    ∃ s c : ℤ, ‖(s : ℂ_[p])‖ = 1 ∧ s * a = a' * c := by
  rcases eq_or_ne a' 0 with rfl | h0
  · refine ⟨1, 0, by simp, ?_⟩
    have ha : a = 0 := by simpa using h
    simp [ha]
  · have hg : 0 < Int.gcd a a' := by
      first
      | exact Int.gcd_pos_of_ne_zero_right a h0
      | exact Int.gcd_pos_iff.mpr (Or.inr h0)
    obtain ⟨g, m, m', g0, hmm, rfl, rfl⟩ := Int.exists_gcd_one' hg
    refine ⟨m', m, ?_, by ring⟩
    have hg0 : (g : ℂ_[p]) ≠ 0 := by exact_mod_cast g0.ne'
    have hle : ‖(m : ℂ_[p])‖ ≤ ‖(m' : ℂ_[p])‖ := by
      have h' := h
      push_cast at h'
      rw [norm_mul, norm_mul] at h'
      exact le_of_mul_le_mul_right h' (norm_pos_iff.mpr hg0)
    by_contra hne
    have hm' : (p : ℤ) ∣ m' := (norm_intCast_lt_one_iff_dvd₂ m').mp (lt_of_le_of_ne (norm_intCast_padicComplex_le_one m') hne)
    have hm : (p : ℤ) ∣ m := (norm_intCast_lt_one_iff_dvd₂ m).mp (lt_of_le_of_lt hle ((norm_intCast_lt_one_iff_dvd₂ m').mpr hm'))
    have hd : (p : ℤ) ∣ ((Int.gcd m m' : ℕ) : ℤ) := by
      first
      | exact Int.dvd_gcd hm hm'
      | exact Int.dvd_coe_gcd hm hm'
    rw [hmm, Nat.cast_one] at hd
    have h1 : p ∣ 1 := by exact_mod_cast hd
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp h1)

end Lemmas₂

theorem card_residueRing_eq_pow_finrank {p : ℕ} [Fact p.Prime] {k : IntermediateField ℚ_[p] ℂ_[p]} {r : ℕ} {V : Subring ℂ_[p]} {O : Type} [CommRing O] {π : V →+* O}
    (h : Red k r V π) : Nat.card O = p ^ (r * Module.finrank ℚ_[p] k) ∧ Fr (p ^ r) (Int.castRingHom O) ∧ ∀ a : ℤ, (a : O) = 0 → (p ^ r : ℤ) ∣ a := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpc : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hε0 : (0 : ℝ) < ((p : ℝ) ^ r)⁻¹ := by positivity
  have hε1 : ((p : ℝ) ^ r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp h.pos.ne')
  have hker : ∀ a : ℤ, (a : O) = 0 ↔ ((p : ℤ) ^ r) ∣ a := by
    intro a
    rw [← map_intCast π a, h.ker]
    have e : ((a : V) : ℂ_[p]) = (a : ℂ_[p]) := by simp
    rw [e]
    exact norm_intCast_le_inv_pow_iff_dvd₂ a r
  have hS : IsCompact (V : Set ℂ_[p]) := by
    let S : Submodule ℚ_[p] ℂ_[p] := Subalgebra.toSubmodule k.toSubalgebra
    haveI := h.fin
    haveI : FiniteDimensional ℚ_[p] S := by
      first
      | exact h.fin
      | exact Module.Finite.equiv (Subalgebra.toSubmoduleEquiv k.toSubalgebra).symm
    haveI : ProperSpace S := FiniteDimensional.proper ℚ_[p] S
    have hc := (isCompact_closedBall (0 : S) 1).image continuous_subtype_val
    convert hc using 1
    ext x
    simp only [SetLike.mem_coe, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    rw [h.mem]
    constructor
    · rintro ⟨hk, hn⟩; exact ⟨⟨x, hk⟩, hn, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  haveI hfinO : Finite O := by
    letI : TopologicalSpace O := ⊥
    haveI : DiscreteTopology O := ⟨rfl⟩
    haveI : CompactSpace V := isCompact_iff_compactSpace.mp hS
    have hc : Continuous π := by
      rw [continuous_discrete_rng]
      intro o
      rw [Metric.isOpen_iff]
      intro x hx
      refine ⟨((p : ℝ) ^ r)⁻¹, hε0, fun y hy => ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      have hy' : ‖(y : ℂ_[p]) - (x : ℂ_[p])‖ < ((p : ℝ) ^ r)⁻¹ := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hy
        exact hy
      have h0 : π (y - x) = 0 := (h.ker _).mpr hy'.le
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, hx]
    have hfin := (isCompact_range hc).finite_of_discrete
    rw [h.surj.range_eq] at hfin
    exact Set.finite_univ_iff.mp hfin
  have hfN : ∀ a : ℤ, (((Int.castRingHom V) a : V) : ℂ_[p]) = (a : ℂ_[p]) := by intro a; simp
  obtain ⟨n, b, hsp, hind⟩ := exists_spanning_independent_residue_family h (Int.castRingHom V) (p : ℤ)
    (by simp only [hfN]; rw [Int.cast_natCast, norm_natCast_p_padicComplex₂]; exact inv_lt_one_of_one_lt₀ hp)
    (by
      intro a ha
      simp only [hfN] at ha ⊢
      have h1 := (norm_intCast_le_inv_pow_iff_dvd₂ a 1).mpr (by simpa using (norm_intCast_lt_one_iff_dvd₂ a).mp ha)
      rw [Int.cast_natCast, norm_natCast_p_padicComplex₂]
      simpa using h1)
    (by
      intro a a' haa
      simp only [hfN] at haa ⊢
      exact exists_unit_mul_eq_mul_of_norm_intCast_le a a' haa)
  have hπf : ∀ a : ℤ, π (Int.castRingHom V a) = Int.castRingHom O a := by intro a; simp
  have hsp2 : ∀ y, ∃ a : Fin n → ℤ, y = ∑ i, (Int.castRingHom O) (a i) * b i := by
    intro y
    obtain ⟨a, ha⟩ := hsp y
    exact ⟨a, by simpa only [hπf] using ha⟩
  have hind2 : ∀ a : Fin n → ℤ, ∑ i, (Int.castRingHom O) (a i) * b i = 0 → ∀ i, (Int.castRingHom O) (a i) = 0 := by
    intro a ha i
    have := hind a (by simpa only [hπf] using ha) i
    simpa only [hπf] using this
  have hFr : Fr (p ^ r) (Int.castRingHom O) := by
    refine ⟨?_, ⟨1, map_one _, fun a ha => ?_⟩, n, b, hsp2, hind2⟩
    · show (((p ^ r : ℕ) : ℤ) : O) = 0
      exact (hker _).mpr (by push_cast; exact dvd_rfl)
    · rw [one_mul]; push_cast; exact (hker a).mp ha
  choose v hv using h.surj
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℂ_[p], ∀ i, w i = (v (b i) : ℂ_[p]) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => by rw [hw]; exact ((h.mem _).mp (v (b i)).2).2
  have hwk : ∀ i, w i ∈ k := fun i => by rw [hw]; exact ((h.mem _).mp (v (b i)).2).1
  have hπsum : ∀ c : Fin n → ℤ, π (∑ i, (c i : V) * v (b i)) = ∑ i, (c i : O) * b i := by
    intro c; simp [map_sum, hv]
  have hcoe : ∀ c : Fin n → ℤ, ((∑ i, (c i : V) * v (b i) : V) : ℂ_[p]) = ∑ i, (c i : ℂ_[p]) * w i := by
    intro c; simp [hw]
  have hLI : LinearIndependent ℚ_[p] w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push_neg at hne
    obtain ⟨i1, hi1⟩ := hne
    obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i1, Finset.mem_univ _⟩
    have hc0 : c i0 ≠ 0 := by
      intro h0
      apply hi1
      have := hmax i1 (Finset.mem_univ _)
      simp only [h0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    obtain ⟨d, hd⟩ : ∃ d : Fin n → ℚ_[p], ∀ i, d i = c i / c i0 := ⟨_, fun _ => rfl⟩
    have hd1 : ∀ i, ‖d i‖ ≤ 1 := fun i => by
      rw [hd, norm_div]
      exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) (norm_nonneg _)
    have hdi0 : d i0 = 1 := by rw [hd, div_self hc0]
    have hdsum : ∑ i, algebraMap ℚ_[p] ℂ_[p] (d i) * w i = 0 := by
      have e : ∑ i, algebraMap ℚ_[p] ℂ_[p] (d i) * w i
          = algebraMap ℚ_[p] ℂ_[p] (c i0)⁻¹ * ∑ i, c i • w i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd i, Algebra.smul_def, ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (c i)]
      rw [e, hc, mul_zero]
    obtain ⟨a, ha⟩ : ∃ a : Fin n → ℕ, ∀ i, a i = PadicInt.appr ⟨d i, hd1 i⟩ r := ⟨_, fun _ => rfl⟩
    have happr : ∀ i, ‖d i - ((a i : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
      intro i
      have := (PadicInt.norm_le_pow_iff_mem_span_pow _ r).mpr (PadicInt.appr_spec r ⟨d i, hd1 i⟩)
      rw [zpow_neg, zpow_natCast, PadicInt.norm_def] at this
      rw [ha i]
      first
      | exact this
      | (push_cast at this; exact this)
      | simpa using this
    have hz : ‖((∑ i, (((a i : ℕ) : ℤ) : V) * v (b i) : V) : ℂ_[p])‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
      rw [hcoe]
      have e : ∑ i, ((((a i : ℕ) : ℤ)) : ℂ_[p]) * w i
          = ∑ i, algebraMap ℚ_[p] ℂ_[p] (((a i : ℕ) : ℚ_[p]) - d i) * w i := by
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hdsum, sub_zero, map_natCast, Int.cast_natCast]
      rw [e]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0.le fun i _ => ?_
      rw [norm_mul, norm_algebraMap_padicComplex₂, norm_sub_rev]
      calc ‖d i - ((a i : ℕ) : ℚ_[p])‖ * ‖w i‖ ≤ ((p : ℝ) ^ r)⁻¹ * 1 :=
            mul_le_mul (happr i) (hw1 i) (norm_nonneg _) hε0.le
        _ = ((p : ℝ) ^ r)⁻¹ := mul_one _
    have hz0 := (h.ker _).mpr hz
    rw [hπsum] at hz0
    have hai := hind2 (fun i => ((a i : ℕ) : ℤ)) (by simpa using hz0) i0
    have hdv : ((p : ℤ) ^ r) ∣ ((a i0 : ℕ) : ℤ) := (hker _).mp (by simpa using hai)
    have hn1 : ‖((a i0 : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
      have := (norm_intCast_le_inv_pow_iff_dvd₂ _ r).mpr hdv
      rw [norm_intCast_padicComplex, Int.cast_natCast] at this
      exact this
    have h2 := happr i0
    rw [hdi0] at h2
    have : ‖(1 : ℚ_[p])‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
      calc ‖(1 : ℚ_[p])‖ = ‖(1 - ((a i0 : ℕ) : ℚ_[p])) + ((a i0 : ℕ) : ℚ_[p])‖ := by ring_nf
        _ ≤ max ‖1 - ((a i0 : ℕ) : ℚ_[p])‖ ‖((a i0 : ℕ) : ℚ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ ((p : ℝ) ^ r)⁻¹ := max_le h2 hn1
    rw [norm_one] at this
    linarith
  let W : Submodule ℚ_[p] ℂ_[p] := Submodule.span ℚ_[p] (Set.range w)
  have hWc : IsClosed (W : Set ℂ_[p]) := by
    haveI : FiniteDimensional ℚ_[p] W := by
      first
      | exact FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range w)
      | exact FiniteDimensional.span_of_finite (Set.finite_range w)
      | infer_instance
    exact Submodule.closed_of_finiteDimensional W
  have hwW : ∀ i, w i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have happ : ∀ m : ℕ, ∀ y : V, ∃ u ∈ W, ‖(y : ℂ_[p]) - u‖ ≤ (((p : ℝ) ^ r)⁻¹) ^ m := by
    intro m
    induction m with
    | zero =>
      intro y
      refine ⟨0, W.zero_mem, ?_⟩
      rw [sub_zero, pow_zero]
      exact ((h.mem _).mp y.2).2
    | succ m ih =>
      intro y
      obtain ⟨c, hc⟩ := hsp2 (π y)
      obtain ⟨z, hzdef⟩ : ∃ z : V, z = y - ∑ i, (c i : V) * v (b i) := ⟨_, rfl⟩
      have hz0 : π z = 0 := by
        rw [hzdef, map_sub, hπsum, sub_eq_zero, hc]
        simp
      have hzn := (h.ker z).mp hz0
      have hzk : (z : ℂ_[p]) ∈ k := ((h.mem _).mp z.2).1
      have hpk : ((p : ℂ_[p]) ^ r) ∈ k := by simpa using k.algebraMap_mem ((p : ℚ_[p]) ^ r)
      have hp0' : ((p : ℂ_[p]) ^ r) ≠ 0 := pow_ne_zero _ hpc
      have hzc : (z : ℂ_[p]) = (y : ℂ_[p]) - ∑ i, (c i : ℂ_[p]) * w i := by
        rw [← hcoe, hzdef]; rfl
      have hz'V : (z : ℂ_[p]) / (p : ℂ_[p]) ^ r ∈ V := by
        rw [h.mem]
        refine ⟨k.div_mem hzk hpk, ?_⟩
        rw [norm_div, norm_pow, norm_natCast_p_padicComplex₂, inv_pow, div_inv_eq_mul]
        calc ‖(z : ℂ_[p])‖ * (p : ℝ) ^ r ≤ ((p : ℝ) ^ r)⁻¹ * (p : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right hzn (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      obtain ⟨u', hu', hu'n⟩ := ih ⟨_, hz'V⟩
      refine ⟨∑ i, ((c i : ℚ_[p])) • w i + ((p : ℚ_[p]) ^ r) • u',
        W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (hwW i)) (W.smul_mem _ hu'), ?_⟩
      have hzz : (p : ℂ_[p]) ^ r * ((z : ℂ_[p]) / (p : ℂ_[p]) ^ r) = z := by
        field_simp
      have e : (y : ℂ_[p]) - (∑ i, ((c i : ℚ_[p])) • w i + ((p : ℚ_[p]) ^ r) • u')
          = (p : ℂ_[p]) ^ r * ((z : ℂ_[p]) / (p : ℂ_[p]) ^ r - u') := by
        rw [mul_sub, hzz, hzc]
        simp only [Algebra.smul_def, map_intCast, map_pow, map_natCast]
        ring
      rw [e, norm_mul, norm_pow, norm_natCast_p_padicComplex₂, inv_pow, pow_succ']
      exact mul_le_mul_of_nonneg_left hu'n (by positivity)
  have hVW : ∀ y : V, (y : ℂ_[p]) ∈ W := by
    intro y
    refine hWc.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hε1
    obtain ⟨u, hu, hun⟩ := happ m y
    exact ⟨u, hu, by rw [dist_eq_norm]; exact lt_of_le_of_lt hun hm⟩
  have hkW : ∀ x : ℂ_[p], x ∈ k → x ∈ W := by
    intro x hx
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x‖ hp
    have hpm : ((p : ℂ_[p]) ^ m) ≠ 0 := pow_ne_zero _ hpc
    have hpk : ((p : ℂ_[p]) ^ m) ∈ k := by simpa using k.algebraMap_mem ((p : ℚ_[p]) ^ m)
    have hxV : (p : ℂ_[p]) ^ m * x ∈ V := by
      rw [h.mem]
      refine ⟨k.mul_mem hpk hx, ?_⟩
      rw [norm_mul, norm_pow, norm_natCast_p_padicComplex₂, inv_pow]
      calc ((p : ℝ) ^ m)⁻¹ * ‖x‖ ≤ ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left hm.le (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hmem := hVW ⟨_, hxV⟩
    have e : x = ((p : ℚ_[p]) ^ m)⁻¹ • ((p : ℂ_[p]) ^ m * x) := by
      rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast, ← mul_assoc, inv_mul_cancel₀ hpm, one_mul]
    rw [e]
    exact W.smul_mem _ hmem
  have hfr : Module.finrank ℚ_[p] k = n := by
    let w' : Fin n → k := fun i => ⟨w i, hwk i⟩
    have hli : LinearIndependent ℚ_[p] w' := LinearIndependent.of_comp k.val.toLinearMap hLI
    have hspan : ⊤ ≤ Submodule.span ℚ_[p] (Set.range w') := by
      rintro ⟨x, hx⟩ -
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℚ_[p])).mp (hkW x hx)
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨c, Subtype.ext ?_⟩
      first
      | simpa [w'] using hc
      | (show k.val (∑ i, c i • w' i) = x
         rw [map_sum]; simp only [map_smul]; exact hc)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Fintype.card_fin]
  have hkerI : RingHom.ker (Int.castRingHom O) = Ideal.span {((p ^ r : ℕ) : ℤ)} := by
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, eq_intCast, hker, Nat.cast_pow]
  have hcardq : Nat.card (ℤ ⧸ RingHom.ker (Int.castRingHom O)) = p ^ r := by
    rw [hkerI, Nat.card_congr (Int.quotientSpanNatEquivZMod (p ^ r)).toEquiv, Nat.card_zmod]
  refine ⟨?_, hFr, fun a ha => ?_⟩
  · rw [hfr, card_eq_card_quotient_ker_pow hsp2 hind2, hcardq, ← pow_mul]
  · exact (hker a).mp ha

theorem mem_closure_unitBall_iff {p : ℕ} [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) (x : ℂ_[p]) :
    x ∈ Subring.closure {x | x ∈ k ∧ ‖x‖ ≤ 1} ↔ x ∈ k ∧ ‖x‖ ≤ 1 := by
  constructor
  · intro hx
    induction hx using Subring.closure_induction with
    | mem x hx => exact hx
    | zero => exact ⟨k.zero_mem, by simp⟩
    | one => exact ⟨k.one_mem, by simp⟩
    | add x y _ _ hx hy =>
      exact ⟨k.add_mem hx.1 hy.1, (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx.2 hy.2)⟩
    | neg x _ hx => exact ⟨k.neg_mem hx.1, by simpa using hx.2⟩
    | mul x y _ _ hx hy =>
      refine ⟨k.mul_mem hx.1 hy.1, ?_⟩
      rw [norm_mul]
      nlinarith [norm_nonneg x, norm_nonneg y, hx.2, hy.2]
  · intro hx
    exact Subring.subset_closure hx

end MumfordTateTateForms.LU
