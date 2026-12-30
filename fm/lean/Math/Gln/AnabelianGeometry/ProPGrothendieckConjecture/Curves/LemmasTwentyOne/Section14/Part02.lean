import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter

section
variable {E : Type} [NormedField E] [IsUltrametricDist E]

theorem ultrametric_norm_sub_le_of_le {a b : E} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

theorem ultrametric_norm_add_le_of_le {a b : E} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem ultrametric_norm_add_lt_of_lt {a b : E} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)

def lfB (x : E) : AddSubgroup E where
  carrier := {y | ‖y‖ ≤ ‖x‖}
  add_mem' := fun ha hb => ultrametric_norm_add_le_of_le ha hb
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

theorem mem_lfB_iff_norm_le {x y : E} : y ∈ lfB x ↔ ‖y‖ ≤ ‖x‖ := Iff.rfl

theorem lfB_mono_of_norm_le {x y : E} (h : ‖x‖ ≤ ‖y‖) : lfB x ≤ lfB y := fun _ ha => le_trans ha h

theorem map_mulLeft_lfB {x : E} (hx : x ≠ 0) (y : E) : (lfB y).map (AddMonoidHom.mulLeft x) = lfB (x * y) := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  ext z
  simp only [AddSubgroup.mem_map, mem_lfB_iff_norm_le, AddMonoidHom.coe_mulLeft, norm_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_mul]; gcongr
  · intro hz
    refine ⟨z / x, ?_, by field_simp⟩
    rw [norm_div, div_le_iff₀ h0]; linarith

theorem relIndex_lfB_mul {x y : E} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (lfB (x * y)).relIndex (lfB 1) = (lfB y).relIndex (lfB 1) * (lfB x).relIndex (lfB 1) := by
  have h1 : lfB (x * y) ≤ lfB x := lfB_mono_of_norm_le (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hy)
  have h2 : lfB x ≤ lfB 1 := lfB_mono_of_norm_le (by simpa using hx)
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2]
  congr 1
  have := AddSubgroup.relIndex_map_map_of_injective (f := AddMonoidHom.mulLeft x) (lfB y) (lfB 1)
    (mul_right_injective₀ hx0)
  rw [map_mulLeft_lfB hx0, map_mulLeft_lfB hx0, mul_one] at this
  exact this

theorem relIndex_lfB_pow {x : E} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    (lfB (x ^ n)).relIndex (lfB 1) = (lfB x).relIndex (lfB 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', relIndex_lfB_mul hx0 hx (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx), ih, pow_succ]

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E]

omit [IsUltrametricDist E] in
theorem norm_natCast_prime_eq_inv : ‖(p : E)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] E), norm_algebraMap', Padic.norm_p]

theorem exists_card_eq_pow_of_rank_le (V : Type) [AddCommGroup V] [Module (ZMod p) V] {n : ℕ} (hr : Module.rank (ZMod p) V ≤ n) :
    ∃ d ≤ n, Nat.card V = p ^ d := by
  have : Module.Finite (ZMod p) V := Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨Module.finrank (ZMod p) V, Module.finrank_le_of_rank_le hr, ?_⟩
  have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
  rwa [Nat.card_zmod] at this

theorem exists_relIndex_lfB_prime_eq_pow [FiniteDimensional ℚ_[p] E] : ∃ d ≤ Module.finrank ℚ_[p] E, (lfB (p : E)).relIndex (lfB 1) = p ^ d := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hpl : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  let V := lfB (1 : E) ⧸ (lfB (p : E)).addSubgroupOf (lfB 1)
  let _ : Module (ZMod p) V := QuotientAddGroup.zmodModule (by
    intro x
    have hx : ‖x.1‖ ≤ 1 := by simpa using mem_lfB_iff_norm_le.1 x.2
    rw [AddSubgroup.mem_addSubgroupOf, mem_lfB_iff_norm_le]
    simp only [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx)
  have hr : Module.rank (ZMod p) V ≤ (Module.finrank ℚ_[p] E : ℕ) := by
    apply rank_le
    intro s hs
    have key : LinearIndependent ℚ_[p] (fun i : s => ((Quotient.out i.1 : lfB (1 : E)) : E)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne
      push Not at hne
      obtain ⟨j, hj⟩ := hne
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖g i‖) ⟨j, Finset.mem_univ _⟩
      have h0 : 0 < ‖g i0‖ := (norm_pos_iff.2 hj).trans_le (hi0 j (Finset.mem_univ _))
      have h0' : g i0 ≠ 0 := norm_pos_iff.1 h0
      have hn : ∀ i, ∃ n : ℕ, ‖(n : ℚ_[p]) - g i / g i0‖ < (p : ℝ)⁻¹ := by
        intro i
        have : ‖g i / g i0‖ ≤ 1 := by
          rw [norm_div, div_le_one h0]; exact hi0 i (Finset.mem_univ _)
        obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = g i / g i0 := ⟨⟨_, this⟩, rfl⟩
        obtain ⟨n, hn⟩ := PadicInt.denseRange_natCast.exists_dist_lt z hpi
        refine ⟨n, ?_⟩
        rw [dist_comm, dist_eq_norm, PadicInt.norm_def] at hn
        rw [← hz]
        simpa using hn
      choose n hn using hn
      have hsum : ∑ i : s, (n i : ZMod p) • (i : V) = 0 := by
        have e1 : ∀ i : s, (n i : ZMod p) • (i : V) = QuotientAddGroup.mk' _ (n i • (Quotient.out i.1 : lfB (1 : E))) := by
          intro i
          rw [Nat.cast_smul_eq_nsmul, map_nsmul]
          congr 1
          exact (QuotientAddGroup.out_eq' _).symm
        simp_rw [e1]
        rw [← map_sum, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
        have e2 : ((∑ i : s, n i • (Quotient.out i.1 : lfB (1 : E)) : lfB (1 : E)) : E) =
            ∑ i : s, ((n i : ℚ_[p]) - g i / g i0) • ((Quotient.out i.1 : lfB (1 : E)) : E) := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
          rw [hg]
          simp [Nat.cast_smul_eq_nsmul]
        rw [e2]
        refine sum_mem fun i _ => ?_
        have hx : ‖((Quotient.out i.1 : lfB (1 : E)) : E)‖ ≤ 1 := by simpa using mem_lfB_iff_norm_le.1 (Quotient.out i.1 : lfB (1 : E)).2
        rw [mem_lfB_iff_norm_le, norm_smul, norm_natCast_prime_eq_inv]
        exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans (hn i).le
      have h1 := (Fintype.linearIndependent_iff.1 hs) _ hsum i0
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 : ‖(n i0 : ℚ_[p])‖ < 1 := by
        have := (Padic.norm_intCast_lt_one_iff (p := p) (k := (n i0 : ℤ))).2 (by exact_mod_cast h1)
        simpa using this
      have h3 := hn i0
      rw [div_self h0', norm_sub_rev] at h3
      have := ultrametric_norm_add_lt_of_lt (h3.trans hpl) h2
      simp at this
    simpa using key.fintype_card_le_finrank
  exact exists_card_eq_pow_of_rank_le p V hr

theorem exists_ne_norm_sub_le_of_card [FiniteDimensional ℚ_[p] E] (l : E) (N t C : ℕ) (hN : N ≠ 0) (hd : Module.finrank ℚ_[p] E ≤ C * N)
    (hl : ‖l‖ ≤ 1) (ht : (p : ℝ)⁻¹ ^ t ≤ ‖l‖ ^ N) (x : Fin (p ^ (t * C) + 1) → E) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ i j, i ≠ j ∧ ‖x i - x j‖ ≤ ‖l‖ := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hpl : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hN] at ht
    exact absurd ht (not_le.2 (by positivity))
  have hpE : (p : E) ≠ 0 := norm_pos_iff.1 (by rw [norm_natCast_prime_eq_inv p]; exact hpi)
  obtain ⟨d, hd', hI⟩ := exists_relIndex_lfB_prime_eq_pow (E := E) p
  have h1 : lfB ((p : E) ^ t) ≤ lfB (l ^ N) := lfB_mono_of_norm_le (by rw [norm_pow, norm_pow, norm_natCast_prime_eq_inv p]; exact ht)
  have h2 := AddSubgroup.relIndex_dvd_of_le_left (lfB (1 : E)) h1
  rw [relIndex_lfB_pow hl0 hl, relIndex_lfB_pow hpE (by rw [norm_natCast_prime_eq_inv p]; exact hpl.le), hI] at h2
  have h3 := Nat.le_of_dvd (by positivity) h2
  have h4 : (lfB l).relIndex (lfB 1) ≠ 0 := by
    intro h
    rw [h, zero_pow hN, zero_dvd_iff] at h2
    exact absurd h2 (by positivity)
  have h5 : (lfB l).relIndex (lfB 1) ≤ p ^ (t * C) := by
    rw [← pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hN]
    refine h3.trans ?_
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right hp0
    calc d * t ≤ C * N * t := by gcongr; exact hd'.trans hd
      _ = _ := by ring
  let V := lfB (1 : E) ⧸ (lfB l).addSubgroupOf (lfB 1)
  have : Finite V := Nat.finite_of_card_ne_zero h4
  let f : Fin (p ^ (t * C) + 1) → V := fun i => QuotientAddGroup.mk ⟨x i, by simpa [mem_lfB_iff_norm_le] using hx i⟩
  have : ¬ Function.Injective f := by
    intro hf
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin] at this
    exact absurd (this.trans h5) (by omega)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 this
  refine ⟨i, j, hne, ?_⟩
  have := (QuotientAddGroup.eq_iff_sub_mem).1 hij
  exact this
end

section
variable {p : ℕ} [Fact p.Prime] {H : ℕ → OpenSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

theorem index_le_index_zero_mul_pow_of_st (h : N.LimitFieldCondition H) (n : ℕ) : (H n).toSubgroup.index ≤ (H 0).toSubgroup.index * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (H (n + 1)).toSubgroup ≤ (H n).toSubgroup := (h n).1
    rw [← Subgroup.relIndex_mul_index h1]
    calc _ ≤ p * ((H 0).toSubgroup.index * p ^ n) := Nat.mul_le_mul (h n).2 ih
      _ = _ := by ring

theorem exists_ne_norm_sub_le_of_fixed (h : N.LimitFieldCondition H) (n t : ℕ) (l : PadicAlgCl p) (hf : ∀ σ ∈ H n, σ l = l) (hl : ‖l‖ ≤ 1)
    (ht : (p : ℝ)⁻¹ ^ t ≤ ‖l‖ ^ p ^ n) (x : Fin (p ^ (t * (H 0).toSubgroup.index) + 1) → PadicAlgCl p)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hxf : ∀ i, ∀ σ ∈ H n, σ (x i) = x i) : ∃ i j, i ≠ j ∧ ‖x i - x j‖ ≤ ‖l‖ := by
  let E := IntermediateField.fixedField (H n).toSubgroup
  have e : E.fixingSubgroup = (H n).toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨(H n).toSubgroup, (H n).isClosed⟩
  have : FiniteDimensional ℚ_[p] E := (InfiniteGalois.isOpen_iff_finite E).1 (by rw [e]; exact (H n).isOpen)
  have hd : Module.finrank ℚ_[p] E ≤ (H 0).toSubgroup.index * p ^ n := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, e]; exact index_le_index_zero_mul_pow_of_st h n
  have hm : ∀ y, (∀ σ ∈ H n, σ y = y) → y ∈ E := fun y hy => (IntermediateField.mem_fixedField_iff _ _).2 hy
  exact exists_ne_norm_sub_le_of_card (E := E) p ⟨l, hm l hf⟩ (p ^ n) t _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hd hl ht
    (fun i => ⟨x i, hm _ (hxf i)⟩) hx
end
end ProPGrothendieck.CurveTowers.U
