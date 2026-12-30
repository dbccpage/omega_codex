import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.PolePreservation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.Statement
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem tendsto_zpow_sub_atTop_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (n : ℤ) : Tendsto (fun m : ℤ => c ^ (m - n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_forall_zpow_le_of_lt_one hc hc1 (show 0 < ε / 2 by positivity)
  refine ⟨N + n, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_pos hc _)]
  linarith [hN (m - n) (by omega)]

section O6L
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem norm_coeff_zpow_le_one (z : K →+* K) (hzle : ∀ y, ‖z y‖ ≤ ‖y‖) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hf : ∀ x j m, HasSum (fun n : ℤ => C.co x (π j) n * C.co ((U ^ n : Kˣ) : K) j m) (C.co (z x) j m))
    (m : ℤ) (j : Fin (r + 1)) (n : ℤ) : ‖C.co ((U ^ m : Kˣ) : K) j n‖ ≤ 1 := by
  have h := hf (DiscMonomial C.toLr (π j) m) j n
  rw [coeff_discMonomial, Pi.single_eq_same] at h
  have e := h.unique ((hasSum_ite_eq m (C.co ((U ^ m : Kˣ) : K) j n)).congr_fun (fun n' => by
    by_cases hn : n' = m
    · subst hn; simp
    · simp [hn, Pi.single_eq_of_ne hn]))
  rw [← e]
  refine (norm_laurentCoeff_le₂ C.toLr _ j n).trans ((hzle _).trans (norm_le_of_laurentCoeff_le C.toLr zero_le_one (fun j' i => ?_)))
  rw [coeff_discMonomial]
  by_cases h1 : j' = π j
  · subst h1; rw [Pi.single_eq_same]
    by_cases h2 : i = m
    · subst h2; simp
    · rw [Pi.single_eq_of_ne h2, norm_zero]; exact zero_le_one
  · rw [Pi.single_eq_of_ne h1]; simp

theorem exists_norm_coeff_pow_le_geometric (U : Kˣ) (hU0 : ∀ j i, i < 0 → C.co U j i = 0) (hUt : ∀ j, ‖C.co U j 0‖ < 1)
    (hU1 : ∀ j i, ‖C.co U j i‖ ≤ 1) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (m : ℕ) j n, ‖C.co ((U ^ (m : ℤ) : Kˣ) : K) j n‖ ≤ c ^ ((m : ℤ) - n) := by
  obtain ⟨c, hc0, hc1, htc⟩ := exists_lt_one_norm_constCoeff_le (fun j i => C.co (U : K) j i) hUt
  have hW : HasGeometricCoeffBound C.toLr c U 1 := by
    intro j m
    rcases lt_trichotomy m 0 with hm | hm | hm
    · rw [hU0 j m hm, norm_zero]; exact zpow_nonneg hc0.le _
    · subst hm; simpa using htc j
    · exact (hU1 j m).trans (one_le_zpow_of_nonpos₀ hc0 hc1.le (by omega))
  refine ⟨c, hc0, hc1, fun m j n => ?_⟩
  rw [coe_units_zpow_natCast]
  have := hasGeometricCoeffBound_pow C.toLr hc0 hW m j n
  simpa using this

end O6L

section O6L2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem hasSum_polarCoeff_mul_substitution (z : K →+* K) (hzle : ∀ y, ‖z y‖ ≤ ‖y‖) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hU0 : ∀ j i, i < 0 → C.co U j i = 0) (hUt : ∀ j, ‖C.co U j 0‖ < 1) (hU1 : ∀ j i, ‖C.co U j i‖ ≤ 1)
    (hf : ∀ x j m, HasSum (fun n : ℤ => C.co x (π j) n * C.co ((U ^ n : Kˣ) : K) j m) (C.co (z x) j m))
    (x : K) (hx : x ∈ C.A) (j : Fin (r + 1)) (n : ℤ) :
    HasSum (fun p => po (C.co x) p * C.co (z (X.ex (X.fn p))) j n) (C.co (z x) j n - if n = 0 then C.co x 0 0 else 0) := by
  obtain ⟨c, hc0, hc1, hPc⟩ := exists_norm_coeff_pow_le_geometric U hU0 hUt hU1
  have hP1 := norm_coeff_zpow_le_one z hzle π U hf
  set g : PolarIndex r → ℤ → ℂ_[l] := fun p m => (D.a p (π j) m : ℂ_[l]) * C.co ((U ^ m : Kˣ) : K) j n with hgdef
  have hg1 : ∀ p m, ‖g p m‖ ≤ 1 := fun p m => by
    simp only [hgdef, norm_mul]
    exact mul_le_one₀ ((D.ec p).2.2.2 _ _) (norm_nonneg _) (hP1 m j n)
  have hgt : ∀ p, Tendsto (g p) cofinite (𝓝 0) := by
    intro p
    apply tendsto_cofinite_of_atBot_atTop
    · have ht := tendsto_laurentCoeff_atBot₂ C.toLr (X.ex (X.fn p)) (π j)
      rw [coeff_expansion_polarFunction X p] at ht
      refine squeeze_zero_norm (fun m => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 ht)
      simp only [hgdef, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hP1 m j n)
    · refine squeeze_zero_norm' ?_ (tendsto_zpow_sub_atTop_zero hc0 hc1 n)
      filter_upwards [eventually_ge_atTop (0 : ℤ)] with m hm
      obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
      simp only [hgdef, norm_mul]
      calc _ ≤ 1 * c ^ ((m' : ℤ) - n) := mul_le_mul ((D.ec p).2.2.2 _ _) (hPc m' j n) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hG := tendsto_mul_prod_cofinite_zero (fun p => po (C.co x) p) (tendsto_polarCoeff_cofinite_zero C.toLr x) g hgt hg1
  have hR : ∀ p, HasSum (fun m => po (C.co x) p * g p m) (po (C.co x) p * C.co (z (X.ex (X.fn p))) j n) := by
    intro p
    have h := hf (X.ex (X.fn p)) j n
    rw [coeff_expansion_polarFunction X p] at h
    exact h.mul_left _
  have hCc : ∀ m, HasSum (fun p => po (C.co x) p * g p m)
      ((C.co x (π j) m - if m = 0 then C.co x 0 0 else 0) * C.co ((U ^ m : Kˣ) : K) j n) := by
    intro m
    have h := ((C.ft x).1.1 hx (π j) m).mul_right (C.co ((U ^ m : Kˣ) : K) j n)
    refine h.congr_fun (fun p => ?_)
    simp only [hgdef, integerEmbedding_eq_coe X.pl.2.1]
    ring
  obtain ⟨s, hs1, hs2⟩ := fubini_exists_hasSum_rows_and_columns (fun q : PolarIndex r × ℤ => po (C.co x) q.1 * g q.1 q.2) hG _ _ hR hCc
  have h3 := (hf x j n).sub (hasSum_ite_eq (0 : ℤ) (C.co x 0 0 * C.co ((U ^ (0 : ℤ) : Kˣ) : K) j n))
  have e := hs2.unique (h3.congr_fun (fun m => ?_))
  · rw [e] at hs1
    convert hs1 using 1
    rw [zpow_zero, Units.val_one, laurentCoeff_one₂]
    split_ifs <;> ring
  · by_cases hm : m = 0
    · subst hm; simp; ring
    · simp [hm]

end O6L2

section O6L3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem norm_expansion_polarFunction_le_one (p : PolarIndex r) : ‖X.ex (X.fn p)‖ ≤ 1 :=
  norm_le_of_laurentCoeff_le C.toLr zero_le_one (fun j i => by rw [coeff_expansion_polarFunction X p]; exact (D.ec p).2.2.2 _ _)

theorem substitution_mem_A (z : K →+* K) (hzle : ∀ y, ‖z y‖ ≤ ‖y‖) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hU0 : ∀ j i, i < 0 → C.co U j i = 0) (hUt : ∀ j, ‖C.co U j 0‖ < 1) (hU1 : ∀ j i, ‖C.co U j i‖ ≤ 1)
    (hf : ∀ x j m, HasSum (fun n : ℤ => C.co x (π j) n * C.co ((U ^ n : Kˣ) : K) j m) (C.co (z x) j m))
    (hzA : ∀ p, z (X.ex (X.fn p)) ∈ C.A) (x : K) (hx : x ∈ C.A) : z x ∈ C.A := by
  have hst := hasSum_polarCoeff_mul_substitution X z hzle π U hU0 hUt hU1 hf x hx
  rw [(C.ft _).1]
  intro j n
  set y : PolarIndex r → K := fun p => z (X.ex (X.fn p)) with hydef
  have hy1 : ∀ p, ‖y p‖ ≤ 1 := fun p => (hzle _).trans (norm_expansion_polarFunction_le_one X p)
  set g : PolarIndex r → PolarIndex r → ℂ_[l] := fun p p' => po (C.co (y p)) p' * C.ι (D.a p' j n) with hgdef
  have hg1 : ∀ p p', ‖g p p'‖ ≤ 1 := fun p p' => by
    simp only [hgdef, norm_mul, integerEmbedding_eq_coe X.pl.2.1]
    exact mul_le_one₀ ((norm_laurentCoeff_le₂ C.toLr _ _ _).trans (hy1 p)) (norm_nonneg _) ((D.ec p').2.2.2 _ _)
  have hgt : ∀ p, Tendsto (g p) cofinite (𝓝 0) := fun p => by
    have h2 : Tendsto (fun p' => po (C.co (y p)) p' * C.ι (D.a p' j n)) cofinite (𝓝 0) := by
      refine squeeze_zero_norm (fun p' => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_polarCoeff_cofinite_zero C.toLr (y p)))
      rw [norm_mul, integerEmbedding_eq_coe X.pl.2.1]
      exact mul_le_of_le_one_right (norm_nonneg _) ((D.ec p').2.2.2 _ _)
    exact h2
  have hG := tendsto_mul_prod_cofinite_zero (fun p => po (C.co x) p) (tendsto_polarCoeff_cofinite_zero C.toLr x) g hgt hg1
  have hR : ∀ p, HasSum (fun p' => po (C.co x) p * g p p')
      (po (C.co x) p * (C.co (y p) j n - if n = 0 then C.co (y p) 0 0 else 0)) := fun p =>
    ((C.ft (y p)).1.1 (hzA p) j n).mul_left _
  have hCc : ∀ p', HasSum (fun p => po (C.co x) p * g p p') (po (C.co (z x)) p' * C.ι (D.a p' j n)) := by
    intro p'
    have h := (hst p'.1 (-(p'.2 + 1 : ℕ))).mul_right (C.ι (D.a p' j n))
    rw [if_neg (by omega), sub_zero] at h
    refine h.congr_fun (fun p => ?_)
    simp only [hgdef, po]
    push_cast
    ring
  obtain ⟨s, hs1, hs2⟩ := fubini_exists_hasSum_rows_and_columns (fun q : PolarIndex r × PolarIndex r => po (C.co x) q.1 * g q.1 q.2) hG _ _ hR hCc
  have h4 := (hst j n).sub ((hst 0 0).mul_left (if n = 0 then (1 : ℂ_[l]) else 0))
  have e := hs1.unique (h4.congr_fun (fun p => ?_))
  · rw [e] at hs2
    convert hs2 using 1
    simp only [if_pos (rfl : (0 : ℤ) = 0)]
    split_ifs <;> ring
  · simp only [hydef]
    split_ifs <;> ring

end O6L3

section O6L4
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem coeff_pow_eq_zero_of_neg (U : Kˣ) (hU0 : ∀ j i, i < 0 → C.co U j i = 0) (m : ℕ) (j : Fin (r + 1)) (i : ℤ) (hi : i < 0) :
    C.co ((U : K) ^ m) j i = 0 := by
  induction m generalizing i with
  | zero => rw [pow_zero, laurentCoeff_one₂, if_neg (by omega)]
  | succ m ih =>
    rw [pow_succ]
    exact co_mul_neg C.toLr j (fun i' hi' => ih i' hi') (fun i' hi' => hU0 j i' hi') i hi

theorem substitution_mem_B (z : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (hU0 : ∀ j i, i < 0 → C.co U j i = 0)
    (hf : ∀ x j m, HasSum (fun n : ℤ => C.co x (π j) n * C.co ((U ^ n : Kˣ) : K) j m) (C.co (z x) j m))
    (x : K) (hx : x ∈ C.B) : z x ∈ C.B := by
  rw [(C.ft _).2.1] at hx ⊢
  have hneg : ∀ j m, m < 0 → C.co x j m = 0 := by
    intro j m hm
    have := congrFun hx (j, (-m - 1).toNat)
    simp only [po, Pi.zero_apply] at this
    rwa [show -(((-m - 1).toNat : ℕ) + 1 : ℤ) = m by omega] at this
  funext p
  simp only [po, Pi.zero_apply]
  refine (hf x p.1 _).unique (hasSum_zero.congr_fun (fun n => ?_))
  by_cases hn : n < 0
  · rw [hneg _ n hn, zero_mul]
  · obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
    rw [coe_units_zpow_natCast, coeff_pow_eq_zero_of_neg U hU0 n' p.1 _ (by omega), mul_zero]

end O6L4

theorem O6c_of : O6c := by
  intro l r f _ k ρ R Ω κ F _ _ _ _ _ P b M τ S X s ζ hs ht hτ hz
  obtain ⟨hex, hnorm, -, -, -, ⟨π, U, hU0, hUt, hU1, hf⟩, ⟨π', U', hU0', hUt', hU1', hf'⟩⟩ := hz
  have he := preservesIntegralConstants_of_OnK_one hs ht
  obtain ⟨hs', ht'⟩ := OnK_inv_one_and_fixes_t hs ht
  have he' : PreservesIntegralConstants b M.t s.inv.σ := preservesIntegralConstants_of_OnK_one hs' ht'
  have hsym : ∀ a, ζ.symm (X.ex a) = X.ex (s.inv.σ a) := fun a => by
    show ζ.symm (X.ex a) = X.ex (s.σ.symm a)
    rw [RingEquiv.symm_apply_eq, ← hex, RingEquiv.apply_symm_apply]
  have hzA : ∀ p, ζ.toRingHom (X.ex (X.fn p)) ∈ S.C.A := fun p => by
    show ζ (X.ex (X.fn p)) ∈ S.C.A
    rw [← hex]; exact expansion_map_mem_A X s he _ (expansion_polarFunction_mem_A X p)
  have hzA' : ∀ p, ζ.symm.toRingHom (X.ex (X.fn p)) ∈ S.C.A := fun p => by
    show ζ.symm (X.ex (X.fn p)) ∈ S.C.A
    rw [hsym]; exact expansion_map_mem_A X s.inv he' _ (expansion_polarFunction_mem_A X p)
  refine ⟨fun x => ⟨(hnorm x).1, fun hx => substitution_mem_A X ζ.toRingHom (fun y => (hnorm y).1) π U hU0 (fun j => (hUt j).1) hU1 hf
      hzA x hx, fun hx => substitution_mem_B ζ.toRingHom π U hU0 hf x hx⟩,
    fun x => ⟨(hnorm x).2, fun hx => substitution_mem_A X ζ.symm.toRingHom (fun y => (hnorm y).2) π' U' hU0' (fun j => (hUt' j).1)
      hU1' hf' hzA' x hx, fun hx => substitution_mem_B ζ.symm.toRingHom π' U' hU0' hf' x hx⟩⟩

end PadicSections.G.LocalCurveModels
