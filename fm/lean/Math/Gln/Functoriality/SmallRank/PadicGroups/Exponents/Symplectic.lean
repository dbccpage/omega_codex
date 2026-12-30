import Gln.Functoriality.SmallRank.PadicGroups.Exponents.RootSums
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G2
open AdelicSymplecticBasics G1 G4
open Polynomial
theorem smooth_of {H Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup Y]
    [Module ℂ Y] {E : Representation ℂ H Y} (h : ∀ ξ, ∀ᶠ g in 𝓝 1, E g ξ = ξ) : Smooth E := fun ξ =>
  Subgroup.isOpen_of_mem_nhds
    { carrier := {g | E g ξ = ξ}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change E (a * b) ξ = ξ; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        change E a⁻¹ ξ = ξ
        conv_lhs => rw [← show E a ξ = ξ from ha, ← Module.End.mul_apply, ← map_mul]
        simp } (h ξ)
theorem scale {Y : Type} [AddCommGroup Y] [Module ℂ Y] {T : Module.End ℂ Y} {W : Submodule ℂ Y} {B : ℝ}
    {a : ℂ} (ha : a ≠ 0) {p : ℂ[X]} (h1 : ∀ x, p.eval x = 0 → ‖x‖ ≤ B) (h2 : ∀ y, aeval T p y ∈ W) :
    ∃ q : ℂ[X], (∀ x, q.eval x = 0 → ‖x‖ ≤ ‖a‖ * B) ∧ ∀ y, aeval (a • T) q y ∈ W := by
  refine ⟨p.comp (C a⁻¹ * X), fun x hx => ?_, fun y => ?_⟩
  · have := h1 (a⁻¹ * x) (by simpa using hx)
    rwa [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ha)] at this
  · rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, inv_smul_smul₀ ha]; exact h2 y
theorem sum_fundamentalWeight {n i : ℕ} (h : i ≤ n) : ∑ x, om n i x = i := by
  simp [om, Fin.card_filter_val_lt, h]
theorem abs_sum {n : ℕ} {μ μ' : Fin n → ℤ} {π : Equiv.Perm (DoubledIndex₂ n)} (h : ∀ a, wtL μ' a = wtL μ (π a)) :
    ∑ x, |μ' x| = ∑ x, |μ x| := by
  have := Equiv.sum_comp π fun a => |wtL μ a|
  simp only [← h, Fintype.sum_sum_type] at this
  simp only [wtL, Sum.elim_inl, Sum.elim_inr, abs_neg] at this
  omega
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {lam : Fin n → ℤ}
theorem prod_residueCard_rpow {ι : Type} (s : Finset ι) (f : ι → ℝ) : ∏ i ∈ s, qv v ^ f i = qv v ^ ∑ i ∈ s, f i :=
  (Real.rpow_sum_of_pos (residueCard_pos₃ v) f s).symm
theorem sqrtModulusBorel_fundamentalWeight (i : ℕ) : δBh n v (om n i) = qv v ^ (-(ModulusRootSum (om n i) 0 0 (om n i) : ℝ) / 4) := by
  rw [δBh, δinv, q_prod, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ v).le, SM_om_zero_zero_eq_sum]
  congr 1; push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable (v) in
def chi (lam : Fin n → ℤ) (s : ℤ → ℝ) (g : Sp n (Fv F v)) : ℝ :=
  ∏ c ∈ (Finset.univ.image lam).filter (0 < ·), blkAb v lam c g ^ s c
theorem chi_isCharacter (s) : IsCh (v := v) lam fun g => (chi v lam s g : ℂ) := by
  convert IsCh.prod ((Finset.univ.image lam).filter (0 < ·)) fun c _ =>
    Lev.ch (v := v) (lam := lam) (c := c) (e := fun a : {a // wtL lam a = c} => a.1)
      ⟨Subtype.val_injective, fun a => by simp⟩ (s c) using 2 with g
  rw [chi, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun c _ => Complex.ofReal_cpow (norm_nonneg _) _
theorem blk_tt (h : ∀ a, 0 ≤ lam a) {c} (hc : 0 < c) (μ) :
    blkAb v lam c (tt v μ) = qv v ^ (-∑ x, if lam x = c then μ x else 0) := by
  have := det_tt (v := v) (e := fun a : {a // wtL lam a = c} => a.1) Subtype.val_injective μ 1
  simp only [Complex.cpow_one] at this
  rw [← Finset.sum_subtype (Finset.univ.filter fun a => wtL lam a = c) (by simp) (wtL μ), Finset.sum_filter,
    Fintype.sum_sum_type, Finset.sum_eq_zero (s := Finset.univ) (f := fun x => if wtL lam (.inr x) = c then _ else 0)
      fun x _ => if_neg (by have := h x; simp only [wtL, Sum.elim_inr]; omega), add_zero] at this
  exact_mod_cast this
theorem chi_tt (h : ∀ a, 0 ≤ lam a) (s μ) :
    chi v lam s (tt v μ) = qv v ^ (-∑ x, if 0 < lam x then (μ x : ℝ) * s (lam x) else 0) := by
  rw [chi, Finset.prod_congr rfl fun c hc => by
    rw [blk_tt h (Finset.mem_filter.1 hc).2, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ v).le], prod_residueCard_rpow]
  congr 1
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp
def TwistedLeviInflation (τ : LeviSquareIntegrable v lam) (s : ℤ → ℝ) : Representation ℂ ((parabolicSp v lam).comap (MonoidHom.id _)) τ.V where
  toFun p := (chi v lam s p.1 : ℂ) • τ.π ⟨pj lam p.1, leviProjection_mem_leviSp p.2⟩
  map_one' := by
    rw [show (chi v lam s (1 : (parabolicSp v lam).comap (MonoidHom.id _)).1 : ℂ) = 1 from
      (chi_isCharacter s).2 1 (one_mem _) (one_mem _), one_smul, ← τ.π.map_one]
    congr 1; exact Subtype.ext leviProjection_one
  map_mul' a b := by
    rw [smul_mul_smul_comm, ← map_mul]
    congr 1
    · exact (chi_isCharacter s).1 _ a.2 _ b.2
    · congr 1; exact Subtype.ext (leviProjection_mul a.2 b.2)
theorem EL_eq_chi_smul_pj (τ : LeviSquareIntegrable v lam) (s p) : TwistedLeviInflation τ s p = (chi v lam s p.1 : ℂ) • τ.π ⟨pj lam p.1, leviProjection_mem_leviSp p.2⟩ := rfl
theorem smooth_EL (τ : LeviSquareIntegrable v lam) (s) : Smooth (TwistedLeviInflation τ s) := smooth_of fun ξ => by
  have c : Continuous fun p : (parabolicSp v lam).comap (MonoidHom.id _) =>
      (⟨pj lam p.1, leviProjection_mem_leviSp p.2⟩ : leviSp v lam) :=
    (continuousOn_leviProjection.comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _
  filter_upwards [((τ.smooth ξ).preimage c).mem_nhds (by simp [leviProjection_one]; exact congrArg (· ξ) τ.π.map_one),
    (isOpen_Kv.preimage continuous_subtype_val).mem_nhds (one_mem (Kv n v))] with p h1 h2
  rw [EL_eq_chi_smul_pj, show (chi v lam s p.1 : ℂ) = 1 from (chi_isCharacter s).2 _ p.2 h2, one_smul]; exact h1
def sx (lam : Fin n → ℤ) (r : ℤ → ℝ) (c : ℤ) : ℝ := r c +
  ((Finset.univ.filter fun a => lam a < c).card : ℝ) + (((Finset.univ.filter fun a => lam a = c).card : ℝ) + 1) / 2
theorem mem_cind_EL_of_mem_IndL {τ : LeviSquareIntegrable v lam} {r f} (h : f ∈ NormalizedParabolicInduction v τ r) : f ∈ compactInductionSubmodule₂ _ (TwistedLeviInflation τ (sx lam r)) Set.univ := by
  refine ⟨h.1, fun p g => ?_, ⟨_, isCompact_integralSp, fun g _ => ?_⟩, fun _ _ => trivial⟩
  · have := h.2 ⟨pj lam p.1, leviProjection_mem_leviSp p.2⟩ _ (pj_inv_mul_mem_uSp p.2) g
    simp only [mul_inv_cancel_left] at this
    rw [this, EL_eq_chi_smul_pj, LinearMap.smul_apply]
    congr 1
    have e := (chi_isCharacter (v := v) (sx lam r)).1 _ (pj_mem_parabolicSp p.2) _ (uSp_le _ (pj_inv_mul_mem_uSp p.2))
    simp only [mul_inv_cancel_left, (chi_isCharacter (v := v) (sx lam r)).u (uSp_le _ (pj_inv_mul_mem_uSp p.2))
      (pj_inv_mul_mem_uSp p.2), mul_one] at e
    exact e.symm
  · obtain ⟨p, hp, k, hk, e⟩ := iwasawa_decomposition_parabolicSp₂ lam g
    exact ⟨p, hp, k, hk, e.symm⟩
theorem exponentsSp_of_subInduced (h5 : PrimitiveLocalInputs v n) (hm : StMod n v) {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {θ}
    (h : SubInd v 𝒲 θ) : JacquetExponentBoundSp 𝒲 θ := by
  obtain ⟨lam, τ, r, A, T, -, h0, hr, hA, iA, rfl, hT⟩ := h
  intro i c _ hi hc
  rw [show unipotentRadicalSp (maximalParabolicWeight n i) (Fv F v) = localUnipotentRadicalSp v (om n i) by
    congr 1; funext a; rcases a with a | a <;> simp only [maximalParabolicWeight, wtL, om, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> rfl] at hc
  obtain ⟨p, hp, hp'⟩ := core (G := Sp n (Fv F v)) h5.1 h5.2.1 hm (φ := MonoidHom.id _) .id (ν := 0) (lam := lam)
    (μ := om n i) (fun g => ⟨fun _ => ⟨g, rfl⟩, fun _ => lev_zero g⟩) (by simp) (t := tt v (om n i)) rfl
    (TwistedLeviInflation τ (sx lam r)) (smooth_EL τ _) (fun x => ‖x‖ ≤ δBh n v (om n i) * qv v ^ (i * θ))
    (fun π μ t _ hπ ht => by
      have ht : t.1 = tt v μ := ht
      have := locallyCompactSpace_closed_subgroup (leviSp_closed (v := v) lam)
      obtain ⟨c, mc, ec⟩ := mod_G hm (φ := (leviSp v lam).subtype) (leviSp_closed lam).isClosedEmbedding_subtypeVal
        (ν := lam) (fun g => ⟨fun h => ⟨⟨g, h⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ x.2⟩) (μ := μ) (t := ⟨_, tt_lev μ⟩) rfl 0
      rw [inf_eq_left.2 fun x _ => par_zero _] at mc
      obtain ⟨p, -, a, b⟩ := h5.2.2.2.1 lam μ τ _ c rfl mc
      obtain ⟨q, a', b'⟩ := scale ((chi_isCharacter (sx lam r)).ne t.2) (fun x hx => (a x hx).2) b
      refine ⟨q, fun x hx => ?_, fun y => ?_⟩
      · have q0 := residueCard_pos₃ v
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (a' x hx) (by positivity)).trans ?_
        rw [ht, chi_tt h0, Complex.norm_real, Real.norm_of_nonneg (by positivity), ec, Real.sqrt_eq_rpow,
          ← Real.rpow_mul q0.le, sqrtModulusBorel_fundamentalWeight, ← Real.rpow_add q0, ← Real.rpow_add q0, ← Real.rpow_add q0]
        refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le ?_
        have e : (i : ℝ) = ∑ x, |(μ x : ℝ)| := by
          have := abs_sum hπ
          rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (a := om n i x) (by unfold om; positivity),
            sum_fundamentalWeight hi] at this
          exact_mod_cast this.symm
        have k : (ModulusRootSum lam 0 0 μ : ℝ) / 4 - ∑ x, (if 0 < lam x then (μ x : ℝ) * sx lam r (lam x) else 0) ≤
            i * θ := by
          rw [e, SM_zero_zero_eq_sum_card h0]; push_cast
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun x _ => ?_
          have b1 := mul_le_mul_of_nonneg_left (hr (lam x)) (abs_nonneg (μ x : ℝ))
          split_ifs
          · rw [← abs_mul] at b1
            have := neg_abs_le ((μ x : ℝ) * r (lam x))
            unfold sx; linarith
          · simpa using le_trans (by positivity) b1
        linarith
      · rw [EL_eq_chi_smul_pj, show (⟨pj lam t.1, leviProjection_mem_leviSp t.2⟩ : leviSp v lam) = ⟨_, tt_lev μ⟩ from
          Subtype.ext (by simp only [ht]; exact pj_eq_self_of_mem_leviSp (tt_lev _))]
        refine Submodule.span_mono ?_ (b' y)
        rintro _ ⟨u, hu, y', rfl⟩
        refine ⟨⟨u.1, leviSp_le _ u.2⟩, y', hu, ?_⟩
        rw [EL_eq_chi_smul_pj, show (chi v lam (sx lam r) u.1 : ℂ) = 1 from (chi_isCharacter _).u (leviSp_le _ u.2) hu, one_smul]
        simp only [pj_eq_self_of_mem_leviSp u.2])
  refine hp c (jacEig_root (p := p) ?_ (fun u => u_conj (tt_par _)) ?_ hc)
  · rintro g _ ⟨f, hf, rfl⟩
    exact ⟨_, iA g f hf, hT g f hf⟩
  · rintro _ ⟨f, hf, rfl⟩
    have k := mem_JU_submodule_of_mem_of_smooth (fun h hh => hh.1) (exh (φ := MonoidHom.id _) .id _)
      (aeval_mem (T := rtL _) (iA _) p f hf) (hA (aeval_mem (T := rtL _) (iA _) p f hf)).1
      (hp' f (mem_cind_EL_of_mem_IndL (hA hf)))
    have e := aeval_inter (T ∘ₗ A.subtype) (T := iA.rep (tt v (om n i))) (T' := rtL (tt v (om n i)))
      (fun x => (hT _ _ x.2).symm) p ⟨f, hf⟩
    have e' := aeval_inter A.subtype (T := iA.rep (tt v (om n i))) (T' := rtL (tt v (om n i)))
      (fun x => rfl) p ⟨f, hf⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← e'] at e
    refine e ▸ Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_) (Submodule.mem_map_of_mem k)
    rintro _ ⟨u, hu, h, hh, rfl⟩
    exact Submodule.subset_span ⟨u, hu, _, ⟨h, hh, rfl⟩, by rw [map_sub, hT u h hh]⟩
end SymplecticTransfer.G2
