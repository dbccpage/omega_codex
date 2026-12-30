import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.LogEulerProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ChevalleyCongruenceDensity
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.EulerProductLogSums
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem hm (μ : Hecke k) {v : AutomorphicTensorProduct.Pl k} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (μ.loc v)) :
    HeckeM (μ.cusp.loc v) (fun _ => (μ.loc v (SymplecticTransfer.unif v) : ℂ)) :=
  ((LocalCoefficients.BaseChangeRankOne.one_loc μ v).hecke (Hecke.loc_cont μ v) _).2 ⟨u, rfl⟩
theorem eulerFactor_fin_one (a x : ℂ) : RankinSelbergTheory.eul (fun _ : Fin 1 => a) (fun _ : Fin 1 => 1) x = 1 - a * x := by simp [RankinSelbergTheory.eul]
theorem bdd_of {g : ℝ → ℂ} (hg : ContinuousAt g 1) : ∀ᶠ s : ℝ in 𝓝[>] 1, ‖g s‖ ≤ ‖g 1‖ + 1 :=
  ((hg.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
theorem dens_triv (I : AutomorphicTensorProduct.In) : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
    |∑' v : AutomorphicTensorProduct.Pl k, SymplecticTransfer.qv v ^ (-s) - Real.log (s - 1)⁻¹| ≤ C := by
  obtain ⟨f, L, df, -, hL, nz, hf⟩ := (I.part k 1 1 (Hecke.one k).cusp (Hecke.one k).cusp ∅ (fun _ _ => 1) (fun _ _ => 1)
    one_pos one_pos one_unit one_unit (fun v _ => one_hecke I.glob v) (fun v _ => one_hecke I.glob v)).2 0
    ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero, Hecke.one_dual]⟩
  obtain ⟨C, hC⟩ := abs_tsum_re_sub_log_norm_eulerProduct_le (∅ : Finset (RankinSelbergTheory.Pl k)) (fun _ => 1) (by simp)
  have nf : f 1 ≠ 0 := nz 1 (by simp)
  have cf : ContinuousAt (fun s : ℝ => f s) 1 := by
    have : ContinuousAt f ((1 : ℝ) : ℂ) := df.continuous.continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => (s : ℂ)) this Complex.continuous_ofReal.continuousAt
  have tf : Tendsto (fun s : ℝ => Real.log ‖f s‖) (𝓝[>] 1) (𝓝 (Real.log ‖f 1‖)) := by
    have a := (cf.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
    simp only [Complex.ofReal_one] at a
    exact (Real.continuousAt_log (norm_ne_zero_iff.2 nf)).tendsto.comp a
  refine ⟨C + |Real.log ‖f 1‖| + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 tf.abs).2 (|Real.log ‖f 1‖| + 1) (lt_add_one _)] with s h b
  have h : 1 < s := h
  have p := hL (s : ℂ) (by simpa using h)
  simp only [eulerFactor_fin_one] at p
  have c := hC s h (L s) p
  simp only [Complex.one_re, one_mul] at c
  have e := hf (s : ℂ) (by simpa using h)
  have fs := nz (s : ℂ) (by simpa using h.le)
  have s0 : 0 < s - 1 := sub_pos.2 h
  have Ls : L s ≠ 0 := fun z => fs (by rw [e, z, mul_zero])
  have l : Real.log ‖f s‖ = Real.log (s - 1) + Real.log ‖L s‖ := by
    rw [e, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (by
      intro z; exact fs (by rw [e, z, zero_mul]))) (norm_ne_zero_iff.2 Ls)]
    congr 2
    rw [show (s : ℂ) - 1 - (0 : ℝ) * Complex.I = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg s0.le]
  rw [Real.log_inv]
  rw [abs_le] at c ⊢
  have b' := abs_lt.1 b
  have := le_abs_self (Real.log ‖f 1‖)
  constructor <;> linarith [c.1, c.2, b'.1, b'.2]
theorem tsum_re_eventually_le_of_nontrivial_char (I : AutomorphicTensorProduct.In) (μ : Hecke k) (um : μ.cusp.Unitary) (hμ : μ ≠ Hecke.one k) (t : AutomorphicTensorProduct.Pl k → ℂ)
    (ht : ∀ v, ‖t v‖ ≤ 1) (S : Finset (AutomorphicTensorProduct.Pl k)) (e : ∀ v ∉ S, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (μ.loc v) ∧ t v = μ.loc v (SymplecticTransfer.unif v)) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v, (t v).re * SymplecticTransfer.qv v ^ (-s) ≤ C := by
  have s1 : RankinSelbergTheory.Sat μ.cusp S (fun v _ => t v) := fun v hv => by
    have := hm μ (e v hv).1
    rwa [← (e v hv).2] at this
  have P := I.part k 1 1 μ.cusp (Hecke.one k).cusp S _ (fun _ _ => 1) one_pos one_pos um one_unit s1
    (fun v _ => one_hecke I.glob v)
  have : ∃ L : ℂ → ℂ, RankinSelbergTheory.IsPartialRankinSelbergL S (fun v (_ : Fin 1) => t v) (fun _ (_ : Fin 1) => 1) L ∧
      ∃ M : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ‖L s‖ ≤ M := by
    by_cases d : ∀ τ, ¬ RankinSelbergTheory.Du μ.cusp (Hecke.one k).cusp τ
    · obtain ⟨L, dL, -, hL, -⟩ := P.1 d
      refine ⟨L, hL, _, bdd_of (g := fun s : ℝ => L s) ?_⟩
      exact ContinuousAt.comp (f := fun s : ℝ => (s : ℂ)) dL.continuous.continuousAt
        Complex.continuous_ofReal.continuousAt
    · push Not at d
      obtain ⟨τ, hd⟩ := d
      have τ0 : τ ≠ 0 := by
        rintro rfl
        obtain ⟨h, e⟩ := hd
        have e' : (Hecke.one k).cusp.twAbs (((0 : ℝ) : ℂ) * Complex.I) = μ.cusp.dual := e
        rw [Complex.ofReal_zero, zero_mul, AutomorphicRepresentationsGL.twAbs_zero] at e'
        have := congrArg Cusp.dual e'
        rw [Hecke.one_dual, Cusp.dual_dual] at this
        exact hμ (Hecke.cusp_inj this.symm)
      obtain ⟨f, L, df, -, hL, -, hf⟩ := P.2 τ hd
      have dn : ((1 : ℝ) : ℂ) - 1 - τ * Complex.I ≠ 0 := by
        simp [τ0]
      have cg : ContinuousAt (fun s : ℝ => f s / ((s : ℂ) - 1 - τ * Complex.I)) 1 := by
        refine ContinuousAt.div ?_ (by fun_prop) dn
        exact ContinuousAt.comp (f := fun s : ℝ => (s : ℂ)) df.continuous.continuousAt
          Complex.continuous_ofReal.continuousAt
      refine ⟨L, hL, ‖f ((1 : ℝ) : ℂ) / (((1 : ℝ) : ℂ) - 1 - τ * Complex.I)‖ + 1, ?_⟩
      filter_upwards [bdd_of cg, self_mem_nhdsWithin] with s b h
      have h : 1 < s := h
      have n : (s : ℂ) - 1 - τ * Complex.I ≠ 0 := fun z => by
        have := congrArg Complex.re z
        simp at this
        linarith
      rwa [hf (s : ℂ) (by simpa using h), mul_div_cancel_left₀ _ n] at b
  obtain ⟨L, hL, M, hM⟩ := this
  obtain ⟨C, hC⟩ := abs_tsum_re_sub_log_norm_eulerProduct_le (S : Finset (RankinSelbergTheory.Pl k)) t ht
  refine ⟨C + M, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hM] with s h b
  have h : 1 < s := h
  have p := hL (s : ℂ) (by simpa using h)
  simp only [eulerFactor_fin_one] at p
  have c := abs_le.1 (hC s h (L s) p)
  have := Real.log_le_self (norm_nonneg (L s))
  linarith [c.2]
theorem exTheta (k : Fld) [NumberField k] {l : ℕ} (hl : l.Prime) : ∃ θ : Hecke k, (∀ a, θ.χ a ^ l = 1) ∧ (∀ x, θ.χ (x, 1) = 1) ∧
    ∀ j : ℕ, 0 < j → j < l → θ.pow j ≠ Hecke.one k := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal CharactersWithLocalConditions.Zb
  let v₀ : AutomorphicTensorProduct.Pl k := (ptk k P hP).v
  have hζ := Complex.isPrimitiveRoot_exp l hl.ne_zero
  let ζ : ℂˣ := Units.mk0 _ (hζ.ne_zero hl.ne_zero)
  have hz : IsPrimitiveRoot ζ l := IsPrimitiveRoot.coe_units_iff.1 hζ
  obtain ⟨χ, h1, h2, -, h4⟩ := RankinSelbergTheory.exists_hecke_character_prescribed_root_of_unity k {v₀} v₀ ζ (hz.isOfFinOrder hl.ne_zero)
  have N0 := orderOf_pos_iff.2 h1
  set N := orderOf χ.χ with hN
  have pN : χ.χ ^ N = 1 := pow_orderOf_eq_one _
  have ld : l ∣ N := by
    have e := h4 (by simp) (SymplecticTransfer.unif v₀) (-1) (by rw [SymplecticTransfer.norm_unif, _root_.zpow_neg_one])
    have := congrArg (· (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v₀ (SymplecticTransfer.unif v₀))) pN
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, e] at this
    refine hz.dvd_of_pow_eq_one N ?_
    simpa using this
  obtain ⟨m, hm⟩ := ld
  have m0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm; omega
  have ap : ∀ (a : Hecke k) (n : ℤ) x, (a.pow n).χ x = a.χ x ^ n := fun _ _ _ => rfl
  refine ⟨χ.pow m, fun a => ?_, fun x => ?_, fun j j0 jl e => ?_⟩
  · rw [ap, zpow_natCast, ← pow_mul, mul_comm, ← hm]
    exact congrArg (· a) pN
  · rw [ap, h2]; simp
  · have : χ.χ ^ (m * j) = 1 := MonoidHom.ext fun x => by
      have := congrArg (fun c : Hecke k => c.χ x) e
      simp only [ap] at this
      rw [MonoidHom.pow_apply, pow_mul]
      simpa [Hecke.one] using this
    have d := orderOf_dvd_of_pow_eq_one (x := χ.χ) (n := m * j) this
    rw [← hN, hm, mul_comm l m] at d
    have := Nat.le_of_dvd j0 (Nat.dvd_of_mul_dvd_mul_left m0 d)
    omega
end UnitaryConverseTheorem.EulerProductLogSums
end
end
section
open NumberField Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.EulerProductLogSums
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
open UnitaryConverseTheorem.UnitaryConverseAssembly (placeResidueChar₂ residueChar_prime₂ residueChar_mem_asIdeal card_fib)
abbrev BottomField : Fld := ⊥
instance : NumberField BottomField := { to_finiteDimensional := inferInstance }
variable {k : Fld} [NumberField k]
theorem pch_eq_of_prime_mem (w : AutomorphicTensorProduct.Pl k) {p : ℕ} (hp : p.Prime) (m : (p : 𝓞 k) ∈ w.asIdeal) : placeResidueChar₂ w = p := by
  have : ((p : ℕ) : 𝓞 k ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact m
  have d := (ringChar.spec (𝓞 k ⧸ w.asIdeal) p).1 this
  exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime₂ w) hp).1 d
theorem norm_dvd (w : AutomorphicTensorProduct.Pl k) : Ideal.absNorm w.asIdeal ∣ placeResidueChar₂ w ^ Module.finrank ℚ k := by
  have le : Ideal.span {((placeResidueChar₂ w : ℕ) : 𝓞 k)} ≤ w.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 (residueChar_mem_asIdeal w)
  have d := Ideal.absNorm_dvd_absNorm_of_le le
  rw [Ideal.absNorm_span_singleton] at d
  have : Algebra.norm ℤ ((placeResidueChar₂ w : ℕ) : 𝓞 k) = (placeResidueChar₂ w : ℤ) ^ Module.finrank ℚ k := by
    rw [show ((placeResidueChar₂ w : ℕ) : 𝓞 k) = algebraMap ℤ (𝓞 k) (placeResidueChar₂ w : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
  rwa [this, Int.natAbs_pow, Int.natAbs_natCast] at d
theorem pch_und_eq {k₀ : Fld} [NumberField k₀] (h : k₀ ≤ k) (w : AutomorphicTensorProduct.Pl k) : placeResidueChar₂ (und h w) = placeResidueChar₂ w := by
  have m := residueChar_mem_asIdeal (und h w)
  rw [show (und h w).asIdeal = w.asIdeal.comap _ from below_spec _ _, Ideal.mem_comap, map_natCast] at m
  exact (pch_eq_of_prime_mem w (residueChar_prime₂ _) m).symm
theorem eq_of_pch_eq {u u' : AutomorphicTensorProduct.Pl BottomField} (e : placeResidueChar₂ u = placeResidueChar₂ u') : u = u' := by
  by_contra n
  have c := card_fib (E := BottomField) (placeResidueChar₂ u) {u, u'}
  have : ({u, u'} : Finset (AutomorphicTensorProduct.Pl BottomField)).filter (fun w => placeResidueChar₂ w = placeResidueChar₂ u) = {u, u'} :=
    Finset.filter_true_of_mem fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [rfl, e.symm]
  rw [this, Finset.card_pair n, IntermediateField.finrank_bot] at c
  omega
theorem q_bot (u : AutomorphicTensorProduct.Pl BottomField) : SymplecticTransfer.qv u = placeResidueChar₂ u := by
  have d := norm_dvd u
  rw [IntermediateField.finrank_bot, pow_one] at d
  rcases (Nat.dvd_prime (residueChar_prime₂ u)).1 d with e | e
  · exact absurd e (one_lt_absNorm u).ne'
  · simp only [SymplecticTransfer.qv]; rw [e]
theorem fd_le (w : AutomorphicTensorProduct.Pl k) : fd (bot_le : BottomField ≤ k) w ≤ Module.finrank ℚ k := by
  have d := norm_dvd w
  have e := BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ (bot_le : BottomField ≤ k) w
  have q := q_bot (und (bot_le : BottomField ≤ k) w)
  simp only [SymplecticTransfer.qv] at q
  rw [pch_und_eq] at q
  have q' : Ideal.absNorm (und (bot_le : BottomField ≤ k) w).asIdeal = placeResidueChar₂ w := by exact_mod_cast q
  rw [e, q'] at d
  exact (Nat.pow_dvd_pow_iff_le_right (residueChar_prime₂ w).one_lt).1 d
theorem card_fibre_und_le_finrank (u : AutomorphicTensorProduct.Pl BottomField) (T : Finset (AutomorphicTensorProduct.Pl k)) (hT : ∀ a ∈ T, und (bot_le : BottomField ≤ k) a = u) :
    T.card ≤ Module.finrank ℚ k := by
  refine le_trans (le_of_eq ?_) (card_fib (E := k) (placeResidueChar₂ u) T)
  congr 1
  exact (Finset.filter_true_of_mem fun w hw => by rw [← hT w hw, pch_und_eq]).symm
section CM
variable [IsCMField k]
theorem pch_cP_eq (w : AutomorphicTensorProduct.Pl k) : placeResidueChar₂ (UnitaryLift.cP w) = placeResidueChar₂ w := by
  refine pch_eq_of_prime_mem _ (residueChar_prime₂ w) ?_
  have h1 : w.valuation k (algebraMap (𝓞 k) k (placeResidueChar₂ w : 𝓞 k)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 (residueChar_mem_asIdeal w)
  have e := AutomorphyLiftingStatement.val_cPl w (algebraMap (𝓞 k) k (placeResidueChar₂ w : 𝓞 k))
  have c : IsCMField.complexConj k (algebraMap (𝓞 k) k (placeResidueChar₂ w : 𝓞 k)) = algebraMap (𝓞 k) k (placeResidueChar₂ w : 𝓞 k) := by
    simp [map_natCast]
  rw [c] at e
  have h2 : (AutomorphyLiftingStatement.conjPlace k w).valuation k (algebraMap (𝓞 k) k (placeResidueChar₂ w : 𝓞 k)) < 1 := e.symm.trans_lt h1
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).1 h2
theorem und_bot_cP_eq (w : AutomorphicTensorProduct.Pl k) : und (bot_le : BottomField ≤ k) (UnitaryLift.cP w) = und (bot_le : BottomField ≤ k) w :=
  eq_of_pch_eq (by rw [pch_und_eq, pch_und_eq, pch_cP_eq])
abbrev uv (v : UnitaryLift.V k) : AutomorphicTensorProduct.Pl BottomField := und (bot_le : BottomField ≤ k) (UnitaryLift.chosenPlaceAbove₂ v).1
theorem und_bot_eq_uv {v : UnitaryLift.V k} (w : UnitaryLift.Ov v) : und (bot_le : BottomField ≤ k) w.1 = uv v := by
  rcases UnitaryLift.placeOver_eq_or_eq_conj (UnitaryLift.chosenPlaceAbove₂ v) w with rfl | rfl
  · rfl
  · exact und_bot_cP_eq _
theorem card_le_finrank_of_same_place_below (u : AutomorphicTensorProduct.Pl BottomField) (T : Finset (UnitaryLift.V k)) (hT : ∀ a ∈ T, uv a = u) : T.card ≤ Module.finrank ℚ k := by
  rw [← Finset.card_image_of_injective T UnitaryLift.chosenPlaceAbove_injective₂]
  refine card_fibre_und_le_finrank u _ fun a ha => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  exact hT b hb
theorem residueCard_bottom_le_fixedResidueCard (hU : UnitaryLift.Unr k) (v : UnitaryLift.V k) : SymplecticTransfer.qv (uv v) ≤ UnitaryConverseTheorem.N.qF v := by
  rw [q_bot, pch_und_eq, UnitaryConverseTheorem.N.qF]
  split_ifs with h
  · exact UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_le_qv _
  · refine Real.le_sqrt_of_sq_le ?_
    exact UnitaryConverseTheorem.UnitaryConverseAssembly.sq_residueChar_le_residueCard_of_conj_fixed hU _ ((UnitaryLift.not_split_iff _).1 h)
theorem two_le_fixedResidueCard (hU : UnitaryLift.Unr k) (v : UnitaryLift.V k) : 2 ≤ UnitaryConverseTheorem.N.qF v := (SymplecticTransfer.two_le_residueCard₃ _).trans (residueCard_bottom_le_fixedResidueCard hU v)
theorem fixedResidueCard_rpow_neg_le (hU : UnitaryLift.Unr k) (v : UnitaryLift.V k) {s : ℝ} (hs : 0 ≤ s) : UnitaryConverseTheorem.N.qF v ^ (-s) ≤ SymplecticTransfer.qv (uv v) ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos (SymplecticTransfer.residueCard_pos₃ _) (residueCard_bottom_le_fixedResidueCard hU v) (by linarith)
theorem qF_rpow_pos (hU : UnitaryLift.Unr k) (v : UnitaryLift.V k) (s : ℝ) : 0 < UnitaryConverseTheorem.N.qF v ^ s :=
  Real.rpow_pos_of_pos (by linarith [two_le_fixedResidueCard hU v]) _
theorem tsum_comp_placeBelow_le_finrank_mul {F : AutomorphicTensorProduct.Pl BottomField → ℝ} (F0 : ∀ b, 0 ≤ F b) (hF : Summable F) : Summable (fun v : UnitaryLift.V k => F (uv v)) ∧
    ∑' v : UnitaryLift.V k, F (uv v) ≤ Module.finrank ℚ k * ∑' b, F b :=
  fib uv _ card_le_finrank_of_same_place_below F0 hF
theorem tsum_fixedResidueCard_rpow_le (hU : UnitaryLift.Unr k) {s : ℝ} (hs : 1 < s) : Summable (fun v : UnitaryLift.V k => UnitaryConverseTheorem.N.qF v ^ (-s)) ∧
    ∑' v : UnitaryLift.V k, UnitaryConverseTheorem.N.qF v ^ (-s) ≤ Module.finrank ℚ k * ∑' u : AutomorphicTensorProduct.Pl BottomField, SymplecticTransfer.qv u ^ (-s) := by
  obtain ⟨a, b⟩ := tsum_comp_placeBelow_le_finrank_mul (k := k) (fun u : AutomorphicTensorProduct.Pl BottomField => (rp_pos u (-s)).le) (sum_q hs)
  have l := fun v => fixedResidueCard_rpow_neg_le hU v (s := s) (by linarith)
  have c := a.of_nonneg_of_le (fun v => (qF_rpow_pos hU v _).le) l
  exact ⟨c, (c.tsum_le_tsum l a).trans b⟩
end CM
end UnitaryConverseTheorem.EulerProductLogSums
end
end
section
open NumberField Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.EulerProductLogSums
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
theorem char_comp_norm_uniformizer {k₀ k : Fld} [NumberField k₀] [NumberField k] {h : k₀ ≤ k} {v : AutomorphicTensorProduct.Pl k₀} {w : AutomorphicTensorProduct.Pl k} (hw : und h w = v)
    (χ : Chr (ptV k₀ v)) (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := v) χ) : cN h w χ (SymplecticTransfer.unif w) = χ (SymplecticTransfer.unif v) ^ fd h w := by
  subst hw
  have := (LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (pointUnder_le h w) (c := χ) u).2
  rw [← inertiaDegree_eq_residueDegree h w]
  exact this
def tt (θ : Hecke BottomField) (u : AutomorphicTensorProduct.Pl BottomField) : ℂ := (lch θ u (SymplecticTransfer.unif u) : ℂˣ)
theorem localChar_pow_eq_one {k : Fld} [NumberField k] {θ : Hecke k} {l : ℕ} (h1 : ∀ a, θ.χ a ^ l = 1) (u : AutomorphicTensorProduct.Pl k) (b) : lch θ u b ^ l = 1 := by
  rw [localCharacter_apply]; exact h1 _
theorem tt_pow {θ : Hecke BottomField} {l : ℕ} (h1 : ∀ a, θ.χ a ^ l = 1) (u : AutomorphicTensorProduct.Pl BottomField) : tt θ u ^ l = 1 :=
  (Units.val_pow_eq_pow_val _ _).symm.trans ((congrArg Units.val (localChar_pow_eq_one h1 u (SymplecticTransfer.unif u))).trans Units.val_one)
theorem dens_t (I : AutomorphicTensorProduct.In) {θ : Hecke BottomField} {l : ℕ} (hl : l.Prime) (h1 : ∀ a, θ.χ a ^ l = 1)
    (h3 : ∀ j : ℕ, 0 < j → j < l → θ.pow j ≠ Hecke.one BottomField) :
    ∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' u : {u : AutomorphicTensorProduct.Pl BottomField // tt θ u = 1}, SymplecticTransfer.qv u.1 ^ (-s) ≤ (l : ℝ)⁻¹ * Real.log (s - 1)⁻¹ + C := by
  have fin := Filter.eventually_cofinite.1 (LocalCoefficients.BaseChangeRankOne.unr_ae θ)
  refine RankinSelbergTheory.dens_of (ι := AutomorphicTensorProduct.Pl BottomField) (q := fun u => SymplecticTransfer.qv u) (z := tt θ) hl.pos q_pos (tt_pow h1) (fun s h => sum_q h) fun j => ?_
  rcases j.eq_zero_or_pos with rfl | j0
  · obtain ⟨C, hC⟩ := dens_triv (k := BottomField) I
    refine ⟨C, fun _ => hC.mono fun s h => ?_⟩
    have := (abs_le.1 h).2
    simp only [pow_zero, Complex.one_re, one_mul, ↓reduceIte]
    linarith
  by_cases jl : j < l
  · have nz : ∀ u, ‖tt θ u‖ = 1 := fun u => Complex.norm_eq_one_of_pow_eq_one (tt_pow h1 u) hl.ne_zero
    have hp : ∀ x, (θ.pow j).χ x ^ l = 1 := fun x => by
      show (θ.χ x ^ (j : ℤ)) ^ l = 1
      rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul, h1, one_pow]
    obtain ⟨C, hC⟩ := tsum_re_eventually_le_of_nontrivial_char I (θ.pow j) ((Hecke.unitary_iff _).2 fun x => Complex.norm_eq_one_of_pow_eq_one
      ((Units.val_pow_eq_pow_val _ _).symm.trans ((congrArg Units.val (hp x)).trans Units.val_one)) hl.ne_zero) (h3 j j0 jl) (fun u => tt θ u ^ j)
      (fun u => by rw [norm_pow, nz, one_pow]) fin.toFinset fun v hv => by
        have u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (θ.loc v) := by simpa using hv
        have e : (θ.pow j).loc v = θ.loc v ^ j := localCharacter_npow θ j v
        refine ⟨fun x hx => ?_, ?_⟩
        · rw [e, MonoidHom.pow_apply, u x hx, one_pow]
        · rw [e, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]; rfl
    exact ⟨C, fun _ => hC.mono fun s h => by simpa [if_neg j0.ne'] using h⟩
  · exact ⟨0, fun h => (jl h).elim⟩
variable {k : Fld} [NumberField k]
variable (k) in
def xi (θ : Hecke BottomField) : Hecke k := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (bot_le : BottomField ≤ k) θ
theorem xi_pow {θ : Hecke BottomField} {l : ℕ} (h1 : ∀ a, θ.χ a ^ l = 1) (a) : (xi k θ).χ a ^ l = 1 := h1 _
theorem xi_inf {θ : Hecke BottomField} (h2 : ∀ x, θ.χ (x, 1) = 1) (x) : (xi k θ).χ (x, 1) = 1 := by
  let _ := (incl (bot_le : BottomField ≤ k)).toAlgebra
  have e : AutomorphicRepresentationsGL.nmI BottomField ((x, 1) : AutomorphicRepresentationsGL.IdeleGroup₃ k) = ((AutomorphicRepresentationsGL.nmI BottomField ((x, 1) : AutomorphicRepresentationsGL.IdeleGroup₃ k)).1, 1) :=
    Prod.ext rfl (by rw [AutomorphicRepresentationsGL.relativeIdeleNorm_finite]; simp)
  show θ.χ (AutomorphicRepresentationsGL.nmI BottomField ((x, 1) : AutomorphicRepresentationsGL.IdeleGroup₃ k)) = 1
  rw [e]; exact h2 _
theorem xi_fin {θ : Hecke BottomField} {l : ℕ} (hl : 0 < l) (h1 : ∀ a, θ.χ a ^ l = 1) (h2 : ∀ x, θ.χ (x, 1) = 1) (r : ℕ) :
    AutomorphicTensorProduct.Fin0 ((xi k θ).pow r) := by
  have ap : ∀ x, ((xi k θ).pow r).χ x = (xi k θ).χ x ^ (r : ℤ) := fun _ => rfl
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨l, hl, MonoidHom.ext fun x => ?_⟩, fun x => ?_⟩
  · show ((xi k θ).pow r).χ x ^ l = 1
    rw [ap, zpow_natCast, ← pow_mul, mul_comm, pow_mul, xi_pow h1, one_pow]
  · rw [ap, xi_inf h2]; simp
section CM
variable [IsCMField k]
def PP (θ : Hecke BottomField) (v : UnitaryLift.V k) : ℂ := ∏ w : UnitaryLift.Ov v, (lch (xi k θ) w.1 (SymplecticTransfer.unif w.1) : ℂˣ)
def ResidueDegreeSum (v : UnitaryLift.V k) : ℕ := ∑ w : UnitaryLift.Ov v, fd (bot_le : BottomField ≤ k) w.1
theorem FF_place_pos (v : UnitaryLift.V k) : 0 < ResidueDegreeSum v := Finset.sum_pos (fun w _ => fd_pos _ _) Finset.univ_nonempty
theorem FF_le_two_mul_finrank (v : UnitaryLift.V k) : ResidueDegreeSum v ≤ 2 * Module.finrank ℚ k := by
  have c : Fintype.card (UnitaryLift.Ov v) ≤ 2 := by
    obtain ⟨u, hu⟩ := v.2
    rw [Fintype.card_coe, hu]; exact Finset.card_le_two
  refine (Finset.sum_le_card_nsmul _ _ (Module.finrank ℚ k) fun w _ => fd_le w.1).trans ?_
  rw [Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ c
theorem uniformizerValueProduct_pow_eq_one {θ : Hecke BottomField} {l : ℕ} (h1 : ∀ a, θ.χ a ^ l = 1) (v : UnitaryLift.V k) : PP θ v ^ l = 1 := by
  rw [PP, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun w _ => ?_
  exact (Units.val_pow_eq_pow_val _ _).symm.trans ((congrArg Units.val (localChar_pow_eq_one (xi_pow h1) w.1 (SymplecticTransfer.unif w.1))).trans Units.val_one)
theorem unramified_baseChange_localChar {θ : Hecke BottomField} {v : UnitaryLift.V k} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (θ.loc (uv v))) (w : UnitaryLift.Ov v) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (lch (xi k θ) w.1) := by
  rw [xi, localCharacter_nmH_eq_characterCompNorm (und_bot_eq_uv w) θ]
  exact characterCompNorm_of_unramified (und_bot_eq_uv w) u
theorem uniformizerValueProduct_eq_pow {θ : Hecke BottomField} {v : UnitaryLift.V k} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (θ.loc (uv v))) : PP θ v = tt θ (uv v) ^ ResidueDegreeSum v := by
  rw [PP, ResidueDegreeSum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : lch (xi k θ) w.1 = cN _ w.1 (lch θ (uv v)) := localCharacter_nmH_eq_characterCompNorm (und_bot_eq_uv w) θ
  have e2 := char_comp_norm_uniformizer (und_bot_eq_uv w) (lch θ (uv v)) u
  have e3 : lch (xi k θ) w.1 (SymplecticTransfer.unif w.1) = lch θ (uv v) (SymplecticTransfer.unif (uv v)) ^ fd _ w.1 := (DFunLike.congr_fun e _).trans e2
  exact (congrArg Units.val e3).trans (Units.val_pow_eq_pow_val _ _)
theorem t_of_P {θ : Hecke BottomField} {l : ℕ} (hl : l.Prime) (h1 : ∀ a, θ.χ a ^ l = 1) (dl : 2 * Module.finrank ℚ k < l)
    {v : UnitaryLift.V k} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (θ.loc (uv v))) (e : PP θ v = 1) : tt θ (uv v) = 1 := by
  rw [uniformizerValueProduct_eq_pow u] at e
  have co : Nat.Coprime (ResidueDegreeSum v) l := ((Nat.Prime.coprime_iff_not_dvd hl).2 fun d =>
    absurd (Nat.le_of_dvd (FF_place_pos v) d) (by have := FF_le_two_mul_finrank v; omega)).symm
  have := pow_gcd_eq_one.2 ⟨e, tt_pow h1 (uv v)⟩
  rwa [co.gcd_eq_one, pow_one] at this
def sqrtValueProduct (θ : Hecke BottomField) (l : ℕ) (v : UnitaryLift.V k) : ℂ := PP θ v ^ ((l + 1) / 2)
theorem sqrtValueProduct_pow_eq_one {θ : Hecke BottomField} {l : ℕ} (h1 : ∀ a, θ.χ a ^ l = 1) (v : UnitaryLift.V k) : sqrtValueProduct θ l v ^ l = 1 := by
  rw [sqrtValueProduct, ← pow_mul, mul_comm, pow_mul, uniformizerValueProduct_pow_eq_one h1, one_pow]
theorem uniformizerValueProduct_eq_sq {θ : Hecke BottomField} {l : ℕ} (ho : Odd l) (h1 : ∀ a, θ.χ a ^ l = 1) (v : UnitaryLift.V k) : PP θ v = sqrtValueProduct θ l v ^ 2 := by
  obtain ⟨m, rfl⟩ := ho
  rw [sqrtValueProduct, ← pow_mul, show (2 * m + 1 + 1) / 2 * 2 = (2 * m + 1) + 1 by omega, pow_succ, uniformizerValueProduct_pow_eq_one h1, one_mul]
end CM
end UnitaryConverseTheorem.EulerProductLogSums
end
end
section
open NumberField Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.EulerProductLogSums
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
theorem hs_ind {α : Type} (S : Finset α) : HasSum (fun v => if v ∈ S then (1 : ℝ) else 0) (S.card : ℝ) := by
  have h0 : HasSum (fun v => if v ∈ S then (1 : ℝ) else 0) (∑ v ∈ S, if v ∈ S then (1 : ℝ) else 0) :=
    hasSum_sum_of_ne_finset_zero fun v h => if_neg h
  have e0 : (∑ v ∈ S, if v ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [Finset.sum_congr rfl fun v hv => if_pos hv]; simp
  rwa [e0] at h0
theorem rpow_neg_le_one_of_one_le {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) : q ^ (-s) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
variable {k : Fld} [NumberField k] [IsCMField k]
theorem sum_z (hU : UnitaryLift.Unr k) {θ : Hecke BottomField} {l : ℕ} (hl : l.Prime) (ho : Odd l) (h1 : ∀ a, θ.χ a ^ l = 1)
    (dl : 2 * Module.finrank ℚ k < l) (B : Finset (UnitaryLift.V k)) (hB : ∀ v ∉ B, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (θ.loc (uv v))) {s : ℝ} (hs : 1 < s) :
    ∑' v : {v : UnitaryLift.V k // sqrtValueProduct θ l v = 1}, UnitaryConverseTheorem.N.qF v.1 ^ (-s) ≤
      Module.finrank ℚ k * ∑' u : {u : AutomorphicTensorProduct.Pl BottomField // tt θ u = 1}, SymplecticTransfer.qv u.1 ^ (-s) + B.card := by
  set G : AutomorphicTensorProduct.Pl BottomField → ℝ := Set.indicator {u | tt θ u = 1} fun u => SymplecticTransfer.qv u ^ (-s) with hG
  have sG : Summable G := (sum_q hs).indicator _
  have G0 : ∀ b, 0 ≤ G b := fun b => Set.indicator_nonneg (fun u _ => (rp_pos u _).le) b
  obtain ⟨a, b⟩ := tsum_comp_placeBelow_le_finrank_mul (k := k) G0 sG
  set f : UnitaryLift.V k → ℝ := Set.indicator {v | sqrtValueProduct θ l v = 1} fun v => UnitaryConverseTheorem.N.qF v ^ (-s) with hf
  have sf : Summable f := (tsum_fixedResidueCard_rpow_le hU hs).1.indicator _
  rw [show ∑' v : {v : UnitaryLift.V k // sqrtValueProduct θ l v = 1}, UnitaryConverseTheorem.N.qF v.1 ^ (-s) = ∑' v, f v from
      tsum_subtype {v | sqrtValueProduct θ l v = 1} fun v => UnitaryConverseTheorem.N.qF v ^ (-s),
    show ∑' u : {u : AutomorphicTensorProduct.Pl BottomField // tt θ u = 1}, SymplecticTransfer.qv u.1 ^ (-s) = ∑' u, G u from
      tsum_subtype {u | tt θ u = 1} fun u => SymplecticTransfer.qv u ^ (-s)]
  have le := hasSum_le (fun v => ?_) sf.hasSum (a.hasSum.add (hs_ind B))
  · linarith
  have ib : (0 : ℝ) ≤ if v ∈ B then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  by_cases z : sqrtValueProduct θ l v = 1
  · have e : f v = UnitaryConverseTheorem.N.qF v ^ (-s) := Set.indicator_of_mem (s := {v | sqrtValueProduct θ l v = 1}) z _
    rw [e]
    by_cases m : v ∈ B
    · rw [if_pos m]
      have := rpow_neg_le_one_of_one_le (q := UnitaryConverseTheorem.N.qF v) (by linarith [two_le_fixedResidueCard hU v]) (by linarith : 0 ≤ s)
      linarith [G0 (uv v)]
    · have p : PP θ v = 1 := by rw [uniformizerValueProduct_eq_sq ho h1 v, z, one_pow]
      have t := t_of_P hl h1 dl (hB v m) p
      have e' : G (uv v) = SymplecticTransfer.qv (uv v) ^ (-s) := Set.indicator_of_mem (s := {u | tt θ u = 1}) t _
      rw [e']
      linarith [fixedResidueCard_rpow_neg_le hU v (s := s) (by linarith)]
  · have e : f v = 0 := Set.indicator_of_notMem (s := {v | sqrtValueProduct θ l v = 1}) z _
    rw [e]
    linarith [G0 (uv v)]
theorem card_orb (b : UnitaryLift.V k) (T : Finset (AutomorphicTensorProduct.Pl k)) (hT : ∀ a ∈ T, UnitaryLift.orb a = b) : T.card ≤ 2 := by
  have : T ⊆ b.1 := fun a ha => UnitaryLift.mem_iff_orb.2 (hT a ha)
  refine (Finset.card_le_card this).trans ?_
  obtain ⟨u, hu⟩ := b.2
  rw [hu]; exact Finset.card_le_two
theorem sum_k (hU : UnitaryLift.Unr k) (p : UnitaryLift.V k → Prop) (E : Finset (UnitaryLift.V k)) (hE : ∀ v, UnitaryLift.Split v → ¬ p v → v ∈ E) {s : ℝ} (hs : 1 < s) :
    ∑' w : AutomorphicTensorProduct.Pl k, SymplecticTransfer.qv w ^ (-s) ≤ 2 * (∑' v : {v : UnitaryLift.V k // p v}, UnitaryConverseTheorem.N.qF v.1 ^ (-s) + E.card) +
      ∑' w : AutomorphicTensorProduct.Pl k, (UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ w : ℝ) ^ (-(2 : ℝ)) := by
  set f : UnitaryLift.V k → ℝ := Set.indicator {v | p v} fun v => UnitaryConverseTheorem.N.qF v ^ (-s) with hf
  have sf : Summable f := (tsum_fixedResidueCard_rpow_le hU hs).1.indicator _
  have f0 : ∀ v, 0 ≤ f v := fun b => Set.indicator_nonneg (fun v _ => (qF_rpow_pos hU v _).le) b
  have hG := sf.hasSum.add (hs_ind E)
  have G0 : ∀ v, 0 ≤ f v + if v ∈ E then (1 : ℝ) else 0 := fun v => by
    have := f0 v
    split_ifs <;> linarith
  obtain ⟨a, b⟩ := fib UnitaryLift.orb 2 card_orb G0 hG.summable
  have sp := UnitaryConverseTheorem.UnitaryConverseAssembly.summable_residueChar_rpow_neg (E := k) (s := 2) one_lt_two
  rw [show ∑' v : {v : UnitaryLift.V k // p v}, UnitaryConverseTheorem.N.qF v.1 ^ (-s) = ∑' v, f v from tsum_subtype {v | p v} fun v => UnitaryConverseTheorem.N.qF v ^ (-s)]
  rw [hG.tsum_eq] at b
  have le := hasSum_le (fun w => ?_) (sum_q hs).hasSum (a.hasSum.add sp.hasSum)
  · push_cast at b
    linarith
  have pp : (0 : ℝ) ≤ (UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ w : ℝ) ^ (-(2 : ℝ)) := (Real.rpow_pos_of_pos (cast_pch_pos w) _).le
  have q1 : 1 ≤ SymplecticTransfer.qv w := by linarith [SymplecticTransfer.two_le_residueCard₃ w]
  by_cases c : UnitaryLift.cP w = w
  · have sq := UnitaryConverseTheorem.UnitaryConverseAssembly.sq_residueChar_le_residueCard_of_conj_fixed hU w c
    have p0 := cast_pch_pos w
    have e1 : SymplecticTransfer.qv w ^ (-s) ≤ SymplecticTransfer.qv w ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le q1 (by linarith)
    have e2 : SymplecticTransfer.qv w ^ (-(1 : ℝ)) ≤ ((UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ w : ℝ) ^ 2) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) sq (by norm_num)
    have e3 : ((UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ w : ℝ) ^ 2) ^ (-(1 : ℝ)) = (UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ w : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul p0.le]; norm_num
    linarith [G0 (UnitaryLift.orb w)]
  · have sp' : UnitaryLift.Split (UnitaryLift.orb w) := (UnitaryLift.split_orb w).2 c
    have e : UnitaryConverseTheorem.N.qF (UnitaryLift.orb w) = SymplecticTransfer.qv w := by rw [UnitaryConverseTheorem.N.qF, if_pos sp', UnitaryLift.qE_orb_eq_qv]
    by_cases z : p (UnitaryLift.orb w)
    · have e' : f (UnitaryLift.orb w) = SymplecticTransfer.qv w ^ (-s) := by
        rw [← e]; exact Set.indicator_of_mem (s := {v | p v}) z _
      have ib : (0 : ℝ) ≤ if UnitaryLift.orb w ∈ E then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      rw [e']; linarith
    · rw [if_pos (hE _ sp' z)]
      linarith [f0 (UnitaryLift.orb w), rpow_neg_le_one_of_one_le q1 (by linarith : 0 ≤ s)]
theorem tend_log : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_id.sub continuous_const).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s (h : 1 < s) => sub_pos.2 h⟩
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)
theorem tChr : UnitaryConverseTheorem.N.CharacterExistenceImplication := by
  intro I F T k _ _ hk
  have hU : UnitaryLift.Unr k := (T k).1 hk
  set d := Module.finrank ℚ k with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  have d1' : (1 : ℝ) ≤ d := by exact_mod_cast d1
  refine ⟨d, d1', fun L0 => ?_⟩
  obtain ⟨l, hl, pl⟩ := Nat.exists_infinite_primes (L0 + 4 * d + 3)
  obtain ⟨θ, h1, h2, h3⟩ := exTheta BottomField pl
  have ho : Odd l := pl.odd_of_ne_two (by omega)
  have dl : 2 * d < l := by omega
  have fB : {v : UnitaryLift.V k | ¬ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (θ.loc (uv v))}.Finite := by
    have := eventually_placeUnder (h := (bot_le : BottomField ≤ k)) (LocalCoefficients.BaseChangeRankOne.unr_ae θ)
    exact (Filter.eventually_cofinite.1 this).preimage UnitaryLift.chosenPlaceAbove_injective₂.injOn
  let B := fB.toFinset
  have hB : ∀ v ∉ B, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (θ.loc (uv v)) := fun v hv => by simpa [B] using hv
  obtain ⟨C1, hC1⟩ := dens_t I pl h1 h3
  obtain ⟨C0, hC0⟩ := dens_triv (k := BottomField) I
  obtain ⟨C2, hC2⟩ := dens_triv (k := k) I
  have l0 : (0 : ℝ) < l := by exact_mod_cast pl.pos
  have dz : ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : {v : UnitaryLift.V k // sqrtValueProduct θ l v = 1}, UnitaryConverseTheorem.N.qF v.1 ^ (-s) ≤
      (d : ℝ) / l * Real.log (s - 1)⁻¹ + (d * C1 + B.card) := by
    filter_upwards [self_mem_nhdsWithin, hC1] with s h b
    refine (sum_z hU pl ho h1 dl B hB h).trans ?_
    have := mul_le_mul_of_nonneg_left b (by linarith : (0 : ℝ) ≤ d)
    rw [div_eq_mul_inv]
    linarith
  refine ⟨l, xi k θ, sqrtValueProduct θ l, B, pl, by omega, xi_fin pl.pos h1 h2, fun v => ⟨two_le_fixedResidueCard hU v, sqrtValueProduct_pow_eq_one h1 v⟩,
    fun v hv => ⟨fun w x hx => unramified_baseChange_localChar (hB v hv) w x hx, uniformizerValueProduct_eq_sq ho h1 v⟩, ?_, fun s hs => (tsum_fixedResidueCard_rpow_le hU hs).1, ⟨d * C0, ?_⟩,
    _, dz⟩
  · by_contra nf
    rw [Set.not_infinite] at nf
    let E := nf.toFinset
    have hE : ∀ v, UnitaryLift.Split v → ¬ (sqrtValueProduct θ l v = 1) → v ∈ E := fun v a b => nf.mem_toFinset.2 ⟨a, b⟩
    set Cp := ∑' w : AutomorphicTensorProduct.Pl k, (UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ w : ℝ) ^ (-(2 : ℝ))
    have q4 : (d : ℝ) / l ≤ 1 / 4 := by
      rw [div_le_iff₀ l0]
      have : (4 * d + 3 : ℝ) ≤ l := by exact_mod_cast (by omega : 4 * d + 3 ≤ l)
      linarith
    have s1 : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
    obtain ⟨s, ⟨⟨h, a⟩, b⟩, c, g⟩ := (((s1.and dz).and hC2).and ((tend_log.eventually_gt_atTop
      (2 * (C2 + 2 * (d * C1 + B.card + E.card) + Cp + 1))).and (tend_log.eventually_gt_atTop 0))).exists
    have u := sum_k hU (fun v => sqrtValueProduct θ l v = 1) E hE h
    have b' := abs_le.1 b
    have : (d : ℝ) / l * Real.log (s - 1)⁻¹ ≤ 1 / 4 * Real.log (s - 1)⁻¹ := mul_le_mul_of_nonneg_right q4 g.le
    linarith [b'.1]
  · filter_upwards [self_mem_nhdsWithin, hC0] with s h b
    have h : 1 < s := h
    have := mul_le_mul_of_nonneg_left (abs_le.1 b).2 (by linarith : (0 : ℝ) ≤ d)
    have e := (tsum_fixedResidueCard_rpow_le hU h).2
    nlinarith
end UnitaryConverseTheorem.EulerProductLogSums
namespace UnitaryConverseTheorem.N
theorem tChr : CharacterExistenceImplication := UnitaryConverseTheorem.EulerProductLogSums.tChr
end UnitaryConverseTheorem.N
end
end
