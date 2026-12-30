import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.HaarModulus
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology NumberField MeasureTheory
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂)
open ArtinSoluble.X.Katz
open ArtinSoluble.Z.K (idem psi)
open scoped Classical
namespace ArtinAllFieldsLemmas.ThetaDirichletSeries
variable {K : Type} [Field K] [NumberField K] {T : Set (RamanujanSelberg.Pl K)} {h : SquareMatrix₂ 1 (FiniteAdeles₈ K) → ℂ}

theorem idem_self (T : Set (RamanujanSelberg.Pl K)) : (idem T : FiniteAdeles₈ K) * idem T = idem T :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by rw [map_mul, ArtinSoluble.Z.K.Ad.ev_idem]; split_ifs <;> simp

theorem idem_compl (T : Set (RamanujanSelberg.Pl K)) : (idem T : FiniteAdeles₈ K) * idem Tᶜ = 0 :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by rw [map_mul, ArtinSoluble.Z.K.Ad.ev_idem, ArtinSoluble.Z.K.Ad.ev_idem, map_zero]; simp only [Set.mem_compl_iff]; split_ifs <;> simp

theorem idem_add (T : Set (RamanujanSelberg.Pl K)) : (idem T : FiniteAdeles₈ K) + idem Tᶜ = 1 :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by rw [map_add, ArtinSoluble.Z.K.Ad.ev_idem, ArtinSoluble.Z.K.Ad.ev_idem, map_one]; simp only [Set.mem_compl_iff]; split_ifs <;> simp

theorem idem_mem_integralAdeles (T : Set (RamanujanSelberg.Pl K)) : (idem T : FiniteAdeles₈ K) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun w => by
  rw [ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem]; split_ifs <;> simp

theorem mem_integralOutside_iff_idem_smul_mem (T : Set (RamanujanSelberg.Pl K)) (u : SquareMatrix₂ 1 (FiniteAdeles₈ K)) :
    u ∈ ArtinSoluble.X.Katz.integralMatricesOff T ↔ idem Tᶜ • u ∈ AdelicMatrixHaarIntegral.lat K 1 := by
  refine ⟨fun hu i j w => ?_, fun hu w hw i j => ?_⟩
  · show Valued.v (ArtinSoluble.Z.K.Ad.ev w (idem Tᶜ * u i j)) ≤ 1
    rw [map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
    by_cases hw : w ∈ T
    · simp [hw]
    · simp only [Set.mem_compl_iff, hw, not_false_iff, if_true, one_mul]
      exact Valued.toNormedField.norm_le_one_iff.1 (hu w hw i j)
  · have := hu i j w
    change Valued.v (ArtinSoluble.Z.K.Ad.ev w (idem Tᶜ * u i j)) ≤ 1 at this
    rw [map_mul, ArtinSoluble.Z.K.Ad.ev_idem] at this
    simp only [Set.mem_compl_iff, hw, not_false_iff, if_true, one_mul] at this
    exact Valued.toNormedField.norm_le_one_iff.2 this

theorem exists_nat_mul_mem_nhds_zero_of_isCompact {S : Set (FiniteAdeles₈ K)} (c : IsCompact S) {U : Set (FiniteAdeles₈ K)} (h : U ∈ 𝓝 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ s ∈ S, (m : FiniteAdeles₈ K) * s ∈ U := by
  have : ∀ᶠ a in 𝓝 (0 : FiniteAdeles₈ K), ∀ s ∈ S, a * s ∈ U := c.eventually_forall_of_forall_eventually fun s _ =>
    continuous_mul.tendsto' ((0 : FiniteAdeles₈ K), s) 0 (zero_mul _) h
  exact (ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually this).exists.elim fun j h => ⟨_, j.factorial_ne_zero, h⟩

theorem psi_eq_one_of_mem_integralAdeles {x : FiniteAdeles₈ K} (hx : x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) : psi K x = 1 := by
  refine ArtinSoluble.Z.K.Ad.of_dense (ArtinSoluble.Z.K.denseRange_algebraMap (k := K)) ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂
    (C := {x | psi K x = 1}) (isClosed_eq ArtinSoluble.Z.K.Ad.continuous_psi continuous_const) (fun a ha => ?_) hx
  obtain ⟨b, rfl⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem ha
  refine (ArtinSoluble.Z.K.Ad.psi_spec.2 _).trans (ArtinSoluble.Z.K.Ad.eQ_eq_one.2 ⟨_, Algebra.coe_trace_int b⟩)

theorem norm_psi (x : FiniteAdeles₈ K) : ‖psi K x‖ = 1 := by
  have := (ArtinSoluble.Z.K.denseRange_algebraMap (k := K)).equalizer (g := fun x => ‖psi K x‖) (h := fun _ => (1 : ℝ))
    ArtinSoluble.Z.K.Ad.continuous_psi.norm continuous_const (funext fun a => by
      show ‖psi K (algebraMap K _ a)‖ = 1
      rw [ArtinSoluble.Z.K.psi_algebraMap, Complex.norm_exp]
      simp)
  exact congrFun this x

theorem cont_smul (a : FiniteAdeles₈ K) : Continuous fun u : SquareMatrix₂ 1 (FiniteAdeles₈ K) => a • u :=
  continuous_matrix fun i j => continuous_const.mul (continuous_id.matrix_elem i j)

theorem fourier_bounded_and_denominators_bounded (s : IsSchwartzBruhat₂ h) : ∃ (B : ℝ) (a : K), a ≠ 0 ∧ ∀ l : K,
    ‖ft T h (Matrix.scalar (Fin 1) (algebraMap K (FiniteAdeles₈ K) l))‖ ≤ B ∧
      (ft T h (Matrix.scalar (Fin 1) (algebraMap K (FiniteAdeles₈ K) l)) ≠ 0 → ∃ c : 𝓞 K, (c : K) = a * l) := by
  obtain ⟨Λ, -, oΛ, per⟩ := AdelicMatrixHaarIntegral.exists_period s
  obtain ⟨m₀, m₀0, hm₀⟩ := exists_nat_mul_mem_nhds_zero_of_isCompact (S := (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (FiniteAdeles₈ K))) ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles
    (U := (Matrix.scalar (Fin 1) : FiniteAdeles₈ K → SquareMatrix₂ 1 (FiniteAdeles₈ K)) ⁻¹' (Λ : Set (SquareMatrix₂ 1 (FiniteAdeles₈ K))))
    ((oΛ.preimage (continuous_matrix fun i j => by
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> fun_prop)).mem_nhds (by simp))
  obtain ⟨C₀, hC₀, hC₀'⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y, ‖h y‖ ≤ C₀ := by
    obtain ⟨C, hC⟩ := s.1.continuous.bounded_above_of_compact_support s.2
    exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩
  obtain ⟨m₁, m₁0, hm₁⟩ := exists_nat_mul_mem_nhds_zero_of_isCompact (S := (fun y : SquareMatrix₂ 1 (FiniteAdeles₈ K) => idem Tᶜ * y 0 0) '' tsupport h)
    (IsCompact.image s.2 (continuous_const.mul (continuous_id.matrix_elem 0 0)))
    (U := (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (FiniteAdeles₈ K))) (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.mem_nhds (zero_mem _))
  obtain ⟨d, d0, hd⟩ := ArtinSoluble.Z.K.Ad.exists_different (k := K)
  have : SecondCountableTopology (Fin 1 → FiniteAdeles₈ K) := inferInstance
  have : BorelSpace (Fin 1 → FiniteAdeles₈ K) := Pi.borelSpace
  have : BorelSpace (Fin 1 → Fin 1 → FiniteAdeles₈ K) := Pi.borelSpace
  have := Measure.pi.isAddHaarMeasure fun _ : Fin 1 => RankinSelbergTheory.μf K (Fin 1)
  let Cs : Set (SquareMatrix₂ 1 (FiniteAdeles₈ K)) := (fun q : SquareMatrix₂ 1 (FiniteAdeles₈ K) × SquareMatrix₂ 1 (FiniteAdeles₈ K) => idem T • q.1 + q.2) '' (tsupport h ×ˢ (AdelicMatrixHaarIntegral.lat K 1 : Set (SquareMatrix₂ 1 (FiniteAdeles₈ K))))
  have cC : IsCompact Cs := (IsCompact.prod s.2 AdelicMatrixHaarIntegral.lat_cpt).image (((cont_smul _).comp continuous_fst).add continuous_snd)
  let μ := Measure.pi fun _ : Fin 1 => RankinSelbergTheory.μf K (Fin 1)
  let Cp : Set (Fin 1 → Fin 1 → FiniteAdeles₈ K) := Cs
  refine ⟨‖((selfDual T ^ (1 * 1) : ℝ) : ℂ)‖ * (C₀ * μ.real Cp), d * (m₀ * m₁ : ℕ), mul_ne_zero d0 (Nat.cast_ne_zero.2 (mul_ne_zero m₀0 m₁0)), fun l => ?_⟩
  let L : SquareMatrix₂ 1 (FiniteAdeles₈ K) := Matrix.scalar (Fin 1) (algebraMap K (FiniteAdeles₈ K) l)
  let g : SquareMatrix₂ 1 (FiniteAdeles₈ K) → ℂ := (ArtinSoluble.X.Katz.integralMatricesOff T).indicator fun u => h (mix T u L) * psi K (-(idem T * (u * L).trace))
  have mixe (u : SquareMatrix₂ 1 (FiniteAdeles₈ K)) : mix T u L = idem T • u + idem Tᶜ • L := rfl
  have gsupp : ∀ u, g u ≠ 0 → u ∈ Cs := by
    intro u hu
    by_cases hi : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T
    · have hn : h (mix T u L) ≠ 0 := fun z => hu (by simp [g, Set.indicator_of_mem hi, z])
      refine ⟨(mix T u L, idem Tᶜ • u), ⟨subset_closure hn, (mem_integralOutside_iff_idem_smul_mem T u).1 hi⟩, ?_⟩
      simp only [mixe, smul_add, smul_smul, idem_self, idem_compl, zero_smul, add_zero, ← add_smul, idem_add, one_smul]
    · exact absurd (Set.indicator_of_notMem hi _) hu
  have sg : IsSchwartzBruhat₂ g := by
    have clo : IsClopen (ArtinSoluble.X.Katz.integralMatricesOff T : Set (SquareMatrix₂ 1 (FiniteAdeles₈ K))) := by
      have e : (ArtinSoluble.X.Katz.integralMatricesOff T : Set (SquareMatrix₂ 1 (FiniteAdeles₈ K))) = (fun u => idem Tᶜ • u) ⁻¹' (AdelicMatrixHaarIntegral.lat K 1 : Set (SquareMatrix₂ 1 (FiniteAdeles₈ K))) :=
        Set.ext (mem_integralOutside_iff_idem_smul_mem T)
      rw [e]; exact ⟨((AdelicMatrixHaarIntegral.lat K 1).isClosed_of_isOpen AdelicMatrixHaarIntegral.lat_open).preimage (cont_smul _), AdelicMatrixHaarIntegral.lat_open.preimage (cont_smul _)⟩
    have lc : IsLocallyConstant fun u : SquareMatrix₂ 1 (FiniteAdeles₈ K) => h (mix T u L) * psi K (-(idem T * (u * L).trace)) :=
      (s.1.comp_continuous (((cont_smul (idem T)).add continuous_const))).mul
        (ArtinSoluble.Z.K.psi_const.comp_continuous (continuous_const.mul ((continuous_id.matrix_mul continuous_const).matrix_trace)).neg)
    refine ⟨?_, .intro cC fun u hu => by_contra fun hn => hu (gsupp u hn)⟩
    have := lc.mul (LocallyConstant.charFn ℂ clo).2
    convert this using 1
    funext u
    by_cases hi : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T <;>
      simp [g, hi, LocallyConstant.coe_charFn]
  have eft : ft T h L = ((selfDual T : ℂ)) ^ (1 * 1) * AdelicMatrixHaarIntegral.J g := by rw [ft, ← AdelicMatrixHaarIntegral.mean_eq sg]
  refine ⟨?_, fun ne => ?_⟩
  · change ‖ft T h L‖ ≤ _
    rw [eft, norm_mul]
    gcongr
    · simp
    · show ‖∫ x, g (of x) ∂μ‖ ≤ _
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (f := fun x => g (of x)) (s := Cp) fun x hx => by_contra fun hn => hx (gsupp _ hn)]
      refine norm_setIntegral_le_of_norm_le_const (show IsCompact Cp from cC).measure_lt_top fun x _ => ?_
      simp only [g, Set.indicator_apply]
      split_ifs
      · rw [norm_mul, norm_psi, mul_one]; exact hC₀' _
      · simpa using hC₀
  · change ft T h L ≠ 0 at ne
    have hJ : AdelicMatrixHaarIntegral.J g ≠ 0 := fun z => ne (by rw [eft, z, mul_zero])
    have inv : ∀ t ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, psi K (-(idem T * ((m₀ : FiniteAdeles₈ K) * t * algebraMap K _ l))) = 1 := by
      intro t ht
      let y : SquareMatrix₂ 1 (FiniteAdeles₈ K) := Matrix.scalar (Fin 1) (idem T * ((m₀ : FiniteAdeles₈ K) * t))
      have hy : y ∈ Λ := by
        have := hm₀ (idem T * t) (mul_mem (idem_mem_integralAdeles T) ht)
        rw [mul_left_comm] at this; exact this
      have y1 : idem T • y = y := by
        ext i j : 1; fin_cases i; fin_cases j; simp [y, ← mul_assoc, idem_self]
      have y2 : idem Tᶜ • y = 0 := by
        ext i j : 1; fin_cases i; fin_cases j
        simp [y, ← mul_assoc, mul_comm (idem Tᶜ) (idem T), idem_compl]
      have e : (fun u => g (u + y)) = psi K (-(idem T * ((m₀ : FiniteAdeles₈ K) * t * algebraMap K _ l))) • g := by
        funext u
        have hm : mix T (u + y) L = mix T u L + y := by simp only [mixe, smul_add, y1]; abel
        have htr : idem T * ((u + y) * L).trace = idem T * (u * L).trace + idem T * ((m₀ : FiniteAdeles₈ K) * t * algebraMap K _ l) := by
          simp [y, L, Matrix.trace, Matrix.mul_apply, add_mul, mul_add, ← mul_assoc, idem_self]
        have hi : (u + y ∈ ArtinSoluble.X.Katz.integralMatricesOff T) ↔ u ∈ ArtinSoluble.X.Katz.integralMatricesOff T := by
          rw [mem_integralOutside_iff_idem_smul_mem, mem_integralOutside_iff_idem_smul_mem, smul_add, y2, add_zero]
        simp only [g, Pi.smul_apply, smul_eq_mul, Set.indicator_apply, hi]
        split_ifs
        · rw [hm, per _ _ hy, htr, neg_add, AddChar.map_add_eq_mul]; ring
        · simp
      have := AdelicMatrixHaarIntegral.isInt_J.inv y g sg
      rw [e, AdelicMatrixHaarIntegral.isInt_J.smul _ _ sg] at this
      exact mul_right_cancel₀ hJ (this.trans (one_mul _).symm)
    obtain ⟨u, hu⟩ : ∃ u, g u ≠ 0 := by
      by_contra hz
      push_neg at hz
      exact hJ (by simp [AdelicMatrixHaarIntegral.J, hz])
    have off : (m₁ : FiniteAdeles₈ K) * (idem Tᶜ * algebraMap K _ l) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
      have hi : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T := by_contra fun hi => hu (Set.indicator_of_notMem hi _)
      have hn : h (mix T u L) ≠ 0 := fun z => hu (by simp [g, Set.indicator_of_mem hi, z])
      have e : idem Tᶜ * mix T u L 0 0 = idem Tᶜ * algebraMap K _ l := by
        show idem Tᶜ * (idem T * u 0 0 + idem Tᶜ * L 0 0) = _
        simp [L, mul_add, ← mul_assoc, mul_comm (idem Tᶜ) (idem T), idem_compl, idem_self]
      rw [← e]; exact hm₁ _ ⟨_, subset_closure hn, rfl⟩
    have all : ∀ t ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, psi K (algebraMap K _ (((m₀ * m₁ : ℕ) : K) * l) * t) = 1 := by
      intro t ht
      have h1 := inv (-((m₁ : FiniteAdeles₈ K) * t)) (neg_mem (mul_mem (natCast_mem _ _) ht))
      have h2 := psi_eq_one_of_mem_integralAdeles (mul_mem (mul_mem (natCast_mem _ m₀) ht) off)
      have e : algebraMap K (FiniteAdeles₈ K) (((m₀ * m₁ : ℕ) : K) * l) * t =
          -(idem T * ((m₀ : FiniteAdeles₈ K) * -((m₁ : FiniteAdeles₈ K) * t) * algebraMap K _ l)) +
            (m₀ : FiniteAdeles₈ K) * t * ((m₁ : FiniteAdeles₈ K) * (idem Tᶜ * algebraMap K _ l)) := by
        rw [map_mul, map_natCast, Nat.cast_mul, ← one_mul (((m₀ : FiniteAdeles₈ K) * m₁ * algebraMap K _ l) * t), ← idem_add T]
        ring
      rw [e, AddChar.map_add_eq_mul, h1, h2, one_mul]
    obtain ⟨c, hc⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem (hd _ all)
    exact ⟨c, by rw [hc, mul_assoc]⟩

end ArtinAllFieldsLemmas.ThetaDirichletSeries
