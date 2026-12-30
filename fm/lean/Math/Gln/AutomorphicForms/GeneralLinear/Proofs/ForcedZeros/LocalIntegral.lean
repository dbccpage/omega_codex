import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroLocalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k]

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem exists_eq_uniformizer_zpow_mul_unit (hb : AdeleComponentProperties k) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hq : 0 < q v) (τ : (v.adicCompletion k)ˣ) :
    ∃ (l : ℤ) (u : (v.adicCompletion k)ˣ), τ = ϖ ^ l * u ∧ ‖u.val‖ = 1 ∧ ‖(u⁻¹ : (v.adicCompletion k)ˣ).val‖ = 1 ∧ ‖τ.val‖ = q v ^ (-l) := by
  have h0 : Valued.v τ.val ≠ 0 := (Valuation.ne_zero_iff _).2 τ.ne_zero
  have h1 : Valued.v τ.val = WithZero.exp (-(-(WithZero.log (Valued.v τ.val)))) := by rw [neg_neg, WithZero.exp_log h0]
  set l : ℤ := -(WithZero.log (Valued.v τ.val)) with hl
  have hτ : ‖τ.val‖ = q v ^ (-l) := ((hb.nrm v τ.val).2.1 l).1 h1
  have hϖn : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
  have hpw : ‖((ϖ ^ l : (v.adicCompletion k)ˣ)).val‖ = q v ^ (-l) := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hϖn, ← _root_.zpow_mul]; congr 1; ring
  have hne : q v ^ (-l) ≠ 0 := (zpow_pos hq _).ne'
  refine ⟨l, (ϖ ^ l)⁻¹ * τ, by rw [mul_inv_cancel_left], ?_, ?_, hτ⟩
  · rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hpw, hτ, inv_mul_cancel₀ hne]
  · rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hpw, hτ, inv_mul_cancel₀ hne]

theorem diagonal_mem_maximalCompact₆ {m : ℕ} (hc : AdelicGLComponentProperties k m) (v : Pl k) (u : Fin m → (v.adicCompletion k)ˣ) (h1 : ∀ i, ‖(u i).val‖ = 1) (h2 : ∀ i, ‖((u i)⁻¹ : (v.adicCompletion k)ˣ).val‖ = 1) :
    dg u ∈ KO v m := by
  refine (hc.ko v _).2 fun a b => ⟨?_, ?_⟩
  · show ‖(diagonal fun i => ((u i : (v.adicCompletion k)ˣ) : v.adicCompletion k)) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs
    · exact (h1 a).le
    · simp
  · show ‖(diagonal fun i => (((u i)⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k)) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs
    · exact (h2 a).le
    · simp

def ee (m : ℕ) (j : ℤ) : Fin m → ℤ := fun i => if i.val < 1 then j else 0

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → SymmetricFunctions.LocalIwasawaDecomposition₃ → ForcedZeros.ExistsRepresentativeFamily → ForcedZeros.LocalFactorGeometricSeries := by
  intro hq hb hc hm hiwa hkr k _ _ v m κ₀ z₀ z C₀ hm0 hL hz
  obtain ⟨M, hlev⟩ := hL.lev
  obtain ⟨B, hB⟩ := hL.bd
  obtain ⟨J, iJ, κ, hJne, hκ, hperm⟩ := hkr k v m M
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have hq2 := (hq k).1 v
  have hq0 : 0 < q v := by linarith
  have hq1 : 1 < q v := by linarith
  have hN : (Fintype.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hMt := hm (v.adicCompletion k) m
  set c := ml v κ C₀ with hcdef
  have hinN : ∀ y x, Uni y → c (y * x) = c x := fun y x hy => by
    simp only [hcdef, ml, mul_assoc, hL.nn _ _ hy]
  have hinK : ∀ x, ∀ y ∈ KO v m, c (x * y) = c x := fun x y hy => by
    obtain ⟨σ, hσ⟩ := hperm y hy
    simp only [hcdef, ml]
    congr 1
    rw [← Equiv.sum_comp σ fun j => C₀ (x * κ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : x * y * κ j = x * κ (σ j) * ((κ (σ j))⁻¹ * (y * κ j)) := by group
    rw [e, hlev _ _ (hσ j)]
  choose r hr0 hr using fun j => hL.pos.1 (κ j) (hκ j)
  set r₁ : ℝ := (Fintype.card J : ℝ)⁻¹ * ∑ j, r j with hr₁
  have hc1 : c 1 = r₁ := by
    simp only [hcdef, ml, one_mul, hr, hr₁]; push_cast; rfl
  have hr₁pos : 0 < r₁ := by
    have hJne' := hJne
    obtain ⟨j₀⟩ := hJne'
    obtain ⟨σ, hσ⟩ := hperm (κ j₀)⁻¹ (inv_mem (hκ j₀))
    have h1 := hσ j₀
    rw [inv_mul_cancel, mul_one] at h1
    have h2 : C₀ (κ (σ j₀)) = 1 := by
      rw [← hlev (κ (σ j₀)) _ h1, mul_inv_cancel]; exact hL.pos.2
    have h3 : r (σ j₀) = 1 := by have := hr (σ j₀); rw [h2] at this; exact_mod_cast this.symm
    have h4 : 1 ≤ ∑ j, r j := by rw [← h3]; exact Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_univ _)
    have h5 : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
    rw [hr₁]; positivity
  have hr₁c : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁pos.ne'
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  have hbd : ∀ x, ‖c x‖ ≤ B := fun x => by
    simp only [hcdef, ml]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h5 : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
    rw [inv_mul_le_iff₀ h5]
    calc ‖∑ j, C₀ (x * κ j)‖ ≤ ∑ _j : J, B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hB _)
      _ = Fintype.card J * B := by simp
  have hS : ∀ τ : Fin m → (v.adicCompletion k)ˣ, c (dg τ) ≠ 0 → ∃ a : ℕ, ∀ i, ‖(τ i).val‖ = q v ^ (-(ee m a i)) := by
    intro τ hτ
    have : ∃ j, C₀ (dg τ * κ j) ≠ 0 := by
      by_contra h
      push Not at h
      apply hτ
      simp only [hcdef, ml, h, Finset.sum_const_zero, mul_zero]
    obtain ⟨j, hj⟩ := this
    obtain ⟨y, t, κ', hκ', hy, ht, he⟩ := hL.sup _ hj
    choose l u hτu hu1 hu2 hτn using fun i => exists_eq_uniformizer_zpow_mul_unit (hb k) v ϖ hϖ hq0 (τ i)
    obtain ⟨a, u₀, htu, hu01, hu02, htn⟩ := exists_eq_uniformizer_zpow_mul_unit (hb k) v ϖ hϖ hq0 t
    have hta : 0 ≤ a := by
      have h1 : ‖t.val‖ ≤ 1 := by
        have := (((hb k).nrm v t.val).2.2 1).1.2 (by rw [map_one]; exact ht)
        simpa using this
      rw [htn] at h1
      by_contra hneg
      have : 1 < q v ^ (-a) := one_lt_zpow₀ hq1 (by omega)
      linarith
    have e1 : dg τ = 1 * dg (fun i => ϖ ^ l i) * dg u := by
      rw [one_mul, ← hMt.dg.1]; congr 1; funext i; exact hτu i
    have e2 : dg τ = y * dg (fun i => ϖ ^ ee m a i) * (dg (fun i : Fin m => if i.val < 1 then u₀ else 1) * (κ' * (κ j)⁻¹)) := by
      have h3 : blockScalarDiagonal 1 t = dg (fun i => ϖ ^ ee m a i) * dg (fun i : Fin m => if i.val < 1 then u₀ else 1) := by
        rw [hMt.dg.2.2.1, ← hMt.dg.1]; congr 1; funext i
        simp only [Pi.mul_apply, ee]; split_ifs
        · exact htu
        · simp
      have h4 : dg τ = y * blockScalarDiagonal 1 t * κ' * (κ j)⁻¹ := by rw [← he, mul_inv_cancel_right]
      rw [h4, h3]; group
    have hk1 : dg u ∈ KO v m := diagonal_mem_maximalCompact₆ (hc k m) v u hu1 hu2
    have hk2 : dg (fun i : Fin m => if i.val < 1 then u₀ else 1) * (κ' * (κ j)⁻¹) ∈ KO v m := by
      refine mul_mem (diagonal_mem_maximalCompact₆ (hc k m) v _ (fun i => ?_) fun i => ?_) (mul_mem hκ' (inv_mem (hκ j)))
      · split_ifs
        · exact hu01
        · simp
      · split_ifs
        · exact hu02
        · simp
    have huq := (hiwa k v m ϖ hϖ (dg τ)).unique ⟨1, _, (hMt.z0 1).1.2 (hMt.qs 0).1, hk1, e1⟩ ⟨y, _, hy, hk2, e2⟩
    refine ⟨a.toNat, fun i => ?_⟩
    rw [hτn i, huq, Int.toNat_of_nonneg hta]
  have hzinj : ∀ a b : ℤ, q v ^ a = q v ^ b → a = b := fun a b h => zpow_right_injective₀ hq0 hq1.ne' h
  refine ⟨⟨J, iJ, κ, B, r₁, ϖ, hJne, hκ, ⟨hinN, hinK, hbd, fun τ hτ i => ?_, hr₁pos, hc1⟩, hϖ, fun X L hX hsum => ?_⟩⟩
  · obtain ⟨a, ha⟩ := hS τ hτ
    unfold rt
    split_ifs with h
    · rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ha, ha]
      have e0 : ee m a ⟨i.val + 1, h⟩ = 0 := by simp [ee]
      rw [e0, neg_zero, zpow_zero, inv_one, mul_one]
      refine zpow_le_one_of_nonpos₀ hq1.le ?_
      simp only [ee]; split_ifs <;> omega
    · rw [inv_one, mul_one, ha]
      refine zpow_le_one_of_nonpos₀ hq1.le ?_
      simp only [ee]; split_ifs <;> omega
  · have hϖn : ∀ a : ℤ, ‖((ϖ ^ a : (v.adicCompletion k)ˣ)).val‖ = q v ^ (-a) := fun a => by
      have h1 : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := (((hb k).nrm v ϖ.val).2.1 1).1 hϖ
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, h1, ← _root_.zpow_mul]; congr 1; ring
    have hinj : Function.Injective fun a : ℕ => ee m (a : ℤ) := fun a b h => by
      have := congrFun h ⟨0, hm0⟩
      simpa [ee] using this
    have hoff : ∀ l ∉ Set.range fun a : ℕ => ee m (a : ℤ),
        c (dg fun j => ϖ ^ l j) / r₁ * (q v : ℂ) ^ twoRhoPairing l * (((q v ^ κ₀ : ℝ) : ℂ) * X) ^ ∑ j, l j = 0 := by
      intro l hl
      have : c (dg fun j => ϖ ^ l j) = 0 := by
        by_contra h
        obtain ⟨a, ha⟩ := hS _ h
        exact hl ⟨a, funext fun i => by
          have := ha i
          rw [hϖn] at this
          have := hzinj _ _ this
          show ee m (a : ℤ) i = l i
          omega⟩
      rw [this]; simp
    have hon : ∀ a : ℕ, c (dg fun j => ϖ ^ ee m (a : ℤ) j) / r₁ * (q v : ℂ) ^ twoRhoPairing (ee m (a : ℤ)) * (((q v ^ κ₀ : ℝ) : ℂ) * X) ^ ∑ j, ee m (a : ℤ) j = (z * X) ^ a := by
      intro a
      have e1 : (dg fun j => ϖ ^ ee m (a : ℤ) j) = blockScalarDiagonal 1 (ϖ ^ a) := by
        rw [hMt.dg.2.2.1]; congr 1; funext i
        simp only [ee]; split_ifs
        · rw [zpow_natCast]
        · simp
      have hva : Valued.v ((ϖ ^ a : (v.adicCompletion k)ˣ)).val = WithZero.exp (-(a : ℤ)) := by
        rw [Units.val_pow_eq_pow_val, map_pow, hϖ, ← WithZero.exp_nsmul]; congr 1; simp
      have e2 : c (blockScalarDiagonal 1 (ϖ ^ a)) = z₀ ^ a * r₁ := by
        rw [← hc1]
        simp only [hcdef, ml, one_mul, hL.ray _ a _ (hκ _) hva]
        rw [← Finset.mul_sum]; ring
      have e3 : ∑ j, ee m (a : ℤ) j = a := by
        rw [Finset.sum_eq_single (⟨0, hm0⟩ : Fin m)]
        · simp [ee]
        · intro b _ hb'
          have : ¬ b.val < 1 := fun h => hb' (Fin.ext (by simp; omega))
          simp [ee, this]
        · simp
      have e4 : twoRhoPairing (ee m (a : ℤ)) = ((m - 1 : ℕ) : ℤ) * a := by
        unfold twoRhoPairing
        rw [Finset.sum_eq_single (⟨0, hm0⟩ : Fin m)]
        · simp [ee]; left; omega
        · intro b _ hb'
          have : ¬ b.val < 1 := fun h => hb' (Fin.ext (by simp; omega))
          simp [ee, this]
        · simp
      rw [e1, e2, e3, e4, mul_div_assoc, div_self hr₁c, mul_one, zpow_natCast, _root_.zpow_mul, zpow_natCast, zpow_natCast, ← mul_pow, ← mul_pow, ← hz]
      congr 1; ring
    have hsum' : HasSum (fun a : ℕ => (z * X) ^ a) L := by
      have := (hinj.hasSum_iff hoff).2 hsum
      simpa only [Function.comp_def, hon] using this
    have hlt : ‖z * X‖ < 1 := summable_geometric_iff_norm_lt_one.1 hsum'.summable
    have hL' := hsum'.unique (hasSum_geometric_of_norm_lt_one hlt)
    have hne : 1 - z * X ≠ 0 := fun h => by
      have : z * X = 1 := (sub_eq_zero.1 h).symm
      rw [this, norm_one] at hlt; exact lt_irrefl _ hlt
    rw [hL', inv_mul_cancel₀ hne]

end GeneralLinearForms.Proofs₂.ForcedZeroLocalIntegral
