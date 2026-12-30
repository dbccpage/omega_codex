import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.DiagonalUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ClassLocalFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.ForcedZeros GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.SphericalWhittakerFunction₂

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) ∧ sup 0 (1 : GL (Fin n) R) = 0 := by
  refine ⟨fun a b _ => by rw [Units.val_one, Matrix.one_apply], ?_⟩
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [Units.val_one, Matrix.one_apply_ne (fun e => by rw [e] at h; omega)]
  · rfl

theorem norm_zpow_unif (Bs : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (m : ℤ) : ‖((ϖ ^ m : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = q v ^ (-m) := by
  refine ((Bs.nrm v _).2.1 m).1 ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul]
  simp

theorem lst_eq_apply_pred (hn : 0 < n) (l : Fin n → ℤ) : lastEntry l = l ⟨n - 1, by omega⟩ := by
  unfold lastEntry
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [if_pos (by show n - 1 + 1 = n; omega)]
  · intro b _ hb
    rw [if_neg (fun e => hb (Fin.ext (by show b.val = n - 1; omega)))]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SymmetricFunctions.LocalIwasawaDecomposition₃ → MirabolicExpansion.St_fac → RankinSelbergIntegrals.PairLocalPieriSeries → UnramifiedRankinSelbergLocalFactor := by
  intro hb hc _ hpsi _ _ _ hmat co1 co2 iwa fac locP k _ _ _ n v S D t' η η' A B hn hv hD hDv hB hBv prA prB ⟨w₀, hw₀, W0⟩ ⟨w₀', hw₀', W0'⟩
  have Bs := hb k
  have C := hc k n
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have hq := q_gt v
  have q0 : (0 : ℝ) < q v := by linarith
  have hvS : v ∉ (S : Set (Pl k)) := fun e => hv (Finset.mem_coe.1 e)
  have tv : gv v (dg t' : G k n) = 1 := localComponent_diagonal_eq_one hmat fun i => (hBv i).2.1 v (Finset.mem_coe.2 (Finset.mem_insert_self v S))
  have hB' : Base (-1) D (S : Set (Pl k)) t' := fun i => ⟨(hB i).1, (hB i).2.1, fun h w hw => by
    have := (hB i).2.2 h w hw
    rw [map_one, one_mul] at this
    rw [map_neg, map_one, neg_mul, one_mul, map_neg, norm_neg]; exact this⟩
  have ps0 : psi (0 : Ad k) = 1 := by simpa using (hpsi k).2.2.2.1 0
  obtain ⟨s, hs⟩ := fac k n 1 D v ϖ (A v) hD hϖ prA
  obtain ⟨s', hs'⟩ := fac k n (-1) D v ϖ (B v) hD hϖ prB
  have H1 := fun (φ : AdelicBoundedContinuous k n) g (hi : IsInvariantRationalUnipotentFromRow n φ) (hS : Sat v φ (A v)) hg => (hs φ S t' g hi hS hvS hB hg).2
  have H2 := fun (φ : AdelicBoundedContinuous k n) g (hi : IsInvariantRationalUnipotentFromRow n φ) (hS : Sat v φ (B v)) hg => (hs' φ S t' g hi hS hvS hB' hg).2
  obtain ⟨P, s0⟩ := (hs w₀ S t' 1 hw₀.1.1 (hw₀.2.2 v hvS) hvS hB (by simp [one_mem])).1 (by simpa using W0)
  obtain ⟨P', s0'⟩ := (hs' w₀' S t' 1 hw₀'.1.1 (hw₀'.2.2 v hvS) hvS hB' (by simp [one_mem])).1 (by simpa using W0')
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : GL (Fin n) (v.adicCompletion k) → ℂ, Ω = fun x => co 1 0 w₀ (dg t' * finitePlaceEmbedding v x) / co 1 0 w₀ (dg t') := ⟨_, rfl⟩
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : GL (Fin n) (v.adicCompletion k) → ℂ, Ω' = fun x => co (-1) 0 w₀' (dg t' * finitePlaceEmbedding v x) / co (-1) 0 w₀' (dg t') := ⟨_, rfl⟩
  have f1 : ∀ u l κ, Uni u → κ ∈ KO v n → Ω (u * (dg fun j => ϖ ^ l j) * κ) = psi (algebraMap k _ 1 * ev v (sup 0 u)) * (s l / (√(q v) : ℂ) ^ twoRhoPairing l) := fun u l κ hu hκ => by
    rw [hΩ]; beta_reduce
    rw [shintani_formula_iwasawa (D := D) (S := (S : Set (Pl k))) Bs C hmat co1 co2 H1 tv w₀ hw₀.1.1 (hw₀.2.2 v hvS) tv l hu hκ, mul_div_assoc, div_self W0, mul_one]
  have f2 : ∀ u l κ, Uni u → κ ∈ KO v n → Ω' (u * (dg fun j => ϖ ^ l j) * κ) = psi (algebraMap k _ (-1) * ev v (sup 0 u)) * (s' l / (√(q v) : ℂ) ^ twoRhoPairing l) := fun u l κ hu hκ => by
    rw [hΩ']; beta_reduce
    rw [shintani_formula_iwasawa (D := D) (S := (S : Set (Pl k))) Bs C hmat co1 co2 H2 tv w₀' hw₀'.1.1 (hw₀'.2.2 v hvS) tv l hu hκ, mul_div_assoc, div_self W0', mul_one]
  have tr1 : ∀ w : AdelicBoundedContinuous k n, In η S A w → ∀ z, gv v z = 1 → ∀ x, co 1 0 w (z * finitePlaceEmbedding v x) = Ω x * co 1 0 w z := fun w hw z hz x => by
    obtain ⟨l, ⟨u, κ, hu, hκ, hx⟩, -⟩ := iwa k v n ϖ hϖ x
    rw [hx, f1 u l κ hu hκ, shintani_formula_iwasawa (D := D) (S := (S : Set (Pl k))) Bs C hmat co1 co2 H1 tv w hw.1.1 (hw.2.2 v hvS) hz l hu hκ]
  have tr2 : ∀ w : AdelicBoundedContinuous k n, In η' S B w → ∀ z, gv v z = 1 → ∀ x, co (-1) 0 w (z * finitePlaceEmbedding v x) = Ω' x * co (-1) 0 w z := fun w hw z hz x => by
    obtain ⟨l, ⟨u, κ, hu, hκ, hx⟩, -⟩ := iwa k v n ϖ hϖ x
    rw [hx, f2 u l κ hu hκ, shintani_formula_iwasawa (D := D) (S := (S : Set (Pl k))) Bs C hmat co1 co2 H2 tv w hw.1.1 (hw.2.2 v hvS) hz l hu hκ]
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : GL (Fin n) (v.adicCompletion k) → ℂ, C₀ = fun x => if ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ 1 then Ω x * Ω' x else 0 := ⟨_, rfl⟩
  have pp : ∀ e : Ad k, psi (algebraMap k _ 1 * e) * psi (algebraMap k _ (-1) * e) = 1 := fun e => by
    rw [← (hpsi k).1, map_neg, neg_mul, add_neg_cancel, ps0]
  have prod : ∀ u l κ, Uni u → κ ∈ KO v n → Ω (u * (dg fun j => ϖ ^ l j) * κ) * Ω' (u * (dg fun j => ϖ ^ l j) * κ) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * (s' l / (√(q v) : ℂ) ^ twoRhoPairing l) := fun u l κ hu hκ => by
    rw [f1 u l κ hu hκ, f2 u l κ hu hκ]
    linear_combination (s l / (√(q v) : ℂ) ^ twoRhoPairing l * (s' l / (√(q v) : ℂ) ^ twoRhoPairing l)) * pp (ev v (sup 0 u))
  have uniM : ∀ y u : GL (Fin n) (v.adicCompletion k), Uni y → Uni u → Uni (y * u) := fun y u hy hu =>
    ((hmat _ n).z0 _).2.1.2 (((hmat _ n).zs 0).2.1 y u (((hmat _ n).z0 _).2.1.1 hy) (((hmat _ n).z0 _).2.1.1 hu))
  obtain ⟨L1, -, hL1⟩ := (co1 k n 1).clm 0
  obtain ⟨L2, -, hL2⟩ := (co1 k n (-1)).clm 0
  refine ⟨C₀, ⟨⟨Unit, inferInstance, fun _ => 1, ‖L1 w₀‖ / ‖co 1 0 w₀ (dg t')‖ * (‖L2 w₀'‖ / ‖co (-1) 0 w₀' (dg t')‖), 1, ϖ, ⟨()⟩, fun _ => one_mem _, ?_, hϖ, ?_⟩⟩, fun w w' hw hw' z y x hz hy => ?_⟩
  · have mlE : ml v (fun _ : Unit => (1 : GL (Fin n) (v.adicCompletion k))) C₀ = C₀ := funext fun x => by simp [ml]
    rw [mlE]
    refine ⟨fun y x hy => ?_, fun x y hy => ?_, fun x => ?_, fun τ hτ i => ?_, one_pos, ?_⟩
    · obtain ⟨l, ⟨u, κ, hu, hκ, hx⟩, -⟩ := iwa k v n ϖ hϖ x
      rw [hC₀]; beta_reduce
      rw [lrow_unipotent_mul hmat hn hy]
      have e : y * x = (y * u) * (dg fun j => ϖ ^ l j) * κ := by rw [hx]; group
      congr 1
      rw [e, prod _ l κ (uniM y u hy hu) hκ, hx, prod u l κ hu hκ]
    · obtain ⟨l, ⟨u, κ, hu, hκ, hx⟩, -⟩ := iwa k v n ϖ hϖ x
      rw [hC₀]; beta_reduce
      have e : x * y = u * (dg fun j => ϖ ^ l j) * (κ * y) := by rw [hx]; group
      simp only [lastRow_mul_maximalCompact_bound_iff Bs C hn hy x]
      congr 1
      rw [e, prod u l _ hu (mul_mem hκ hy), hx, prod u l κ hu hκ]
    · rw [hC₀]; beta_reduce
      split_ifs
      · rw [norm_mul, hΩ, hΩ']; beta_reduce
        rw [norm_div, norm_div]
        gcongr
        · rw [← hL1]; exact (L1 w₀).norm_coe_le_norm _
        · rw [← hL2]; exact (L2 w₀').norm_coe_le_norm _
      · rw [norm_zero]; positivity
    · rw [hC₀] at hτ; beta_reduce at hτ
      have hcut : ∀ i, ‖lastRow₄ (dg τ) i - lastRow₄ 1 i‖ ≤ 1 := by
        by_contra h; exact hτ (if_neg h)
      rw [if_pos hcut] at hτ
      have v0 : ∀ i, Valued.v (τ i).val ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (τ i).ne_zero
      obtain ⟨l, hl'⟩ : ∃ l : Fin n → ℤ, l = fun i => -WithZero.log (Valued.v (τ i).val) := ⟨_, rfl⟩
      have hl : ∀ i, Valued.v (τ i).val = WithZero.exp (-l i) := fun i => by rw [hl', neg_neg, WithZero.exp_log (v0 i)]
      have nτ : ∀ i, ‖(τ i).val‖ = q v ^ (-l i) := fun i => ((Bs.nrm v _).2.1 _).1 (hl i)
      have hu : ∀ i, Valued.v ((ϖ ^ l i)⁻¹ * τ i).val = 1 := fun i => by
        rw [Units.val_mul, map_mul, hl, Units.val_inv_eq_inv_val, map_inv₀, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
        simp
      have e : dg τ = 1 * (dg fun j => ϖ ^ l j) * dg fun i => (ϖ ^ l i)⁻¹ * τ i := by
        rw [one_mul, ← ((hmat _ n).dg).1]
        congr 1
        funext i
        simp
      rw [e, prod 1 l _ uni_one.1 (diagonal_mem_maximalCompact₅ Bs C hu)] at hτ
      have sl : s l ≠ 0 := fun h => hτ (by rw [h]; simp)
      have anti : Antitone l := by
        by_contra h; exact sl (P.zero l h)
      unfold rt
      by_cases hi : i.val + 1 < n
      · rw [dif_pos hi, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, nτ, nτ, ← _root_.zpow_neg, ← zpow_add₀ q0.ne']
        have := anti (show i ≤ ⟨i.val + 1, hi⟩ from Fin.le_def.2 (by simp))
        calc q v ^ (-l i + - -l ⟨i.val + 1, hi⟩) ≤ q v ^ (0 : ℤ) := zpow_le_zpow_right₀ hq.le (by omega)
          _ = 1 := zpow_zero _
      · rw [dif_neg hi, inv_one, mul_one]
        have := (cut_iff Bs hn _).1 hcut i
        have ei : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by show n - 1 = i.val; have := i.2; omega)
        rw [ei] at this
        have d : (dg τ : GL (Fin n) (v.adicCompletion k)).val i i = (τ i).val := Matrix.diagonal_apply_eq _ _
        rwa [d] at this
    · rw [hC₀]; beta_reduce
      rw [if_pos (fun i => by simp), hΩ, hΩ']; beta_reduce
      rw [map_one, mul_one, div_self W0, div_self W0']; simp
  · intro X L hX hS
    have mlE : ml v (fun _ : Unit => (1 : GL (Fin n) (v.adicCompletion k))) C₀ = C₀ := funext fun x => by simp [ml]
    have := locP n n (A v) (B v) s s' (q v) 1 X L hn le_rfl q0 P P' s0 s0' (by
      convert hS using 1
      funext l
      have pz : padWithZeros n l = l := funext fun i => by simp [padWithZeros]
      have cc : (∀ i, ‖lastRow₄ (dg fun j => ϖ ^ l j : GL (Fin n) (v.adicCompletion k)) i - lastRow₄ 1 i‖ ≤ 1) ↔ 0 ≤ lastEntry l := by
        rw [cut_iff Bs hn, lst_eq_apply_pred hn]
        have d : ∀ i, (dg fun j => ϖ ^ l j : GL (Fin n) (v.adicCompletion k)).val ⟨n - 1, by omega⟩ i = if (⟨n - 1, by omega⟩ : Fin n) = i then ((ϖ ^ l ⟨n - 1, by omega⟩ : (v.adicCompletion k)ˣ) : v.adicCompletion k) else 0 := fun i => Matrix.diagonal_apply _ _ _
        have key : ‖((ϖ ^ l ⟨n - 1, by omega⟩ : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ 1 ↔ 0 ≤ l ⟨n - 1, by omega⟩ := by
          rw [norm_zpow_unif Bs hϖ, ← zpow_zero (q v), zpow_le_zpow_iff_right₀ hq]; omega
        refine ⟨fun h => key.1 (by have := h ⟨n - 1, by omega⟩; rwa [d, if_pos rfl] at this), fun h i => ?_⟩
        rw [d]
        split_ifs
        · exact key.2 h
        · simp
      have c0 : C₀ (dg fun j => ϖ ^ l j) = if 0 ≤ lastEntry l then s l / (√(q v) : ℂ) ^ twoRhoPairing l * (s' l / (√(q v) : ℂ) ^ twoRhoPairing l) else 0 := by
        rw [hC₀]; beta_reduce
        simp only [cc]
        split_ifs
        · have e : (dg fun j => ϖ ^ l j : GL (Fin n) (v.adicCompletion k)) = 1 * (dg fun j => ϖ ^ l j) * 1 := by simp
          rw [e, prod 1 l 1 uni_one.1 (one_mem _)]
        · rfl
      rw [mlE, c0, pz]
      simp)
    rwa [one_mul] at this
  · rw [hC₀]; beta_reduce
    split_ifs
    · rw [tr1 w hw z hz, tr2 w' hw' y hy]; ring
    · rw [zero_mul]

end GeneralLinearForms.Proofs₂.ClassLocalFactorisation
