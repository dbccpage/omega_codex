import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ChangeOfVariables

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Stable
open Localised
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {c e : (kv v)ˣ} {ω Ω : (kv v)ˣ →* ℂ}

theorem central_twist {χ : (kv v)ˣ →* ℂ} {W : GLv v n → ℂ} (h : Central ω W) : Central (ω * χ ^ n) (twist χ W) := fun z g => by
  have : GeneralLinearGroup.det (blockScalarDiagonal n z : GLv v n) = z ^ n := by
    rw [scalarUnit_eq_diagonal_const]; exact Units.ext (by show (diagonal _).det = _; simp)
  rw [twist, twist, h, map_mul, this]; simp; ring
theorem central_conj {W : GLv v n → ℂ} (h : Central ω W) (a b : GLv v n) : Central ω fun g => W (a * g * b) := fun z g => by
  show W _ = ω z * W _
  rw [← h, ← mul_assoc a, ← scalarUnit_commute]; simp only [mul_assoc]
def tail (n m : ℕ) (c : (kv v)ˣ) : GLv v n := dg fun i => if i.val < m then 1 else c ^ (n - 1 - i.val)
def moved (c : (kv v)ˣ) (d : Datum v n m) : Datum v n m := ⟨fun g => d.W ((torus n c)⁻¹ * g * tail n m c), fun h => d.W' ((torus m c)⁻¹ * h), d.Φ⟩

theorem moved_vanishes {d : Datum v n m} (h : L.Vanishes d) : L.Vanishes (moved c d) := ⟨h.1, h.2⟩
theorem moved_left (le : m + 1 ≤ n) (d : Datum v n (m + 1)) (h' : Central Ω d.W') (h : GLv v (m + 1)) :
    (moved c d).left le (dg (fun i => c ^ (n - 1 - i.val)) * h) = Ω c ^ (n - (m + 1)) * d.left le h := by
  have e1 : (torus n c)⁻¹ * up le (dg (fun i => c ^ (n - 1 - i.val)) * h) * tail n (m + 1) c = up le h := by
    rw [map_mul, mul_assoc, mul_assoc, tail, ← up_comm le _ fun i hi => if_pos hi, ← mul_assoc (up le _), embed_diagonal_eq_diagonal_dite, diag_mul_diag₂, inv_mul_eq_iff_eq_mul, torus]
    congr 2; funext i
    simp only [Pi.mul_apply]; split_ifs <;> simp
  have e2 : (torus (m + 1) c)⁻¹ * (dg (fun i => c ^ (n - 1 - i.val)) * h) = blockScalarDiagonal (m + 1) (c ^ (n - (m + 1))) * h := by
    rw [inv_mul_eq_iff_eq_mul, scalarUnit_eq_diagonal_const, torus, ← mul_assoc, diag_mul_diag₂]
    congr 2; funext i
    simp only [Pi.mul_apply, ← pow_add]; congr 1; have := i.2; omega
  simp only [Datum.left, moved, e1, e2, h' _ _, lastRow_diagonalUnit_mul, map_pow]
  split_ifs with hn
  · subst hn; simp
  · ring
theorem moved_right (le : m + 1 ≤ n) (d : Datum v n (m + 1)) (h₁ : Central ω d.W) (h' : Central Ω d.W') (h : GLv v (m + 1)) :
    (moved c d).right L.μ L.ψ (dg (fun i => c ^ (m + 1 - i.val)) * h) = ω c⁻¹ ^ (m + 1) * Ω c⁻¹ ^ (m + 1) * (∏ i : Fin (n - (m + 1) - 1), ‖(c ^ i.val).val‖⁻¹ ^ (m + 1) : ℝ) *
      (rowIntegral L.μ (sharp (m + 1) d.W) h * sharp (m + 1) d.W' h * if m + 1 = n then hat L.μ L.ψ d.Φ (c.val • lastRow₄ h) else 1) := by
  have e1 : ∀ x, sharp (m + 1) (moved c d).W (up le (dg (fun i => c ^ (m + 1 - i.val)) * h) * rows le x) =
      ω c⁻¹ ^ (m + 1) * sharp (m + 1) d.W (up le h * rows le fun i => (c ^ i.val).val • x i) := fun x => by
    have f1 : weylUnit _ le * tail n (m + 1) c = dg (fun i => c ^ (i.val - (m + 1))) * weylUnit _ le := by
      rw [tail, weyl_dg']
      congr 2; funext i
      have := i.2
      rw [turn_val]; split_ifs with h1 h2
      · rw [Nat.sub_eq_zero_of_le h1.le, pow_zero]
      · omega
      · congr 1; omega
    have f2 : (torus n c)⁻¹ * weylUnit _ n.zero_le * transposeInverse₃ (up le (dg fun i => c ^ (m + 1 - i.val))) = blockScalarDiagonal n (c⁻¹ ^ (m + 1)) * weylUnit _ n.zero_le * (dg fun i => c ^ (i.val - (m + 1)))⁻¹ := by
      rw [embed_diagonal_eq_diagonal_dite, transposeInv_diag, diagonal_units_inv₂, mul_assoc, mul_assoc, weylUnit_mul_diag, weylUnit_mul_diag, torus, diagonal_units_inv₂, scalarUnit_eq_diagonal_const, ← mul_assoc, ← mul_assoc, diag_mul_diag₂, diag_mul_diag₂]
      congr 2; funext i
      have := i.2
      simp only [Pi.mul_apply, Pi.inv_apply, Fin.val_rev, inv_pow, ← mul_inv, ← pow_add]
      split_ifs with h1
      · rw [← pow_add]; congr 2; omega
      · rw [mul_one]; congr 2; omega
    rw [sharp_eq le, sharp_eq le, ← map_pow, ← h₁, ← mul_inv_eq_of_eq_mul (diagonalUnit_mul_rows_eq_rows_mul le c x), ← mul_assoc (up le h), ← mul_assoc (up le h),
      ← up_comm le _ fun i hi => by rw [Nat.sub_eq_zero_of_le hi.le, pow_zero]]
    show d.W _ = _
    congr 1
    rw [map_mul]
    simp only [transposeInv_mul, transposeInv_inv, transposeInv_diag, ← diagonal_units_inv₂, inv_inv]
    rw [mul_assoc, mul_assoc, f1]
    simp only [← mul_assoc, f2]
  have e2 : sharp (m + 1) (moved c d).W' (dg (fun i => c ^ (m + 1 - i.val)) * h) = Ω c⁻¹ ^ (m + 1) * sharp (m + 1) d.W' h := by
    rw [sharp_eq le_rfl, sharp_eq le_rfl, ← map_pow, ← h', transposeInv_mul, transposeInv_diag, ← mul_assoc, weylUnit_mul_diag]
    show d.W' _ = _
    congr 1
    simp only [← mul_assoc]
    rw [torus, diagonal_units_inv₂, diag_mul_diag₂, scalarUnit_eq_diagonal_const]
    congr 4; funext i
    have := i.2
    simp only [Pi.mul_apply, Pi.inv_apply, Fin.val_rev, inv_pow, ← mul_inv, ← pow_add]
    congr 2; omega
  rw [Datum.right, rowIntegral_eq _ le, rowIntegral_eq _ le, e2, lastRow_diagonalUnit_mul]
  simp only [e1]
  rw [integral_const_mul, integral_scale L _ fun x => sharp (m + 1) d.W (up le h * rows le x)]
  simp only [Fin.val_last, Nat.add_sub_cancel_left, pow_one, moved]
  ring

theorem moved_zeta [AdeleTopologyProperties K] (hC : L.Cells) (he : ‖e.val‖ < 1) (le : m + 1 ≤ n) (d : Datum v n (m + 1)) (c1 : Central ω d.W) (c2 : Central Ω d.W') {o} (ho : o ∈ KO v (m + 1)) {a b b' : ℂ} (a0 : a ≠ 0)
    (p4 : d.left le = a • (coset e 1).indicator 1) (p5 : ∀ h, rowIntegral L.μ (sharp (m + 1) d.W) h * sharp (m + 1) d.W' h * (if m + 1 = n then hat L.μ L.ψ d.Φ (c.val • lastRow₄ h) else 1) =
      a * b * b' / (√‖c.val‖ : ℂ) ^ ((m + 1) * ((n : ℤ) - (m + 1 : ℕ) - 1).natAbs) * (coset e o).indicator 1 h) : ∃ a ≠ (0 : ℂ), ∃ k : ℤ, ∀ s,
    zeta L.μ L.ϖ n ((moved c d).left le) s = a * qs v s ^ k ∧ zeta L.μ L.ϖ n ((moved c d).right L.μ L.ψ) (1 - s) =
      b * ((ω c ^ (m + 1) * Ω c ^ n)⁻¹ * b' * (‖c.val‖ : ℂ) ^ ((n * (m + 1) : ℕ) * (1 / 2 - s))) * (a * qs v s ^ k) := by
  obtain ⟨J, hJ⟩ := norm_zpow c
  obtain ⟨r, r0, hr⟩ := zeta_coset L hC he (m + 1)
  have q0 : (q v : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans one_lt_q).ne'
  have nrm : ∀ N : ℕ, ‖(c ^ N).val‖ = q v ^ (J * N) := fun N => by rw [Units.val_pow_eq_pow_val, norm_pow, hJ, _root_.zpow_mul, zpow_natCast]
  have z1 := hr n ((moved c d).left le) (fun i => c ^ (n - 1 - i.val)) (fun i => -(J * (n - 1 - i.val))) (Ω c ^ (n - (m + 1)) * a) 1 (one_mem _)
    (fun i => by rw [nrm, neg_neg]; congr 2; have := i.2; omega) fun h => by rw [moved_left le d c2, p4, mul_assoc]; rfl
  have z2 := hr n ((moved c d).right L.μ L.ψ) (fun i => c ^ (m + 1 - i.val)) (fun i => -(J * ((m + 1 : ℕ) - i.val))) _ o ho
    (fun i => by rw [nrm, neg_neg]; congr 2; have := i.2; omega) fun h => by rw [moved_right L le d c1 c2, p5 h, ← mul_assoc]
  have ne : ∀ η : (kv v)ˣ →* ℂ, η c ≠ 0 := fun η => ((Group.isUnit c).map η).ne_zero
  have split : ∀ s z : ℂ, qs v (s - z) = qs v (-z) * qs v s := fun s z => by
    rw [qs, qs, qs, ← cpow_add _ _ q0]; congr 1; ring
  refine ⟨(q v : ℂ) ^ twoRhoPairing (fun i : Fin (m + 1) => -(J * (n - 1 - i.val))) * (Ω c ^ (n - (m + 1)) * a) * r * qs v (-((n - (m + 1 : ℕ)) / 2)) ^ ∑ i : Fin (m + 1), -(J * (n - 1 - i.val)),
    ?_, ∑ i : Fin (m + 1), -(J * (n - 1 - i.val)), fun s => ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ q0) (mul_ne_zero (pow_ne_zero _ (ne _)) a0)) (ofReal_ne_zero.2 r0.ne'))
      (zpow_ne_zero _ (by simp [qs, q0]))
  · rw [mul_assoc _ (qs v _ ^ _), ← mul_zpow, ← split]
    refine ⟨z1 s, ?_⟩
    have P := powers le hJ s
    have inv : ∀ η : (kv v)ˣ →* ℂ, η c⁻¹ = (η c)⁻¹ := fun η => eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
    have C : ω c⁻¹ ^ (m + 1) * Ω c⁻¹ ^ (m + 1) = (ω c ^ (m + 1) * Ω c ^ n)⁻¹ * Ω c ^ (n - (m + 1)) := by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le le
      have := ne ω; have := ne Ω
      rw [inv, inv, Nat.add_sub_cancel_left, inv_pow, inv_pow, pow_add _ (m + 1)]
      field_simp
    rw [z2, twoRho_shift_invariant J _ (n - 1), C]
    generalize (ω c ^ (m + 1) * Ω c ^ n)⁻¹ = x
    generalize (√‖c.val‖ : ℂ) ^ ((m + 1) * ((n : ℤ) - (m + 1 : ℕ) - 1).natAbs) = y at P ⊢
    linear_combination ((q v : ℂ) ^ twoRhoPairing (fun i : Fin (m + 1) => -(J * (n - 1 - i.val))) * r * a * b * b' * x * Ω c ^ (n - (m + 1))) * P

end Stable
open Localised Stable

theorem s_stable (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h1 : St_cells K) (h2 : St_howe K) (h5 : St_localised K) : St_stable K := by
  intro v L n m le ω ω' W W' m0 hW hW' cW cW' W0 W0'
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨_, ⟨ρ, rfl⟩, one⟩ := exists_one W0
  obtain ⟨_, ⟨ρ', rfl⟩, one'⟩ := exists_one W0'
  obtain ⟨l, t, t0, sm⟩ := hW.act ρ
  obtain ⟨l', t', t0', sm'⟩ := hW'.act ρ'
  obtain ⟨ε, ε0, hε⟩ := h2 v L n t t0
  obtain ⟨ε', ε0', hε'⟩ := h2 v L.inv (m + 1) t' t0'
  refine ⟨min ε ε', lt_min ε0 ε0', fun χ c e hd he => ?_⟩
  obtain ⟨ν, hν⟩ := hε c e hd.1 (he.trans (min_le_left _ _))
  obtain ⟨ν', hν'⟩ := hε' c e hd.1 (he.trans (min_le_right _ _))
  obtain ⟨v1, hH⟩ := hν _ l sm
  obtain ⟨v1', hH'⟩ := hν' _ l' sm'
  rw [show L.inv.ψ.mulShift c = L.ψ.mulShift (-c) from AddChar.ext _ _ fun x => by
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply, neg_mul]; rfl] at hH'
  have cH := central_conj ((cW.act ρ).act ν) (torus n c) (torus n c)⁻¹
  have cH' := central_conj ((cW'.act ρ').act ν') (torus (m + 1) c) (torus (m + 1) c)⁻¹
  obtain ⟨ξ, Φ, o, ho, a, a0, p1, p2, p3, p4, p5⟩ := h5 v L n (m + 1) le c e χ ω' _ _ m0 hd hH hH' cH' (by simpa using v1.trans one) (by simpa using v1'.trans one')
  obtain ⟨a', a0', k, hk⟩ := moved_zeta L (ω := ω) (h1 v L) hd.1.1 le _ (fun z g => by have := cH z (g * ξ); rwa [← mul_assoc] at this) (central_twist cH') ho a0 p4 p5
  refine ⟨_, ⟨?_, ⟨fun h => χ (GeneralLinearGroup.det (torus (m + 1) c)⁻¹) * act ν' (act ρ' W') (h * (torus (m + 1) c)⁻¹),
    right_mem_translates (act_mem_translates ⟨_, rfl⟩ _) _ _, ?_⟩, ?_⟩, ?_, a', a0', k, fun s => ⟨(hk s).1, (hk s).2.trans ?_⟩⟩
  · convert right_mem_translates (act_mem_translates (W := W) ⟨ρ, rfl⟩ ν) 1 (tail n (m + 1) c * ξ * (torus n c)⁻¹) using 1
    funext g
    simp only [moved, one_mul, mul_assoc, mul_inv_cancel_left]
  · funext h
    simp only [moved, twist, mul_inv_cancel_left, map_mul]; ring
  · exact ⟨p1, p2⟩
  · exact moved_vanishes L p3
  · rw [Place.stable, Nat.cast_mul (α := kv v) n, MonoidHom.mul_apply, MonoidHom.pow_apply, mul_pow (ω' c), ← pow_mul', mul_assoc (ω c ^ _)]

end GeneralLinearForms.Pairs
