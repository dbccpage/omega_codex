import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.PieriRule
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.SphericalWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.ShintaniRecursionProof
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
open RamanujanBound.Change (upper simple Above upper_apply)
open GeneralLinearForms.Arcs.PieriHermiteIntegrals (tt)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {v : Pl k} {ϖ : (v.adicCompletion k)ˣ}

section
variable {R : Type} [CommRing R]
lemma uni_upper (y : Above n → R) : Uni (upper y) := fun a b h => by rw [upper_apply, dif_neg h.not_gt]

lemma upper_of {y : GL (Fin n) R} (h : Uni y) : ∃ z, y = upper z := ⟨fun p => y.val p.1.1 p.1.2, Units.ext <| Matrix.ext fun a b => by
  rw [upper_apply]
  by_cases l : a < b
  · rw [dif_pos l]
  · rw [dif_neg l, h a b (not_lt.1 l)]⟩

lemma sup_upper (y : Above n → R) : sup 0 (upper y) = simple y := by
  rw [sup, simple, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine (Finset.sum_bij (fun p _ => p.1) (fun p h => by simpa using h) (fun _ _ _ _ => Subtype.ext) (fun p h => ?_) fun p _ => ?_).symm
  · have : p.1.1 + 1 = p.2.1 := by simpa using h
    exact ⟨⟨p, by show p.1.1 < p.2.1; omega⟩, by simpa using this, rfl⟩
  · rw [upper_apply, dif_pos p.2]

lemma blockEmbedding_diagonal_zpow (h : n ≤ m) (t : Rˣ) (l : Fin n → ℤ) : up h (dg fun j => t ^ l j) = dg fun j => t ^ appendZeros m l j := by
  ext a b
  rw [((reductionTheory_matrix_holds R m).up n h _).2.2.2.2]
  simp only [dg, diagonal_apply, appendZeros, Fin.ext_iff]
  by_cases ha : a.1 < n <;> by_cases e : a.1 = b.1 <;> simp [ha, e]
  all_goals simp [← e, ha]
end

lemma unit_eq (hU : IsUnramifiedCharacterOff 1 ({v}ᶜ : Set (Pl k))) {y x : AdicGeneralLinear v m} (hy : Uni y) (hx : x ∈ KO v m) : unit v (KO v m) (y * x) = psi (ev v (sup 0 y)) := by
  have M := reductionTheory_matrix_holds (v.adicCompletion k) m
  have e : ∃ z, Uni z ∧ z⁻¹ * (y * x) ∈ (KO v m : Set _) := ⟨y, hy, by simpa using hx⟩
  rw [unit, dif_pos e]
  obtain ⟨a, b⟩ := e.choose_spec
  set z := e.choose
  have u : Uni (z⁻¹ * y) := (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.qs 0).2.2 _ ((M.z0 _).1.1 a)) ((M.z0 _).1.1 hy))
  have c : z⁻¹ * y ∈ KO v m := by simpa [mul_assoc] using mul_mem b (inv_mem hx)
  have := M.sup 0 _ _ a u
  rw [mul_inv_cancel_left] at this
  rw [this]
  exact ((ps v).map_add_eq_mul _ _ |>.trans (by rw [ps_int hU _ (sup_int _ fun i j _ => (mem_integralGL_iff_valuation_le.1 c i j).1), mul_one]; rfl)).symm

lemma apply_diagonal_zpow_eq_tt {f : AdicGeneralLinear v m → ℂ} (hK : ∀ x ∈ KO v m, ∀ g, f (g * x) = f g) (h : Unif v ϖ) (l : Fin m → ℤ) : f (dg fun j => ϖ ^ l j) = f (tt v l) := by
  set π := GaussianFoundations.Ideles.fin v (GaussianFoundations.Ideles.primeIdele v)
  have e : tt v l = dg fun j => π ^ l j := Units.ext (RamanujanBound.Lat.torus_val _)
  have n : ∀ j, ‖((π ^ l j)⁻¹ * ϖ ^ l j).val‖ = 1 := fun j => by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, Arcs.PieriHermiteIntegrals.norm_primeIdele_zpow, norm_unif h]
    exact inv_mul_cancel₀ (zpow_pos (one_pos.trans (one_lt_q v)) _).ne'
  rw [e, ← hK (dg fun j => (π ^ l j)⁻¹ * ϖ ^ l j) _ (dg fun j => π ^ l j), ← diagonalUnits_mul₆]
  · congr 2
    exact funext fun j => (mul_inv_cancel_left _ _).symm
  · refine ((adelicAnalysis_aux_three_holds k m).ko v _).2 fun a b => ?_
    simp only [dg, diagonal_apply]
    split_ifs
    · rw [Units.val_inv_eq_inv_val, norm_inv, n]; simp
    · simp

lemma prod_zpow_eq {K ι : Type} [Field K] {Q : K} (h : Q ≠ 0) (s : Finset ι) (e : ι → ℤ) : ∏ a ∈ s, Q ^ e a = Q ^ ∑ a ∈ s, e a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ h]

variable (h : n + 1 < m) {p : AdicGeneralLinear v m → ℂ}
lemma wv_diagonal_zpow (hK : ∀ x ∈ KO v m, ∀ g, p (g * x) = p g) (hϖ : Unif v ϖ) (l : Fin (n + 1) → ℤ) :
    wv v h p (dg fun j => ϖ ^ l j) = (√(q v) : ℂ) ^ ((2 * (m + 1) - n) * ∑ j, l j) * p (tt v (appendZeros m l)) := by
  have q0 := one_pos.trans (one_lt_q v)
  rw [wv, blockEmbedding_diagonal_zpow, apply_diagonal_zpow_eq_tt hK hϖ, ← Complex.ofReal_zpow]
  congr 2
  simp only [dg, det_diagonal, norm_prod, norm_unif hϖ]
  rw [prod_zpow_eq q0.ne', Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le, Finset.sum_neg_distrib]
  congr 1
  push_cast
  ring

lemma isLocalWhittakerFunction_restrictedWhittaker (w : IsLocalWhittakerFunction v p) : IsLocalWhittakerFunction v (wv v h p) := fun y g hy => by
  have M := reductionTheory_matrix_holds (v.adicCompletion k)
  have U := (M m).up _ h.le y
  have d : y.val.det = 1 := congrArg Units.val (((M _).z0 y).2.2.2.2.2.2 hy)
  rw [wv, wv, map_mul, w _ _ (((M m).z0 _).1.2 ((U.2.1 0 (by omega)).2 (((M _).z0 _).1.1 hy))), U.2.2.2.1, Units.val_mul, det_mul, d, one_mul]
  ring

lemma blockEmbedding_mem_maximalCompact₃ (h : n ≤ m) {x : AdicGeneralLinear v n} (hx : x ∈ KO v n) : up h x ∈ KO v m := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨up h z, ((reductionTheory_matrix_holds _ m).map _ _).2.1 _ h z⟩

lemma restrictedWhittaker_mul_maximalCompact (hK : ∀ x ∈ KO v m, ∀ g, p (g * x) = p g) : ∀ x ∈ KO v (n + 1), ∀ g, wv v h p (g * x) = wv v h p g := fun x hx g => by
  rw [wv, wv, map_mul, hK _ (blockEmbedding_mem_maximalCompact₃ _ hx), Units.val_mul, det_mul, norm_mul, (Arcs.RecursiveChain.mem_max.1 hx).2, mul_one]

end GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow

namespace GeneralLinearForms.Steinberg
open HeckeEigenfunctionLastRow GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Arcs.PieriHermiteIntegrals
open RamanujanBound.Change (upper simple)

theorem steinbergHeckeEigenfunction_holds (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : SteinbergHeckeEigenfunction k := by
  intro v n m h a p hU p0 hp
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hh : Arcs.St_haar k := Arcs.s_haar
  have s : RamanujanBound.Change.SelfDual (ps v) := ps_dual hU
  have h0 : ∀ y, ∀ κ ∈ KO v (M + 1), p 0 (upper y * κ) = ps v (simple y) := fun y κ m => by
    rw [p0, unit_eq hU (uni_upper y) m, sup_upper]; rfl
  have h' : ∀ g, p 0 g ≠ 0 → ∃ y, ∃ κ ∈ KO v (M + 1), g = upper y * κ := fun g e => by
    rw [p0, unit] at e
    obtain ⟨⟨y, hy, m⟩, -⟩ := dite_ne_right_iff.1 e
    obtain ⟨z, rfl⟩ := upper_of hy
    exact ⟨z, _, m, by simp⟩
  have hp' : ∀ i, p (i + 1) = step (a i / q v ^ (M + 1 + 1)) (p i) := fun i => funext (hp i)
  have w := wh hh h0 h' hp' n
  have hK : ∀ x ∈ KO v (M + 1), ∀ g, p n (g * x) = p n g := fun x m g => w.right g x m
  have hW : Steinberg.IsLocalWhittakerFunction v (p n) := fun y g hy => by
    obtain ⟨z, rfl⟩ := upper_of hy
    rw [w.left, sup_upper]; rfl
  set Q : ℂ := ((√(q v) : ℝ) : ℂ) with hQ
  have q0 := one_pos.trans (one_lt_q v)
  have Q0 : Q ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 q0).ne'
  have Q2 : ((q v : ℝ) : ℂ) = Q ^ 2 := by rw [hQ, ← Complex.ofReal_pow, Real.sq_sqrt q0.le]
  have hu : ∀ i j : ℕ, Q ^ (2 * (M + 1 + 1) - 2 * j : ℤ) * ((GaussianFoundations.Ideles.pnorm v : ℂ) ^ j * (a i / q v ^ (M + 1 + 1))) = a i := fun i j => by
    rw [show (GaussianFoundations.Ideles.pnorm v : ℂ) = Q ^ 2 from Q2, Q2, zpow_sub₀ Q0]
    norm_cast
    field_simp
    ring
  refine ⟨hK, at_one hh s h0 h' hp' n (by omega), fun g e => ?_, fun ϖ hϖ r => ?_,
    eq1 hU (isLocalWhittakerFunction_restrictedWhittaker h hW) (restrictedWhittaker_mul_maximalCompact h hK) fun ϖ hϖ i l l0 la => ?_⟩
  · obtain ⟨⟨ϖ, hϖ⟩, -⟩ := s_Ve_uniformiserAndDetCompatibility k 1 v
    obtain ⟨l, ⟨y, x, hy, hx, rfl⟩, -⟩ := everyPlace_iwa_holds k v (M + 1) ϖ hϖ g
    rw [hK x hx, hW y _ hy, apply_diagonal_zpow_eq_tt hK hϖ] at e
    rw [norm_lastRow_iwasawa hy hx, (shape hh s h0 h' hp' n l (right_ne_zero_of_mul e)).2 _ (by simp; omega)]
    simp
  · have e : (blockScalarDiagonal n (ϖ ^ r) : AdicGeneralLinear v (n + 1)) = dg fun j => ϖ ^ (if j.1 < n then (r : ℤ) else 0) := by
      rw [(reductionTheory_matrix_holds _ _).dg.2.2.1]
      congr 1
      funext j
      split_ifs <;> simp
    have e' : appendZeros (M + 1) (fun j : Fin (n + 1) => if j.1 < n then (r : ℤ) else 0) = fun j => if j.1 < n then (r : ℤ) else 0 := by
      funext j
      simp only [appendZeros]
      split_ifs <;> first | rfl | omega
    have g : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 * (M + 1 + 1) - 2 * j : ℤ) = (2 * (M + 1 + 1) - n) * n + n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [e, wv_diagonal_zpow h hK hϖ, e', value hh s h0 h' hp' n (by omega), Fin.sum_univ_castSucc, ← Finset.range_val, Finset.prod_map_val,
      ← Finset.prod_congr rfl fun i _ => hu i i, Finset.prod_mul_distrib (f := fun j : ℕ => Q ^ (2 * (M + 1 + 1) - 2 * j : ℤ)), prod_zpow_eq Q0, g, zpow_add₀ Q0,
      zpow_natCast, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ Q0), mul_pow, ← zpow_natCast (Q ^ _), ← _root_.zpow_mul]
    simp [mul_assoc, hQ]
  · rw [wv_diagonal_zpow h hK hϖ, mul_left_comm, ← pieri_pad hh s h0 h' hp' (u := fun j => Q ^ (2 * (M + 1 + 1) - 2 * j.1 : ℤ)) (fun i j => hu i j) n (n + 1)
      (by omega) h.le l0 la, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [wv_diagonal_zpow h hK hϖ, prod_zpow_eq Q0, ← mul_assoc, ← mul_assoc, ← zpow_add₀ Q0, ← zpow_add₀ Q0]
    congr 2
    rw [twoRhoPairing, Finset.sum_add_distrib, mul_add, add_left_comm, Finset.mul_sum _ fun j => if j ∈ I then 1 else 0, ← Finset.sum_add_distrib]
    simp only [← add_mul]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp

end GeneralLinearForms.Steinberg
