import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part44
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H
open scoped Pointwise Classical
variable {p : ℕ} {X : S.CharPTower p}
theorem mul_zpow_mem_iff_of_two_parameters {W : ValuationSubring X.E} {s s' a : X.E} (h : X.IsParameterAtPlace W s) (h' : X.IsParameterAtPlace W s') (j : ℤ) : a * s ^ j ∈ W ↔ a * s' ^ j ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_mul, map_mul, map_zpow₀, map_zpow₀, valuation_eq_of_extendsImageOnConstants h h']
theorem mul_zpow_mem_of_le₂ {W : ValuationSubring X.E} {s a : X.E} (h : X.IsParameterAtPlace W s) {n m : ℤ} (u : a * s ^ n ∈ W) (l : n ≤ m) : a * s ^ m ∈ W := by
  have : a * s ^ m = a * s ^ n * s ^ (m - n) := by rw [mul_assoc, ← zpow_add₀ (p5_s0 h), add_sub_cancel]
  rw [this]
  exact mul_mem u ((W.valuation_le_one_iff _).1 (by rw [map_zpow₀]; exact x3_p1 h.2.2.1 (by omega)))
theorem eq_const_of_fixed_of_twoPoles (p1 : P1) (p2 : P2) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (V : OpenSubgroup X.F) (p3 : p ≠ 2) (nV : V.toSubgroup.Normal) {g : X.F} (gV : g ∉ V) {Q : Type} {W : Q → ValuationSubring X.E}
    (ds : PlacesInDistinctOrbits X V W) (cov : ∀ U, ¬ PlaceCondition X V W U) {s : Q → X.E} (pa : ∀ q, X.IsParameterAtPlace (W q) (s q)) {f : X.E} (ff : X.IsFixedBySubgroup₆ V f) {y z : Q} (h : functionPolesBoundedBy W s f (Pi.single y 1 + Pi.single z 1)) :
    ∃ c, f = algebraMap X.k X.E c := by
  obtain ⟨K, r, hL, n, hK, n2, -, ⟨m, mM, mli⟩, hc, -, rm, RS⟩ := exists_level_riemann_inequality_and_residue_zero p1 hp ok V ds cov pa
  have dq := ok.2.2.2.2.2.1
  have fr := ok.2.2.2.2.2.2.2.1
  have mK : ∀ μ ∈ X.M V, μ ∈ K ∧ formPolesBoundedBy W s (fun q => X.d (s q)) μ 0 := fun μ o => ⟨(hK μ).2 (fixed_and_smul_mem_forms ok o).1, fun q => by simpa using o.2 (W q) (s q) (pa q)⟩
  have bp : ∀ q, ∃ μ ∈ K, formPolesBoundedBy W s (fun q => X.d (s q)) μ 0 ∧ (W q).valuation (μ / X.d (s q)) = 1 := fun q => by
    obtain ⟨μ, o, u⟩ := (p2 p X V hp ok).2.2 (W q) (s q) (pa q)
    exact ⟨μ, (mK μ o).1, (mK μ o).2, u⟩
  have δ0 : ∀ q, X.d (s q) ≠ 0 := fun q o => by
    obtain ⟨μ, -, -, u⟩ := bp q
    simp [o] at u
  have sK : ∀ q, s q ∈ K := fun q => (hK _).2 fun γ _ => (pa q).2.1 γ trivial
  have δK : ∀ q, X.d (s q) ∈ K := fun q => (hK _).2 fun γ _ => by rw [← dq, (pa q).2.1 γ trivial]
  have dg : ∀ a ∈ K, a ≠ 0 → ∃ A : Q →₀ ℤ, (∀ q, (W q).valuation a = (W q).valuation (s q) ^ A q) ∧ A.degree = 0 := fun a aK a0 => by
    obtain ⟨A, e⟩ := exists_finsupp_order_of_fixed p1 hp ok V ds cov a0 ((hK a).1 aK)
    exact ⟨A, fun q => e q _ (pa q), degree_principal_divisor_eq_zero_of_valuation hL hc rm aK a0 fun q => e q _ (pa q)⟩
  have fo : ∀ q, ∀ a ∈ K, a ≠ 0 → ∃ n : ℕ, a⁻¹ * s q ^ n ∈ W q := fun q a aK a0 => by
    obtain ⟨A, e, -⟩ := dg a aK a0
    refine ⟨(A q).toNat, ?_⟩
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, map_pow, e q, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (l1_ne (pa q))]
    exact x3_p1 (pa q).2.2.1 (by have := Int.self_le_toNat (A q); omega)
  have li : ∀ a b : X.k, a • m ⟨0, by omega⟩ + b • m ⟨1, by omega⟩ = 0 → a = 0 ∧ b = 0 := by
    have := mli.comp ![(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩] (by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff])
    rw [show m ∘ ![(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩] = ![m ⟨0, by omega⟩, m ⟨1, by omega⟩] by funext i; fin_cases i <;> rfl] at this
    exact LinearIndependent.pair_iff.1 this
  have sq : g * g ∉ V := fun o => gV (by
    obtain ⟨e, he⟩ := ok.2.1 V
    obtain ⟨t, ht⟩ := (hp.odd_of_ne_two p3).pow (n := e)
    have a := V.toSubgroup.pow_index_mem g
    rw [he, ht, pow_succ, pow_mul, pow_two] at a
    have := mul_mem (inv_mem (pow_mem o t)) a
    rwa [inv_mul_cancel_left] at this)
  have ex : ∀ (h : X.F) (q : Q), ∃ q', ∃ γ ∈ V, γ • W q' = h • W q := fun h q => by
    by_contra o
    exact cov (h • W q) ⟨place_smul_group_element h (ds q).1, fun i γ u e => o ⟨i, γ, u, e⟩⟩
  choose N γN γV hN using ex
  have nn : ∀ h q, N h⁻¹ (N h q) = q := fun h q => (ds _).2 _ (h⁻¹ * γN h q * h * γN h⁻¹ (N h q)) (mul_mem (nV.conj_mem' _ (γV h q) h) (γV _ _)) (by
    rw [mul_smul, hN, mul_smul, mul_smul, smul_inv_smul, hN, inv_smul_smul])
  let σ : Equiv.Perm Q := ⟨N g⁻¹, N g, fun q => by simpa using nn g⁻¹ q, fun q => nn g q⟩
  refine eq_const_of_twoPoles_of_no_short_cycles (δ := fun q => X.d (s q)) hL RS hc bp fo δK δ0 (mK _ (mM _)).1 (mK _ (mM _)).1 (mK _ (mM _)).2 (mK _ (mM _)).2 li dg (MulSemiringAction.toAlgHom X.k X.E g)
    (fun a aK => (hK _).2 fun γ u => ?_) σ (fun a aK q j => ?_) (fun q e => ?_) (fun q e => ?_) ((hK f).2 ff) h
  · change γ • g • a = g • a
    rw [← mul_smul, show γ * g = g * (g⁻¹ * γ * g) by group, mul_smul, (hK a).1 aK _ (nV.conj_mem' γ u g)]
  · have sp : X.IsParameterAtPlace (W (N g⁻¹ q)) (s q) := by
      have := extendsImageOnConstants_smul (γN g⁻¹ q)⁻¹ (hN g⁻¹ q ▸ extendsImageOnConstants_smul g⁻¹ (pa q))
      rwa [inv_smul_smul] at this
    have e1 : g • (a * s q ^ j) = g • a * s q ^ j := by
      have := map_mul (MulSemiringAction.toAlgHom X.k X.E g) a (s q ^ j)
      rw [map_zpow₀] at this
      simpa only [MulSemiringAction.toAlgHom_apply, (pa q).2.1 g trivial] using this
    change g • a * s q ^ j ∈ W q ↔ a * s (N g⁻¹ q) ^ j ∈ W (N g⁻¹ q)
    rw [← mul_zpow_mem_iff_of_two_parameters sp (pa _) j, ← p2_mem ((hK _).1 (mul_mem aK (zpow_mem (sK q) j))) (γV g⁻¹ q), hN, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, e1]
  · replace e : N g⁻¹ q = q := e
    have t := hN g⁻¹ q
    rw [e] at t
    have := fr (W q) (g * γN g⁻¹ q) (ds q).1 (by rw [mul_smul, t, smul_inv_smul])
    exact gV (eq_inv_of_mul_eq_one_left this ▸ inv_mem (γV g⁻¹ q))
  · replace e : N g⁻¹ (N g⁻¹ q) = q := e
    have t1 := hN g⁻¹ q
    have t2 := hN g⁻¹ (N g⁻¹ q)
    rw [e] at t2
    have := fr (W q) (g * γN g⁻¹ q * g * γN g⁻¹ (N g⁻¹ q)) (ds q).1 (by rw [mul_smul, t2, mul_smul, smul_inv_smul, mul_smul, t1, smul_inv_smul])
    refine sq ?_
    rw [show g * g = (g⁻¹ * γN g⁻¹ q * g * γN g⁻¹ (N g⁻¹ q))⁻¹ by
      rw [eq_inv_iff_mul_eq_one, ← this]; group]
    exact inv_mem (mul_mem (nV.conj_mem' _ (γV _ _) g) (γV _ _))
end ProPGrothendieck.CurveTowers.W
