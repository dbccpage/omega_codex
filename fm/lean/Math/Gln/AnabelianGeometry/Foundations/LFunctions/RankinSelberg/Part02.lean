import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.WhittakerOnTorus
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {sq : Om} {pi : P ka K → Kˣ} {S : Finset (P ka K)} {m : ℕ} {A A' : Sat ka K Om} {N : B.HDiv ka K} {φ W φ' W' : Fam ka K (k + 1) → Om}

def IsIntegralLastRowFamily (pi : P ka K → Kˣ) (S : Finset (P ka K)) (m : ℕ) (y : PlaceIndexedVector ka K (Fin (k + 1))) : Prop :=
  ∀ V : P ka K, IsHoweGroupLastRow V.1 (pi V) (if V ∈ S then m else 0) fun b => y b V

theorem isIntegralLastRowFamily_rv_mul_iff (hpi : ∀ V, B.IsUnif V (pi V : K)) (y : Fin (k + 1) → K) (g : Fam ka K (k + 1)) {h : Fam ka K (k + 1)}
    (a : ∀ V : P ka K, Lo.InHoweSubgroup V.1 (pi V) (if V ∈ S then m else 0) (h V) ∧ Lo.InHoweSubgroup V.1 (pi V) (if V ∈ S then m else 0) (h V)⁻¹) :
    IsIntegralLastRowFamily pi S m (rv y (g * h)) ↔ IsIntegralLastRowFamily pi S m (rv y g) := by
  refine forall_congr' fun V => ?_
  have := lastRow_vecMul_iff (hpi V) (Matrix.vecMul y (g V).val) (a V).1 (a V).2
  rw [Matrix.vecMul_vecMul] at this
  exact this

theorem isHoweGroupLastRow_lastRowVector (O : ValuationSubring K) (π : Kˣ) (m : ℕ) : IsHoweGroupLastRow O π m (LastRowVector k K) := fun b => by simp [Lo.IsDivisibleByUniformizerPow]

theorem exists_fourier_lastRow_indicator_ne_zero (po : AdelicPoissonSummation₂) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hN : ∀ V, ((if V ∈ S then m else 0 : ℕ) : ℤ) + 2 * (if V ∈ S then m else 0 : ℕ) * k ≤ N V) :
    ∃ Φ' : PlaceIndexedVector ka K (Fin (k + 1)) → Om, FT om ψ gen (fun y => if IsIntegralLastRowFamily pi S m y then 1 else 0) Φ' ∧ Φ' 0 ≠ 0 := by
  have := fr.1
  have := fr.2.2.1
  have bd : ∀ b : Fin (k + 1), (0 : ℤ) ≤ (k : ℤ) - (b : ℕ) ∧ (k : ℤ) - (b : ℕ) ≤ k := fun b => by have := b.2; omega
  have key : ∀ y u : PlaceIndexedVector ka K (Fin (k + 1)), InV (-N) u → IsIntegralLastRowFamily pi S m y → IsIntegralLastRowFamily pi S m (y + u) := fun y u hu hy V b => by
    have h1 : Lo.IsDivisibleByUniformizerPow V.1 (pi V) (u b V) (N V) := dv_iff_valuation_le_zpow.2 (by simpa using hu b V _ (hpi V))
    have := uniformizer_pow_divisible_add (hy V b) (uniformizer_pow_divisible_mono (hpi V) h1 (le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (bd b).2 (by positivity)) _) (hN V)))
    convert this using 1
    simp only [Pi.add_apply]; ring
  obtain ⟨Φ', h⟩ := (po ka K Om gen K0 om ψ k fr (Fin (k + 1)) (fun y => if IsIntegralLastRowFamily pi S m y then 1 else 0)).1 0 (-N) (fun y hy b V t _ => by
      have hy : IsIntegralLastRowFamily pi S m y := by simpa using hy
      have h1 := uniformizer_pow_divisible_mono (hpi V) (hy V b) (l := 0) (by have := (bd b).1; positivity)
      have h2 : Lo.IsDivisibleByUniformizerPow V.1 (pi V) (LastRowVector k K b) 0 := by
        by_cases hb : b = Fin.last k <;> simp [Lo.IsDivisibleByUniformizerPow, LastRowVector, hb]
      simpa using dv_iff_valuation_le_zpow.1 (uniformizer_pow_divisible_add h1 h2))
    fun y u hu => if_congr ⟨fun H => by simpa using key _ (-u) (fun b => neg_mem (hu b)) H, key y u hu⟩ rfl rfl
  exact ⟨Φ', h, fourierTransform_indicator_zero_ne_zero h (e := cV (LastRowVector k K)) fun V => isHoweGroupLastRow_lastRowVector _ _ _⟩

theorem whittaker_product_torus_eq_mul_finprod (sw : ShintaniFormulaPlacewise) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (fr' : IsGlobalCharacterFrame ka K Om gen K0 om ψ⁻¹) (hsq : sq ^ 2 = Nat.card ka) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hK : ∀ z ∈ S, K0 z = 0) (G : IsHoweTypeEigenform om ψ sq pi S m A N φ W) (G' : IsHoweTypeEigenform om ψ⁻¹ sq pi S m A' N φ' W')
    {s s' : P ka K → (Fin (k + 1) → ℤ) → Om} (hs : ∀ V, V ∉ S → SymmetricFunctionAlgebra.IsSch (A V) (s V)) (hs' : ∀ V, V ∉ S → SymmetricFunctionAlgebra.IsSch (A' V) (s' V))
    (E : Fin (k + 1) → B.HDiv ka K) (hE : ∀ i, ∀ z ∈ S, E i z = 0) :
    (Nat.card ka : Om) ^ de (t0 k K0 + E) * (W (tp pi (t0 k K0 + E)) * W' (tp pi (t0 k K0 + E)) *
      if IsIntegralLastRowFamily pi S m (rv (LastRowVector k K) (tp pi (t0 k K0 + E))) then 1 else 0) =
    (Nat.card ka : Om) ^ de (t0 k K0) * W (tp pi (t0 k K0)) * W' (tp pi (t0 k K0)) *
      if ∀ i, 0 ≤ E i then ∏ᶠ (V) (_ : V ∉ S), s V (fun i => E i V) * s' V (fun i => E i V) else 0 := by
  have := fr.1
  have := fr.2.2.1
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  set T := Finset.univ.biUnion fun i => (E i).support with hT
  have t1 : ∀ V ∈ T, V ∉ S := fun V hV H => by simp [hT, hE _ V H] at hV
  have t2 : ∀ i V, V ∉ T → E i V = 0 := fun i V hV => by simp [hT] at hV; exact hV i
  have e1 : IsIntegralLastRowFamily pi S m (rv (LastRowVector k K) (tp pi (t0 k K0 + E))) ↔ 0 ≤ E (Fin.last k) := by
    refine forall_congr' fun V => ?_
    show IsHoweGroupLastRow _ _ _ (Matrix.vecMul (LastRowVector k K) (Lo.pw (pi V) fun i => (t0 k K0 + E) i V).val) ↔ 0 ≤ E (Fin.last k) V
    split_ifs with H
    · rw [torusPow_eq_one_of_forall_eq_zero _ fun i => by simp [t0, hK V H, hE i V H], hE _ V H]
      simpa using isHoweGroupLastRow_lastRowVector _ _ _
    · rw [isHoweGroupLastRow_torusPow_iff (hpi V)]; simp [t0]
  have e2 : ∏ᶠ (V) (_ : V ∉ S), s V (fun i => E i V) * s' V (fun i => E i V) = ∏ V ∈ T, s V (fun i => E i V) * s' V (fun i => E i V) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := T)]
    · exact Finset.prod_congr rfl fun V hV => by rw [finprod_eq_if, if_pos (t1 V hV)]
    · intro V hV
      by_contra H
      apply hV
      have : (fun i => E i V) = 0 := funext fun i => t2 i V H
      simp only [this]
      rw [finprod_eq_if]
      exact ite_eq_right_iff.2 fun h => by rw [(hs V h).1, (hs' V h).1, mul_one]
  have e3 : (Nat.card ka : Om) ^ de E * sq ^ (-de E) * sq ^ (-de E) = 1 := by
    rw [mul_assoc, ← mul_zpow, ← pow_two, hsq, ← zpow_add₀ q0]; simp
  rw [whittaker_tp_add_eq_prod_mul sw fr hsq hpi G.2.2.1 G.2.1 hs T t1 E t2, whittaker_tp_add_eq_prod_mul sw fr' hsq hpi G'.2.2.1 G'.2.1 hs' T t1 E t2, e2, modulus_degree_add, zpow_add₀ q0,
    Finset.prod_mul_distrib]
  by_cases H : ∀ i, 0 ≤ E i
  · rw [if_pos H, if_pos (e1.2 (H _))]
    linear_combination ((Nat.card ka : Om) ^ de (t0 k K0) * W (tp pi (t0 k K0)) * W' (tp pi (t0 k K0)) *
      (∏ V ∈ T, s V fun i => E i V) * ∏ V ∈ T, s' V fun i => E i V) * e3
  · rw [if_neg H]
    split_ifs with H'
    · have : ∃ V ∈ T, ¬ SymmetricFunctionAlgebra.Dom fun i => E i V := by
        by_contra C
        push Not at C
        refine H fun i V => ?_
        by_cases hV : V ∈ T
        · exact le_trans (e1.1 H' V) (C V hV (Fin.le_last i))
        · exact (t2 i V hV).ge
      obtain ⟨V, hV, C⟩ := this
      rw [Finset.prod_eq_zero hV ((hs V (t1 V hV)).2.1 _ C)]
      simp
    · simp

theorem rankinSelberg_of_schurFunctionExistsUnique : DoubleCosetMass.M0 → SymmetricFunctionAlgebra.SchurFunctionExistsUnique → G0 → G1 → AdelicPoissonSummation₂ → CuspFormsFiniteSupport → WhittakerFunctionUniqueness₂ → Four → CuspFormTwistsAndAdjoints →
    ThetaSeriesUnfolding → ThetaSeriesTransformation → LC → ShintaniFormulaPlacewise → FormDeterminedByMirabolicWhittaker → EulerProductRankinSelbergExpansion → Lo.HoweSubgroupProperties → DoubleCosetMass.MassLevelChange → R1 := by
  intro hM sx g0 g1 po fs wu fo tw ue th lc sw ln eu hl lv ka K Om _ _ _ _ gen K0 om ψ k fr sq pi S A A' m N φ φ' hsq hpi ⟨z₀, hz₀⟩ hK hm hE hE' hH hH' au
  have := fr.1
  have := fr.2.2.1
  have q0 : (Nat.card ka : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have fr' : IsGlobalCharacterFrame ka K Om gen K0 om ψ⁻¹ := ⟨fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, fr.2.2.2.2.1, inv_ne_one.2 fr.2.2.2.2.2⟩
  have ci : ∀ x, ψ x * ψ⁻¹ x = 1 := fun x => by rw [← AddChar.mul_apply, mul_inv_cancel, AddChar.one_apply]
  obtain ⟨N₁, W, p1, o1, G⟩ := exists_isHoweTypeEigenform_translate g0 g1 wu fo tw hl fr hsq hpi hm hE hH
  obtain ⟨N₂, W', p2, o2, G'⟩ := exists_isHoweTypeEigenform_translate g0 g1 wu fo tw hl fr' hsq hpi hm hE' hH'
  obtain ⟨N', l1, l2, o, hN⟩ : ∃ N' : B.HDiv ka K, N₁ ≤ N' ∧ N₂ ≤ N' ∧ (∀ V, V ∉ S → N' V = 0) ∧
      ∀ V, ((if V ∈ S then m else 0 : ℕ) : ℤ) + 2 * (if V ∈ S then m else 0 : ℕ) * k ≤ N' V := by
    let M : B.HDiv ka K := Finsupp.onFinset S (fun V => ((if V ∈ S then m else 0 : ℕ) : ℤ) + 2 * (if V ∈ S then m else 0 : ℕ) * k)
      fun V hV => by by_contra H; simp [H] at hV
    have pM : 0 ≤ M := fun V => by show (0 : ℤ) ≤ _ + _; positivity
    exact ⟨N₁ + N₂ + M, le_add_of_le_of_nonneg (le_add_of_nonneg_right p2) pM, le_add_of_le_of_nonneg (le_add_of_nonneg_left p1) pM,
      fun V hV => by simp [M, o1 V hV, o2 V hV, hV], (le_add_of_nonneg_left (add_nonneg p1 p2) : M ≤ _)⟩
  replace G := G N' l1 o
  replace G' := G' N' l2 o
  have p' := p1.trans l1
  obtain ⟨ga, -, gc⟩ := g0 ka K Om gen K0 om ψ (k + 1) fr
  have ad : IsAdelicFamily (HoweTorusElement (k + 1) pi S m) := ad_howeTorusElement
  have a1 : IsAdelicFamily (1 : Fam ka K (k + 1)) := ad_of_forall_mem_Kx fun _ => one_mem _
  generalize HoweTorusElement (k + 1) pi S m = δ at G G' ad
  obtain ⟨e, he⟩ := (ga δ δ ad ad).2.1.exists
  obtain ⟨-, N₃, l3, -, h3⟩ := (gc N au.1).2.2.1 δ ad
  have p3 := au.1.trans l3
  obtain ⟨N₀, cf, -⟩ := hE
  obtain ⟨c1, z1, e1⟩ := degreeClassIntegral_translate hM lv g0 fr au (finiteSupport_degree_part_cusp_mul_invariant g0 fs fr ⟨cf.1, cf.2.1, cf.2.2.1, cf.2.2.2.2⟩ au) ad he (add_nonneg p3 p')
    fun h hh => h3 h (kn_of_le p3 (le_add_of_nonneg_right p') hh)
  have au' : IsLeftRightInvariantOfLevel ⊤ N' ((fun g => φ (g * δ)) * fun g => φ' (g * δ)) :=
    ⟨p', fun g hg γ hγ h hh => congrArg₂ (· * ·) (G.2.2.1.1.2 g hg γ hγ h hh) (G'.2.2.1.1.2 g hg γ hγ h hh)⟩
  obtain ⟨c2, z2, e2⟩ := degreeClassIntegral_translate hM lv g0 fr au' (finiteSupport_degree_part_cusp_mul_invariant g0 fs fr G.1 au') a1 (e := 0) (by simpa using (ga δ δ ad ad).2.2 _ _ he he) (add_nonneg p3 p')
    fun h hh => by simpa using kn_of_le p' (le_add_of_nonneg_left p3) hh
  simp only [mul_one, add_zero] at e2
  obtain ⟨Φ', ft, z3⟩ := exists_fourier_lastRow_indicator_ne_zero (k := k) po fr hpi hN
  have c1' : cst (1 : GL (Fin (k + 1)) K) = (1 : Fam ka K (k + 1)) := rfl
  have pk : ∀ y g h, IsInPrincipalCongruenceLevel N' h → (IsIntegralLastRowFamily pi S m (rv y (g * h)) ↔ IsIntegralLastRowFamily (k := k) pi S m (rv y g)) := fun y g h hh =>
    isIntegralLastRowFamily_rv_mul_iff hpi y g fun V => ⟨hm_of_cong_of_le (hpi V) (hN V) (hh V), hm_of_cong_of_le (hpi V) (hN V) (((gc _ p').1 _).1 (inv_mem (((gc _ p').1 _).2 hh)) V)⟩
  have aΦ : ∀ y : Fin (k + 1) → K, IsLeftRightInvariantOfLevel ⊥ N' fun g => (if IsIntegralLastRowFamily pi S m (rv y g) then 1 else 0 : Om) := fun y =>
    ⟨p', fun g _ γ hγ h hh => by simp only [Subgroup.mem_bot.1 hγ, c1', one_mul, pk y g h hh]⟩
  obtain ⟨c3, z4, e3⟩ := ue ka K Om gen K0 om ψ k fr
  obtain ⟨d₀, e4⟩ := th ka K Om gen K0 om ψ k fr N' _ _ ft aΦ
  obtain ⟨c5, z5, e5⟩ := lc ka K Om gen K0 om ψ k fr pi S m N' hpi hm ⟨p', by simp⟩ o fun z hz h hh =>
    hm_of_cong_of_le (hpi z) (by simpa [hz] using hN z) hh
  choose! s hs using fun V (hV : V ∉ S) => (sx Om _ _ (G.2.2.1.2 V hV).2.2.1 (G.2.2.1.2 V hV).2.1).exists
  choose! s' hs' using fun V (hV : V ∉ S) => (sx Om _ _ (G'.2.2.1.2 V hV).2.2.1 (G'.2.2.1.2 V hV).2.1).exists
  have w0 := whittaker_ne_zero_at_base_torus g1 ln hl fr hsq hpi hK hm G
  have w0' := whittaker_ne_zero_at_base_torus g1 ln hl fr' hsq hpi hK hm G'
  have np : ¬ IsIntegralLastRowFamily (k := k) pi S m 0 := fun H =>
    ne_zero_of_sub_one_divisible (hpi z₀) (x := 0) (n := m) (by simpa [hz₀, LastRowVector] using H z₀ (Fin.last k)) (by omega) rfl
  have zC : (c3 : Om) * c5 * ((Nat.card ka : Om) ^ de (t0 k K0) * W (tp pi (t0 k K0)) * W' (tp pi (t0 k K0))) * c2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.2 z4.ne') (Rat.cast_ne_zero.2 z5.ne')) (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ q0) w0) w0')) z2
  refine ⟨_, hd (t0 k K0) (k + 1) + e, (d₀ - hd (t0 k K0) (k + 1)).toNat,
    div_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero (hd (t0 k K0) (k + 1)) q0) z3) z1) zC, fun d hd₀ => ?_⟩
  obtain ⟨fin, e3⟩ := e3 pi N' (hd (t0 k K0) (k + 1) + d) _ W _ W' _ Φ' hpi G.1 G'.1 G.2.1 G'.2.1 ft aΦ
  have e5 := e5 _ _ ⟨p', fun g _ γ hγ h hh => by
      simp only [Subgroup.mem_bot.1 hγ, c1', one_mul, Pi.mul_apply W, Pi.mul_apply (W * W'), pk _ g h hh, G.2.2.2.2.1 g h hh, G'.2.2.2.2.1 g h hh]⟩
    (fun n g hn hg => by
      have : rv (Pi.single (Fin.last k) 1) (n * g) = rv (Pi.single (Fin.last k) 1) g := by
        funext i V
        have := nk_le_mirabolicSubgroup (Subgroup.subset_closure (hn.2 V) : n V ∈ UpperUnitriangularSubgroup₂ _ K)
        rw [mem_mirabolicSubgroup_iff, LastRowVector] at this
        simp only [rv, Pi.mul_apply, Units.val_mul, ← Matrix.vecMul_vecMul, this]
      simp only [Pi.mul_apply W, Pi.mul_apply (W * W'), this, G.2.1.1 n g hn hg, G'.2.1.1 n g hn hg, psN]
      rw [mul_mul_mul_comm, ci, one_mul])
    (fun g hg z hz => ⟨fun H => by
      have h1 : W g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul H)
      have h2 : IsIntegralLastRowFamily pi S m (rv (Pi.single (Fin.last k) 1) g) := by simpa using right_ne_zero_of_mul H
      have h2 := h2 z
      rw [if_pos hz] at h2
      obtain ⟨h, hh, hM⟩ := exists_howeGroup_isMirabolicMatrix_mul_inv (hpi z) hm h2
      have h3 : W (g * Pi.mulSingle z h⁻¹) ≠ 0 := by
        rw [G.2.2.2.2.2 z hz _ (howeGroup_inv_mem_and_mul_mem g1 hl fr (hpi z) hm hh hh).1]
        exact mul_ne_zero (left_ne_zero_of_mul_eq_one (ci _)) h1
      obtain ⟨n, h', a, b, c⟩ := (mirabolic_mem_unipotent_mul_howe_of_ne_zero g1 hl fr hpi hK hm G hz h3 (by simpa using hM)).1
      refine ⟨n, h' * h, a, (howeGroup_inv_mem_and_mul_mem g1 hl fr (hpi z) hm b hh).2, ?_⟩
      rw [← mul_assoc, ← c]; simp, fun h hh => by
      have := isIntegralLastRowFamily_rv_mul_iff (S := S) (m := m) hpi (Pi.single (Fin.last k) 1) g (h := Pi.mulSingle z h) fun V => by
        by_cases hU : V = z
        · subst hU
          rw [if_pos hz, Pi.mulSingle_eq_same]
          exact ⟨hh, (howeGroup_inv_mem_and_mul_mem g1 hl fr (hpi V) hm hh hh).1⟩
        · rw [Pi.mulSingle_eq_of_ne hU, inv_one]
          exact ⟨one_mem_howeGroup _ _ _, one_mem_howeGroup _ _ _⟩
      simp only [Pi.mul_apply W, Pi.mul_apply (W * W'), this, G.2.2.2.2.2 z hz h hh, G'.2.2.2.2.2 z hz h hh]
      rw [mul_mul_mul_comm, ci, one_mul]⟩) fin
  have e6 := eu ka K Om gen K0 om ψ (k + 1) fr 0 S A A' s s' d fun V hV =>
    ⟨(G.2.2.1.2 V hV).2.2.1, (G'.2.2.1.2 V hV).2.2.1, (G.2.2.1.2 V hV).2.1, (G'.2.2.1.2 V hV).2.1, hs V hV, hs' V hV⟩
  have ap : ∀ a : Fin (k + 1) → ℤ, Fin.append a (0 : Fin 0 → ℤ) = a := fun a => Fin.append_right_nil a _ rfl
  simp only [ap] at e6
  rw [e5, ← finsum_comp_equiv (Equiv.addLeft (t0 k K0)), itg_eq_mul_itg_of_eq_mul_on_deg (c := (Nat.card ka : Om) ^ (hd (t0 k K0) (k + 1) + d) * Φ' 0)
    (f' := (fun g => φ (g * δ)) * fun g => φ' (g * δ)) fun g hg hgd => by
      by_cases H : φ (g * δ) = 0
      · simp [H]
      · rw [Pi.mul_apply, (e4 _ g _ G.1 hg hgd H).1 (by omega), if_neg np]; ring] at e3
  have e7 := mul_finsum (fun E : Fin (k + 1) → B.HDiv ka K => ∑ᶠ (_ : (∀ i, Off S (E i)) ∧ hd E (k + 1) = d),
    ∏ᶠ (V) (_ : V ∉ S), s V (fun i => E i V) * s' V (fun i => E i V)) ((Nat.card ka : Om) ^ de (t0 k K0) * W (tp pi (t0 k K0)) * W' (tp pi (t0 k K0)))
  rw [e6] at e7
  replace e3 := e3.trans (congrArg (fun x => (c3 : Om) * (c5 * x)) ((finsum_congr fun E => ?_).trans e7.symm))
  · have e8 := (e2 _).symm.trans (e1 (hd (t0 k K0) (k + 1) + d))
    rw [zpow_add₀ q0, zpow_natCast] at e3
    rw [show (d : ℤ) + (hd (t0 k K0) (k + 1) + e) = hd (t0 k K0) (k + 1) + d + e by ring, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff zC]
    linear_combination (-c2) * e3 + ((Nat.card ka : Om) ^ hd (t0 k K0) (k + 1) * (Nat.card ka : Om) ^ d * Φ' 0) * e8
  · have tz : (∀ i, ∀ z ∈ S, (t0 k K0 + E) i z = 0) ↔ ∀ i, ∀ z ∈ S, E i z = 0 :=
      forall_congr' fun i => forall₂_congr fun z hz => by simp [t0, hK z hz]
    rw [finsum_eq_if, finsum_eq_if, Equiv.coe_addLeft]
    simp only [tz, divisor_partial_sum_add, add_right_inj]
    by_cases H : (∀ i, ∀ z ∈ S, E i z = 0) ∧ hd E (k + 1) = d
    · rw [if_pos H]
      refine (whittaker_product_torus_eq_mul_finprod sw fr fr' hsq hpi hK G G' hs hs' E H.1).trans (congrArg _ (if_congr ?_ rfl rfl))
      exact ⟨fun h => ⟨fun i => ⟨h i, H.1 i⟩, H.2⟩, fun h i => (h.1 i).1⟩
    · rw [if_neg H, if_neg fun h => H ⟨fun i => (h.1 i).2, h.2⟩, mul_zero]
end PadicSections.G.FunctionFieldLanglands.B2
