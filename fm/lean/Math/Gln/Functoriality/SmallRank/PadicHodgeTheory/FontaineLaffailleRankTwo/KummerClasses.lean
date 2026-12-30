import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.HilbertNinety
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnitResidues
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open EllipticTateModule (IsValuationRingOf IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.w
section
variable {p : ℕ} [hp : Fact p.Prime]

theorem rootOfUnityPow_pow (a : ZMod p) (n : ℕ) : rootOfUnityPow a ^ n = rootOfUnityPow ((n : ZMod p) * a) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem isPrimitiveRoot_zz_one : IsPrimitiveRoot (rootOfUnityPow (1 : ZMod p)) p := by
  have e : rootOfUnityPow ((1 : ℕ) : ZMod p) = (h.prim (p := p) hp.out.ne_zero).choose ^ 1 := AddChar.zmodChar_apply' _ _
  rw [Nat.cast_one, pow_one] at e
  rw [e]
  exact (h.prim (p := p) hp.out.ne_zero).choose_spec

theorem isUnitKummerClass_iff_exists_unit_kummer {c : PadicHodge.Γ p → ZMod p} : IsUnitKummerClass p c ↔ ∃ y : Qp p, ‖y‖ = 1 ∧ IsInertialKummerGenerator c y := by
  constructor
  · rintro ⟨ζ, y, hζ, y1, e⟩
    obtain ⟨a, rfl⟩ := h.exists_rootOfUnityPow_eq_of_pow_eq_one hζ.pow_eq_one
    have a0 : a ≠ 0 := by
      rintro rfl
      exact hζ.ne_one hp.out.one_lt (AddChar.map_zero_eq_one _)
    refine ⟨y ^ (a⁻¹).val, by simp [y1], fun g d => ?_⟩
    rw [map_pow, e g d, mul_pow, rootOfUnityPow_pow, rootOfUnityPow_pow]
    congr 2
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    field_simp
  · rintro ⟨y, y1, e⟩
    refine ⟨rootOfUnityPow 1, y, isPrimitiveRoot_zz_one, y1, fun g d => ?_⟩
    rw [e g d, rootOfUnityPow_pow]
    simp

theorem kummerClass_mul_add_coboundary {c c' : PadicHodge.Γ p → ZMod p} {y : Qp p} (e : IsInertialKummerGenerator c y) (a b : ZMod p)
    (hc : ∀ g, Deg g 0 0 → c' g = a * c g + (1 - ce g) * b) : IsInertialKummerGenerator c' (y ^ a.val * rootOfUnityPow (-b)) := fun g d => by
  have z2 : rootOfUnityPow (ce g * -b) = rootOfUnityPow ((1 - ce g) * b) * rootOfUnityPow (-b) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [map_mul, map_pow, e g d, mul_pow, h.galois_zz_eq_zz_ce_mul, rootOfUnityPow_pow, hc g d, AddChar.map_add_eq_mul, z2, ZMod.natCast_zmod_val]
  ring

theorem isUnitKummerClass_mul_add_coboundary {c c' : PadicHodge.Γ p → ZMod p} (e : IsUnitKummerClass p c) (a b : ZMod p)
    (hc : ∀ g, Deg g 0 0 → c' g = a * c g + (1 - ce g) * b) : IsUnitKummerClass p c' := by
  obtain ⟨y, y1, k⟩ := isUnitKummerClass_iff_exists_unit_kummer.1 e
  exact isUnitKummerClass_iff_exists_unit_kummer.2 ⟨_, by
    rw [norm_mul, norm_pow, y1, one_pow, one_mul]; exact h.norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero (h.rootOfUnityPow_pow_eq_one _), kummerClass_mul_add_coboundary k a b hc⟩

theorem fix_norm {x : Qp p} (x0 : x ≠ 0) (hx : ∀ g : PadicHodge.Γ p, Deg g 0 0 → g x = x) : ∃ m : ℤ, ‖x‖ = ‖(p : Qp p)‖ ^ m := by
  have q0 : 0 < ‖(p : Qp p)‖ := h.np0
  have q1 : ‖(p : Qp p)‖ < 1 := h.np1
  have p0 : (p : Qp p) ≠ 0 := norm_pos_iff.1 q0
  obtain ⟨n, a, b⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 x0) (one_lt_inv₀ q0 |>.2 q1)
  set q := ‖(p : Qp p)‖ with hq
  have nz : ‖x * (p : Qp p) ^ (n + 1)‖ = ‖x‖ * q ^ (n + 1) := by rw [norm_mul, norm_zpow]
  have fz : ∀ g : PadicHodge.Γ p, Deg g 0 0 → g (x * (p : Qp p) ^ (n + 1)) = x * (p : Qp p) ^ (n + 1) := fun g d => by
    rw [map_mul, map_zpow₀, hx g d, map_natCast]
  have u1 : ‖x‖ * q ^ (n + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right b (zpow_pos q0 (n + 1)).le
    rwa [_root_.inv_zpow', ← zpow_add₀ q0.ne', neg_add_cancel, zpow_zero] at this
  have u2 : q < ‖x‖ * q ^ (n + 1) := by
    have := mul_lt_mul_of_pos_right a (zpow_pos q0 (n + 1))
    rwa [_root_.inv_zpow', ← zpow_add₀ q0.ne', show -n + (n + 1) = 1 by ring, zpow_one] at this
  have e : ‖x‖ * q ^ (n + 1) = 1 := by
    refine le_antisymm u1 (not_lt.1 fun c => ?_)
    have := h.disc fz (nz ▸ c)
    rw [nz] at this
    linarith
  refine ⟨-(n + 1), ?_⟩
  rw [_root_.zpow_neg]
  exact eq_inv_of_mul_eq_one_left e

theorem nat_close {a b : ℕ} (e : (a : ZMod p) = b) : ‖(a : Qp p) - b‖ < 1 := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (b : ℤ) a p).1 (by exact_mod_cast e.symm)
  have e2 : (a : Qp p) - b = (p : Qp p) * (t : Qp p) := by exact_mod_cast congrArg (Int.cast (R := Qp p)) ht
  rw [e2, norm_mul]
  have t1 : ‖(t : Qp p)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 (intCast_mem _ t)
  exact (mul_le_of_le_one_right (norm_nonneg _) t1).trans_lt h.np1
end

section
variable {l : ℕ} [hl : Fact l.Prime] {P : Ideal Zb} {j : Qb →+* Ql l} {O : ValuationSubring Qb}

theorem v_lt {K : Type} [Field K] (O : ValuationSubring K) (z : K) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  by_cases z0 : z = 0
  · simp [z0]
  · have v0 : 0 < O.valuation z := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 z0)
    rw [← O.valuation_le_one_iff z⁻¹, map_inv₀, not_le, one_lt_inv₀ v0]
    simp [z0]

theorem n_lt (z : Ql l) : ‖z‖ < 1 ↔ z = 0 ∨ ¬ ‖z⁻¹‖ ≤ 1 := by
  by_cases z0 : z = 0
  · simp [z0]
  · rw [norm_inv, not_le, one_lt_inv₀ (norm_pos_iff.2 z0)]
    simp [z0]

theorem centered_comap_of_induces (hj : Ind j P) : IsValuationRingOf ((Ol l).comap j) P := fun x => by
  have m : ∀ z : Qb, z ∈ (Ol l).comap j ↔ ‖j z‖ ≤ 1 := fun z => by
    rw [ValuationSubring.mem_comap]; exact mem_padicClosureIntegers_iff_norm_le_one₂
  refine ⟨(m _).2 (LarsenPink.norm_j j x), ?_⟩
  rw [hj x, v_lt, m, n_lt, map_inv₀, map_eq_zero]

theorem val_lt (hP : P.IsMaximal) (hj : Ind j P) (hO : IsValuationRingOf O P) (z : Qb) : O.valuation z < 1 ↔ ‖j z‖ < 1 := by
  have e : (Ol l).comap j = O := TotallyRealModularity.P.U.valuationSubring_eq_of_centered hP hO (centered_comap_of_induces hj)
  have m : ∀ z : Qb, z ∈ O ↔ ‖j z‖ ≤ 1 := fun z => by
    rw [← e, ValuationSubring.mem_comap]; exact mem_padicClosureIntegers_iff_norm_le_one₂
  rw [v_lt, m, n_lt, map_inv₀, map_eq_zero]

theorem val_one (hP : P.IsMaximal) (hj : Ind j P) (hO : IsValuationRingOf O P) (z : Qb) : O.valuation z = 1 ↔ ‖j z‖ = 1 := by
  have e : (Ol l).comap j = O := TotallyRealModularity.P.U.valuationSubring_eq_of_centered hP hO (centered_comap_of_induces hj)
  have m : O.valuation z ≤ 1 ↔ ‖j z‖ ≤ 1 := by
    rw [O.valuation_le_one_iff, ← e, ValuationSubring.mem_comap]; exact mem_padicClosureIntegers_iff_norm_le_one₂
  have := val_lt hP hj hO z
  constructor
  · intro c
    exact le_antisymm (m.1 c.le) (not_lt.1 fun d => (this.2 d).ne c)
  · intro c
    exact le_antisymm (m.2 c.le) (not_lt.1 fun d => (this.1 d).ne c)

theorem modCyclotomic_res_eq_localModCyclotomic (γ : PadicHodge.Γ l) : eb l (res j γ) = ce γ := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have e1 := TotallyRealModularity.P.H.act_z (l := l) (res j γ) hζ.pow_eq_one
  have e2 := res_spec j γ ζ
  obtain ⟨a, ha⟩ := h.exists_rootOfUnityPow_eq_of_pow_eq_one (p := l) (w := j ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have a0 : a ≠ 0 := by
    rintro rfl
    have : j ζ = 1 := by rw [← ha]; exact AddChar.map_zero_eq_one _
    exact hζ.ne_one hl.out.one_lt (j.injective (by rw [this, map_one]))
  rw [e1, TotallyRealModularity.P.H.zp, map_pow, ← ha, h.galois_zz_eq_zz_ce_mul, rootOfUnityPow_pow, ZMod.natCast_zmod_val] at e2
  exact mul_right_cancel₀ a0 (h.rootOfUnityPow_inj₂ e2)

theorem deg_conj {f g : PadicHodge.Γ l} (d : Deg g 0 0) : Deg (f⁻¹ * g * f) 0 0 := fun x hx => by
  have := d (f x) (by rwa [norm_gal])
  simp only [pow_zero, pow_one] at this ⊢
  have e : (f⁻¹ * g * f) x - x = f⁻¹ (g (f x) - f x) := by
    rw [map_sub]
    simp [AlgEquiv.mul_apply]
  rwa [e, norm_gal]

theorem exists_res_eq_of_mem_inertia (hP : P.IsMaximal) (hj : Ind j P) {g : G} (hg : g ∈ Ine P) : ∃ γ, res j γ = g ∧ Deg γ 0 0 := by
  obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hP hj (Ine_le_Dec P hg)
  exact ⟨γ, rfl, ((trans l).ine P j γ hj).1 hg⟩

theorem ex_zeta (hj : Ind j P) : ∃ ζ : Qb, IsPrimitiveRoot ζ l ∧ j ζ = rootOfUnityPow 1 := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  obtain ⟨i, -, e⟩ := (hζ.map_of_injective j.injective).eq_pow_of_pow_eq_one (isPrimitiveRoot_zz_one (p := l)).pow_eq_one
  refine ⟨ζ ^ i, ?_, by rw [map_pow, e]⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := j) ?_ j.injective
  rw [map_pow, e]
  exact isPrimitiveRoot_zz_one

theorem embedding_zmodPow_eq_rootOfUnityPow {ζ : Qb} (e : j ζ = rootOfUnityPow 1) (a : ZMod l) : j (TotallyRealModularity.P.H.zp ζ a) = rootOfUnityPow a := by
  rw [TotallyRealModularity.P.H.zp, map_pow, e, rootOfUnityPow_pow, ZMod.natCast_zmod_val, mul_one]

theorem isPeuRamifieeOnInertia_of_unitKummerClass (hP : P.IsMaximal) (hj : Ind j P) {r : Rep 2 (ZMod l)} (hr : IsHom (Ine P) r) {N : Fld}
    (fN : FiniteDimensional ℚ N) (hN : ∀ g ∈ Ine P ⊓ Gal N, r g = 1) (X : GL (Fin 2) (ZMod l))
    (κ : PadicHodge.Γ l → ZMod l) (hκ : ∀ γ, Deg γ 0 0 → (X * r (res j γ) * X⁻¹).val = !![ce γ, κ γ; 0, 1])
    (u : IsUnitKummerClass l κ) : IsPeuRamifieeOnInertia₂ P r := by
  obtain ⟨y', y1, ky⟩ := isUnitKummerClass_iff_exists_unit_kummer.1 u
  obtain ⟨ζ, hζ, eζ⟩ := ex_zeta hj
  have hl1 := hζ.pow_eq_one
  set b : G → ZMod l := fun g => (X * r g * X⁻¹).val 0 1 with hb
  have M : ∀ g ∈ Ine P, (X * r g * X⁻¹).val = !![eb l g, b g; 0, 1] := fun g hg => by
    obtain ⟨γ, rfl, d⟩ := exists_res_eq_of_mem_inertia hP hj hg
    have := hκ γ d
    simp only [hb, this, modCyclotomic_res_eq_localModCyclotomic]
    simp
  have bb : ∀ g ∈ Ine P, ∀ f ∈ Ine P, b (g * f) = b g + eb l g * b f := fun g hg f hf => by
    have e : X * r (g * f) * X⁻¹ = (X * r g * X⁻¹) * (X * r f * X⁻¹) := by rw [hr g hg f hf]; group
    have e2 : (X * r (g * f) * X⁻¹).val 0 1 = ((X * r g * X⁻¹).val * (X * r f * X⁻¹).val) 0 1 := by rw [e]; rfl
    rw [M g hg, M f hf] at e2
    simp only [hb] at e2 ⊢
    rw [e2, M g hg, M f hf]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  obtain ⟨y₁, y0, hy⟩ := TotallyRealModularity.P.H.h90 (H := Ine P) (c := fun g => TotallyRealModularity.P.H.zp ζ (b g)) fN (fun h _ => TotallyRealModularity.P.H.zmodPow_ne_zero hl1 _)
    (fun g hg f hf => by
      rw [bb g hg f hf, TotallyRealModularity.P.H.zmodPow_add hl1, TotallyRealModularity.P.H.galois_zmodPow_eq_modCyclotomic_mul g hl1]) (fun g hg => by
      simp [hb, hN g hg, TotallyRealModularity.P.H.zp])
  have jy : j y₁ ≠ 0 := (map_ne_zero j).2 y0
  have y'0 : y' ≠ 0 := fun c => by simp [c] at y1
  have fx : ∀ γ : PadicHodge.Γ l, Deg γ 0 0 → γ (j y₁ / y') = j y₁ / y' := fun γ d => by
    have m : res j γ ∈ Ine P := ((trans l).ine P j γ hj).2 d
    have bk : b (res j γ) = κ γ := by simp only [hb, hκ γ d]; simp
    rw [map_div₀, ← res_spec, hy _ m, map_mul, embedding_zmodPow_eq_rootOfUnityPow eζ, ky γ d, bk]
    field_simp [h.rootOfUnityPow_ne_zero]
  obtain ⟨m, hm⟩ := fix_norm (div_ne_zero jy y'0) fx
  have l0 : (l : Qb) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  have ny : ‖j (y₁ / (l : Qb) ^ m)‖ = 1 := by
    rw [norm_div, y1, div_one] at hm
    rw [map_div₀, map_zpow₀, map_natCast, norm_div, norm_zpow, hm, div_self (zpow_pos h.np0 m).ne']
  refine ⟨X, ζ, y₁ / (l : Qb) ^ m, hζ, fun O hO => (val_one hP hj hO _).2 ny, fun g hg => ⟨(b g).val, ?_, ?_⟩⟩
  · rw [map_div₀, map_zpow₀, map_natCast, hy g hg, mul_div_assoc]
    rfl
  · rw [M g hg, ZMod.natCast_zmod_val]

theorem exists_triangular_unit_class_of_peuRamifiee (hP : P.IsMaximal) (hj : Ind j P) {r : Rep 2 (ZMod l)} (e : IsPeuRamifieeOnInertia₂ P r) :
    ∃ (X : GL (Fin 2) (ZMod l)) (κ : PadicHodge.Γ l → ZMod l),
      (∀ γ, Deg γ 0 0 → (X * r (res j γ) * X⁻¹).val = !![ce γ, κ γ; 0, 1]) ∧ IsUnitKummerClass l κ := by
  obtain ⟨X, ζ, y, hζ, yO, hg⟩ := e
  obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  refine ⟨X, fun γ => (X * r (res j γ) * X⁻¹).val 0 1, fun γ d => ?_, j ζ, j y,
    hζ.map_of_injective j.injective, (val_one hP hj hO _).1 (yO O hO), fun γ d => ?_⟩
  · obtain ⟨κ, -, e2⟩ := hg _ (((trans l).ine P j γ hj).2 d)
    simp only [e2, modCyclotomic_res_eq_localModCyclotomic]
    simp
  · obtain ⟨κ, e1, e2⟩ := hg _ (((trans l).ine P j γ hj).2 d)
    have hp1 : (j ζ) ^ l = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    simp only [e2]
    simp only [cons_val', cons_val_zero, cons_val_one, of_apply, cons_val_fin_one]
    rw [← res_spec, e1, map_mul, map_pow, ZMod.val_natCast, ← pow_eq_pow_mod _ hp1]

theorem hasLevelTwoFundamentalTrace_of_trace_eq (hP : P.IsMaximal) (hj : Ind j P) {k : Type} [Field k] {ρ : PadicHodge.Γ l → GL (Fin 2) k} {r : Rep 2 (ZMod l)}
    (h2 : L2 l ρ) (ht : ∀ γ, Deg γ 0 0 → ∀ n : ℕ, (ρ γ)⁻¹.val.trace = n → (r (res j γ)).val.trace = n) :
    HasLevelTwoFundamentalTrace (Ine P) P r := by
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qb) (n := l ^ 2 - 1) (by
    have := hl.out.two_le
    have : 2 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left this 2
    omega)
  refine ⟨π, hπ, fun g hg O hO => (val_lt hP hj hO _).2 ?_⟩
  obtain ⟨γ, rfl, d⟩ := exists_res_eq_of_mem_inertia hP hj hg
  obtain ⟨n, n1, n2⟩ := h2 (j π) (by rw [← map_pow, hπ, map_natCast]) γ d
  have n3 := ht γ d n n2
  have e : j (((r (res j γ)).val.trace.val : Qb) - ((res j γ) π / π + ((res j γ) π / π) ^ l)) =
      (((r (res j γ)).val.trace.val : ℕ) : Qp l) - (γ (j π) / j π + (γ (j π) / j π) ^ l) := by
    simp only [map_sub, map_add, map_div₀, map_pow, map_natCast, res_spec]
  rw [e]
  have c := nat_close (p := l) (a := (r (res j γ)).val.trace.val) (b := n) (by rw [ZMod.natCast_zmod_val]; exact n3)
  have := h.norm_add_lt_of_lt₃ c n1
  simpa using this

theorem l2_of (hP : P.IsMaximal) (hj : Ind j P) {k : Type} [Field k] {i : ZMod l →+* k} {ρ : PadicHodge.Γ l → GL (Fin 2) k}
    {r : Rep 2 (ZMod l)} (hv : HasLevelTwoFundamentalTrace (Ine P) P r) (ht : ∀ γ, Deg γ 0 0 → (ρ γ)⁻¹.val.trace = i (r (res j γ)).val.trace) :
    L2 l ρ := by
  obtain ⟨π₀, h0, hv⟩ := hv
  obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  intro π hπ γ d
  have p0 : (l : Qp l) ≠ 0 := norm_pos_iff.1 h.np0
  have n0 : l ^ 2 - 1 ≠ 0 := by
    have := hl.out.two_le
    have : 2 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have jp : j π₀ ≠ 0 := fun c => p0 (by
    have := congrArg j h0
    rw [map_pow, c, zero_pow n0, map_natCast] at this
    exact this.symm)
  have π0 : π ≠ 0 := fun c => p0 (by rw [← hπ, c, zero_pow n0])
  have co : (l ^ 2 - 1).Coprime l := by
    have : l ^ 2 - 1 + 1 = l ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hl.out.pos)
    refine ((Nat.Prime.coprime_iff_not_dvd hl.out).2 fun c => ?_).symm
    have d1 : l ∣ 1 := (Nat.dvd_add_right c).1 (by rw [this]; exact dvd_pow_self _ two_ne_zero)
    exact hl.out.one_lt.ne' (Nat.dvd_one.1 d1)
  have tw : h.Tm (π / j π₀) := ⟨_, co, by rw [div_pow, hπ, ← map_pow, h0, map_natCast, div_self p0]⟩
  have fw : γ (π / j π₀) = π / j π₀ := h.sep (tw.g γ) tw (by simpa using d _ tw.n.le)
  have e1 : γ π / π = γ (j π₀) / j π₀ := by
    rw [map_div₀] at fw
    have g0 : γ (j π₀) ≠ 0 := (map_ne_zero γ).2 jp
    field_simp at fw ⊢
    linear_combination fw
  have m := ((val_lt hP hj hO _).1 (hv _ (((trans l).ine P j γ hj).2 d) O hO))
  refine ⟨(r (res j γ)).val.trace.val, ?_, ?_⟩
  · simp only [map_sub, map_add, map_div₀, map_pow, map_natCast, res_spec] at m
    rwa [e1]
  · rw [ht γ d, ← map_natCast i, ZMod.natCast_zmod_val]
end
end TotallyRealModularity.FontaineLaffaille.w
