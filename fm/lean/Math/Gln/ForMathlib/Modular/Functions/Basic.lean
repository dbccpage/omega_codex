import Gln.ForMathlib.Modular.Expansions.JInvariantExpansion
import Gln.ForMathlib.Modular.Hecke.IntegerMatrix
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.Polynomial.Basic
import Gln.ForMathlib.Valuation.Polynomial.Symmetric
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Polynomial Finset LaurentSeries CongruenceSubgroup
open scoped MatrixGroups Manifold

namespace Modular

variable {N a : ℕ} {ι : Type*} [MulAction SL(2, ZMod N) ι] {k : ℤ} {f : ι → QSeriesFunction N}
  {h : ℍ → ℂ} {τ τ' : ℍ} {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}

variable (N ι) in
def forms (k : ℤ) : Submodule ℂ (ι → QSeriesFunction N) where
  carrier := {f
    | ∀ (γ : SL(2, ℤ)) i τ, f ((γ : SL(2, ZMod N)) • i) (γ • τ) = (denom γ τ ^ 2) ^ k * f i τ}
  add_mem' hf hf' γ i τ := congr($(hf γ i τ) + $(hf' γ i τ)).trans (mul_add ..).symm
  zero_mem' _ _ _ := (mul_zero _).symm
  smul_mem' c _ hf γ i τ := congr(c * $(hf γ i τ)).trans (mul_left_comm ..)

instance : SetLike.GradedMonoid (forms N ι) where
  one_mem _ _ _ := (one_mul _).symm
  mul_mem _ _ _ _ hf hf' γ i τ := congr($(hf γ i τ) * $(hf' γ i τ)).trans <| by
    simp [zpow_add₀, denom_ne_zero, mul_mul_mul_comm]

variable (N ι) in
noncomputable abbrev weightZeroForms :
    Subalgebra ℂ (ι → QSeriesFunction N) := SetLike.GradeZero.subalgebra (forms N ι)

theorem mem_weightZeroForms : f ∈ weightZeroForms N ι ↔
    ∀ (γ : SL(2, ℤ)) i τ, f ((γ : SL(2, ZMod N)) • i) (γ • τ) = f i τ :=
  forall₃_congr fun _ _ _ => by rw [zpow_zero, one_mul]

variable [NeZero N]

theorem levelOneMonomial_mem_forms (a b : ℕ) (n : ℤ) :
    (fun _ => levelOneMonomial N a b n) ∈ forms N ι (2 * a + 3 * b + 6 * n) := fun g _ τ => by
  simp only [levelOneMonomial_apply, E₄_smul, E₆_smul, discriminant_smul, mul_zpow, zpow_mul,
    zpow_natCast,
    zpow_add₀ (pow_ne_zero 2 (denom_ne_zero g τ)), zpow_ofNat, ← pow_mul]
  ring

theorem coeff_series_eq_stdAddChar_mul (hf : f ∈ forms N ι k) {g : SL(2, ZMod N)} {b : ZMod N}
    (hg : g.1 = !![1, b; 0, 1])
    (i : ι) (m : ℤ) : (f i).series.coeff m = ZMod.stdAddChar (b * m : ZMod N) *
      (f (g • i)).series.coeff m := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  obtain rfl : g = (ModularGroup.T ^ b : SL(2, ℤ)) :=
    Subtype.ext (by simp [hg, ModularGroup.coe_T_zpow, ← Matrix.ext_iff, -map_zpow])
  refine (f _).hasQExpansion.coeff_eq_of_T_zpow_smul (f i).hasQExpansion (fun τ => ?_) m
  simpa [ModularGroup.coe_T_zpow, ModularGroup.denom_apply, -map_zpow] using
    hf (ModularGroup.T ^ b) i τ

theorem exists_coe_eq (g : SL(2, ZMod N)) : ∃ γ : SL(2, ℤ), γ = g :=
  (exists_reduce_eq g.det_coe).imp fun _ => Subtype.ext

section Finite

variable [Fintype ι]

omit [NeZero N] in
theorem sum_prod_apply_smul (hf : f ∈ weightZeroForms N ι) (l : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i) (γ • τ) =
      (∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i) τ := by
  simp only [map_sum, map_prod, Finset.sum_apply, Finset.prod_apply]
  simp only [← esymm_map_val]
  conv_lhs =>
    rw [← Multiset.map_univ_val_equiv (MulAction.toPerm (γ : SL(2, ZMod N))), Multiset.map_map]
  simp only [Function.comp_def, MulAction.toPerm_apply, mem_weightZeroForms.1 hf]

omit [NeZero N] in
theorem prod_apply_smul (hf : f ∈ weightZeroForms N ι) (γ : SL(2, ℤ)) (τ : ℍ) :
    (∏ i, f i) (γ • τ) = (∏ i, f i) τ := by
  simpa only [powersetCard_self, sum_singleton] using sum_prod_apply_smul hf #(univ : Finset ι) γ τ

variable (hf : f ∈ weightZeroForms N ι) (mem : ∀ i, (f i).series ∈ coeffSubring O.toSubring)
  (pole_le : ∀ i, PoleOrderLE (a * N) (f i).series)
include hf mem pole_le

theorem valuation_apply_le_max_jInvariant_pow (i : ι) (τ : ℍ) :
    O.valuation (f i τ) ≤ max 1 (O.valuation (jInvariant τ)) ^ a := by
  let e (l) := ∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i
  obtain ⟨l, hl, le⟩ :
      ∃ l ∈ Icc 1 (Fintype.card ι), O.valuation (f i τ) ^ l ≤ O.valuation (e l τ) := by
    simpa [e, esymm_map_val] using O.valuation.exists_pow_le_map_esymm
      (s := univ.val.map (f · τ)) (by simp)
  have e_pole : PoleOrderLE ((l * a : ℕ) * N) (e l).series := by
    simp only [e, map_sum, map_prod]
    exact .sum fun t ht =>
      (PoleOrderLE.prod fun i _ => pole_le i).mono (by simp [(mem_powersetCard.1 ht).2, mul_assoc])
  have e_mem : e l ∈ (coeffSubring O.toSubring).comap QSeriesFunction.series :=
    sum_mem fun t _ => prod_mem fun i _ => mem i
  obtain ⟨P, degree_le, P_mem, e_eq : e l = _⟩ :=
    exists_eq_aeval_jFunction (sum_prod_apply_smul hf l) e_pole fun n _ => e_mem n
  refine le_of_pow_le_pow_left₀ (n := l) (by grind) zero_le ?_
  calc _ ≤ O.valuation (P.eval (jInvariant τ)) := by simpa [e_eq] using le
    _ ≤ max 1 (O.valuation (jInvariant τ)) ^ (l * a) :=
      O.valuation.map_eval_le_pow (fun i => (O.valuation_le_one_iff _).2 (P_mem i)) degree_le _
    _ = _ := pow_mul' ..

theorem pow_mul_apply_mem_valuationSubring {s : ℂ} (hs : s ∈ O) (hsj : s * jInvariant τ ∈ O)
    (i : ι) : s ^ a * f i τ ∈ O := by
  rw [← O.valuation_le_one_iff] at hs hsj ⊢
  grw [map_mul, map_pow, valuation_apply_le_max_jInvariant_pow hf mem pole_le, ← mul_pow, mul_max,
    mul_one, ← map_mul]
  exact pow_le_one₀ zero_le (max_le hs hsj)

end Finite

variable (N O) in
noncomputable def modularFunctions : Subring (ℍ → ℂ) :=
  let E := ((coeffSubring O.toSubring).comap (QSeriesFunction.series (N := N))).map
    QSeriesFunction.toFun.toRingHom
  { carrier := {h | (∀ γ ∈ Gamma N, (fun τ => h (γ • τ)) = h) ∧ ∀ γ : SL(2, ℤ),
      ∃ F : QSeriesFunction N, F.series ∈ coeffSubring O.toSubring ∧ F = fun τ => h (γ • τ)}
    zero_mem' := ⟨fun _ _ => rfl, fun _ => E.zero_mem⟩
    one_mem' := ⟨fun _ _ => rfl, fun _ => E.one_mem⟩
    neg_mem' hh := ⟨fun γ hγ => congr(-$(hh.1 γ hγ)), fun γ => E.neg_mem (hh.2 γ)⟩
    add_mem' hh hk :=
      ⟨fun γ hγ => congr($(hh.1 γ hγ) + $(hk.1 γ hγ)), fun γ => E.add_mem (hh.2 γ) (hk.2 γ)⟩
    mul_mem' hh hk :=
      ⟨fun γ hγ => congr($(hh.1 γ hγ) * $(hk.1 γ hγ)), fun γ => E.mul_mem (hh.2 γ) (hk.2 γ)⟩ }

omit [NeZero N] in
theorem const_mem_modularFunctions {c : ℂ} (hc : c ∈ O) : (fun _ => c) ∈ modularFunctions N O :=
  ⟨fun _ _ => rfl, fun _ =>
    ⟨algebraMap ℂ _ c, by simpa using single_mem_coeffSubring (S := O.toSubring) 0 hc, rfl⟩⟩

theorem mdifferentiable_of_mem_modularFunctions (hh : h ∈ modularFunctions N O) : MDiff h := by
  obtain ⟨F, -, F_eq⟩ := hh.2 1
  simpa [F_eq] using F.mdifferentiable

theorem coe_mem_modularFunctions {L : ℕ} {κ : Type*} [MulAction SL(2, ZMod L) κ] {f}
    (hf : f ∈ weightZeroForms L κ) (mem : ∀ i, (f i).series ∈ coeffSubring O.toSubring)
    (dvd : L ∣ N) (i : κ) : ⇑(f i) ∈ modularFunctions N O := by
  have translate (γ : SL(2, ℤ)) : (fun τ => f i (γ • τ)) = f ((γ : SL(2, ZMod L))⁻¹ • i) :=
    funext fun τ => by rw [← mem_weightZeroForms.1 hf γ _ τ, smul_inv_smul]
  have raise (i) : ∃ F : QSeriesFunction N, F.series ∈ coeffSubring O.toSubring ∧ ⇑F = f i := by
    obtain ⟨d, rfl⟩ := exists_eq_mul_left_of_dvd dvd
    have := NeZero.mk (left_ne_zero_of_mul (NeZero.ne (d * L)))
    exact ⟨(hasQExpansion_substXPow_iff.2 (f i).hasQExpansion).toQSeriesFunction,
      substXPow_mem_coeffSubring d (mem i), by simp⟩
  refine ⟨fun γ hγ => ?_, fun γ => by simpa only [translate] using raise _⟩
  have level : reduce N γ = 1 := congrArg Subtype.val (Gamma_mem'.1 hγ)
  have one : (γ : SL(2, ZMod L)) = 1 :=
    Subtype.ext <| (mapMatrix_reduce dvd γ).symm.trans (by rw [level, map_one]; rfl)
  rw [translate, one, inv_one, one_smul]

theorem apply_mem_of_mem_modularFunctions (hh : h ∈ modularFunctions N O) (hj : jInvariant τ ∈ O) :
    h τ ∈ O := by
  choose lift lift_eq using fun g : SL(2, ZMod N) => exists_coe_eq g⁻¹
  choose F mem F_eq using hh.2
  have form : (fun g => F (lift g)) ∈ weightZeroForms N SL(2, ZMod N) :=
    mem_weightZeroForms.2 fun γ g τ => by
      have level : lift (γ * g) * γ * (lift g)⁻¹ ∈ Gamma N := Gamma_mem'.2 (by simp [lift_eq])
      simpa [F_eq, mul_smul, -ModularGroup.sl_moeb] using congrFun (hh.1 _ level) (lift g • τ)
  have first : F (lift 1) = h := (F_eq _).trans (hh.1 _ (Gamma_mem'.2 (by simp [lift_eq])))
  obtain ⟨a, pole_le⟩ := exists_poleOrderLE_of_finite N fun g => (F (lift g)).series
  have value : 1 ^ a * F (lift 1) τ ∈ O :=
    pow_mul_apply_mem_valuationSubring form (fun _ => mem _) pole_le O.one_mem (by simpa) 1
  simpa [first] using value

theorem mem_modularFunctions_of_mul_pow_mem {z : ℂ} {m : ℕ} (hz : z ∈ O) (hh : MDiff h)
    (mem : h * (fun τ => jInvariant τ - z) ^ m ∈ modularFunctions N O) :
    h ∈ modularFunctions N O := by
  let J := (jFunction N - algebraMap ℂ _ z) ^ m
  obtain ⟨invariant, expansions⟩ : h * J ∈ modularFunctions N O := by simpa [J] using! mem
  have translate (γ : SL(2, ℤ)) : (fun τ => (h * J) (γ • τ)) = (fun τ => h (γ • τ)) * J := by
    simp [J, funext_iff, jInvariant_smul, -ModularGroup.sl_moeb]
  simp only [translate] at invariant expansions
  have monic : StartsWith J.series (m * -N) 1 := by
    simpa [J] using (startsWith_jFunction_sub N z).pow m
  have ne := monic.ne_zero one_ne_zero
  have inv_mem : J.series⁻¹ ∈ coeffSubring O.toSubring := monic.inv_mem_coeffSubring <| by
    simpa [J] using! pow_mem
      (sub_mem (levelOneMonomial_mem_coeffSubring O.toSubring) (single_mem_coeffSubring 0 hz)) m
  refine ⟨fun γ hγ => ?_, fun γ => ?_⟩
  · exact J.hasQExpansion.mul_right_cancel ne (hh.comp_smul γ) hh (invariant γ hγ)
  · obtain ⟨F, F_mem, F_eq⟩ := expansions γ
    have quotient := J.hasQExpansion.of_mul (hh.comp_smul γ) ne (F_eq ▸ F.hasQExpansion)
    exact ⟨quotient.toQSeriesFunction, mul_mem F_mem inv_mem, rfl⟩

def QSeriesFunction.IsConjugate (F : QSeriesFunction N) (σ : ℂ ≃+* ℂ) (F' : QSeriesFunction N) :
    Prop :=
  mapRingHom (σ : ℂ →+* ℂ) F.series = F'.series

section

omit [NeZero N]

variable {F F' G G' : QSeriesFunction N} (hF : F.IsConjugate σ F') (hG : G.IsConjugate σ G')
include hF hG

theorem QSeriesFunction.IsConjugate.add :
    (F + G).IsConjugate σ (F' + G') := (map_add ..).trans congr($hF + $hG)

theorem QSeriesFunction.IsConjugate.mul :
    (F * G).IsConjugate σ (F' * G') := (map_mul ..).trans congr($hF * $hG)

end

theorem QSeriesFunction.IsConjugate.map_apply {F F' : QSeriesFunction N} (conj : F.IsConjugate σ F')
    (invariant : ∀ (γ : SL(2, ℤ)) τ, F (γ • τ) = F τ) (hj : σ (jInvariant τ) = jInvariant τ') :
    σ (F τ) = F' τ' := by
  obtain ⟨a, pole_le⟩ := exists_poleOrderLE_of_finite N fun _ : Unit => F.series
  obtain ⟨Q, -, -, rfl⟩ :=
    exists_eq_aeval_jFunction (S := (⊤ : Subring ℂ)) invariant (pole_le ()) fun _ _ => trivial
  obtain rfl : ∑ n ∈ range (Q.natDegree + 1), σ (Q.coeff n) • jFunction N ^ n = F' := by
    refine QSeriesFunction.series_injective (.trans ?_ conj)
    simp [aeval_eq_sum_range, smul_eq_algebraMap_mul, mapRingHom_algebraMap, jFunction,
      mapRingHom_eq_self_of_mem_coeffSubring_bot (levelOneMonomial_mem_coeffSubring ⊥)]
  simp [eval_eq_sum_range, hj]

theorem _root_.MonoidHom.exists_eq_of_sum_eq {A ι : Type*} [Monoid A] {s : Finset ι}
    {χ ψ : ι → A →* ℂ}
    (sum_eq : ∀ a, ∑ i ∈ s, χ i a = ∑ i ∈ s, ψ i a) {i : ι} (hi : i ∈ s) : ∃ j ∈ s, ψ j = χ i := by
  classical
  have count : ∑ k ∈ s, Finsupp.single (χ k) (1 : ℂ) = ∑ k ∈ s, Finsupp.single (ψ k) 1 :=
    linearIndependent_monoidHom A ℂ (funext fun a => by simpa using sum_eq a)
  have occurs : (∑ k ∈ s, Finsupp.single (χ k) (1 : ℂ)) (χ i) ≠ 0 := by
    simpa [Finsupp.single_apply] using ⟨i, hi, rfl⟩
  simpa [count, Finsupp.single_apply] using occurs

theorem exists_sheet_map_apply_eq_of_isConjugate [Fintype ι] (hj : σ (jInvariant τ) = jInvariant τ')
    (i : ι) : ∃ i' : ι, ∀ f ∈ weightZeroForms N ι, ∀ f' : ι → QSeriesFunction N,
      (∀ i, (f i).IsConjugate σ (f' i)) → σ (f i τ) = f' i' τ' := by
  let pairs : Submonoid ((ι → QSeriesFunction N) × (ι → QSeriesFunction N)) :=
    { carrier := {x | x.1 ∈ weightZeroForms N ι ∧ ∀ i, (x.1 i).IsConjugate σ (x.2 i)}
      mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun i => (hx.2 i).mul (hy.2 i)⟩
      one_mem' := ⟨one_mem _, fun _ => map_one _⟩ }
  let χ (i) : pairs →* ℂ := ⟨⟨fun x => σ (x.1.1 i τ), map_one σ⟩, fun _ _ => map_mul σ _ _⟩
  let ψ (i) : pairs →* ℂ := ⟨⟨fun x => x.1.2 i τ', rfl⟩, fun _ _ => rfl⟩
  have trace (x : pairs) : σ ((∑ i, x.1.1 i) τ) = (∑ i, x.1.2 i) τ' := by
    have conj : (∑ i, x.1.1 i).IsConjugate σ (∑ i, x.1.2 i) := by
      simpa only [QSeriesFunction.IsConjugate, map_sum] using sum_congr rfl fun i _ => x.2.2 i
    exact conj.map_apply (by simpa [powersetCard_one] using sum_prod_apply_smul x.2.1 1) hj
  obtain ⟨i', -, eq⟩ : ∃ i' ∈ univ, ψ i' = χ i :=
    MonoidHom.exists_eq_of_sum_eq (by simpa using! trace) (mem_univ i)
  exact ⟨i', fun f hf f' conj => congr($eq.symm ⟨(f, f'), hf, conj⟩)⟩

end Modular
