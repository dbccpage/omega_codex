import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
noncomputable section
namespace ModularityOverCMFields
namespace LatticeReductionBounds

section count
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def eqProj {R Q : Submodule k V} (h : IsCompl R Q) :
    {f : V →ₗ[k] R // ∀ x : R, f x = x} ≃ (Q →ₗ[k] R) where
  toFun f := f.1.comp Q.subtype
  invFun g := ⟨LinearMap.ofIsCompl h LinearMap.id g, fun x => by
    rw [LinearMap.ofIsCompl_apply_left]; rfl⟩
  left_inv f := Subtype.ext (LinearMap.ofIsCompl_eq h (fun x => (f.2 x).symm) (fun _ => rfl))
  right_inv g := by
    ext x
    simp

theorem card_compl [Finite k] [FiniteDimensional k V] (R : Submodule k V) {a b : ℕ}
    (hR : Module.finrank k R = a) (hV : Module.finrank k V = a + b) :
    Nat.card {P : Submodule k V // IsCompl R P} = Nat.card k ^ (a * b) := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl R
  have hq : Module.finrank k Q = b := by
    have := Submodule.finrank_add_eq_of_isCompl hQ
    omega
  rw [Nat.card_congr ((Submodule.isComplEquivProj R).trans (eqProj hQ)),
    Module.natCard_eq_pow_finrank (K := k), Module.finrank_linearMap, hq, hR, mul_comm]
end count

variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem toOv_apply_of_intV {x : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) (i : Fin n) :
    integralLiftVector x i = ⟨x i, mem_adicCompletionIntegers_iff_valuation_le_one.2 (hx i)⟩ := dif_pos (hx i)

theorem integralVector_add {x y : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) (hy : IsIntegralLocalVector₂ y) : IsIntegralLocalVector₂ (x + y) :=
  fun i => Valuation.map_add_le _ (hx i) (hy i)
theorem integralVector_sub₂ {x y : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) (hy : IsIntegralLocalVector₂ y) : IsIntegralLocalVector₂ (x - y) :=
  fun i => Valuation.map_sub_le _ (hx i) (hy i)
theorem integralVector_smul {c : Ew E w} {x : Fin n → Ew E w} (hc : Valued.v c ≤ 1) (hx : IsIntegralLocalVector₂ x) : IsIntegralLocalVector₂ (c • x) :=
  fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_le_one' hc (hx i)
theorem integralVector_zero₂ : IsIntegralLocalVector₂ (0 : Fin n → Ew E w) := fun i => by simp

theorem reduceVector_add₂ {x y : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) (hy : IsIntegralLocalVector₂ y) :
    residueVector₂ (x + y) = residueVector₂ x + residueVector₂ y := by
  funext i
  show IsLocalRing.residue _ (integralLiftVector (x + y) i) = IsLocalRing.residue _ (integralLiftVector x i) + IsLocalRing.residue _ (integralLiftVector y i)
  rw [← map_add, toOv_apply_of_intV (integralVector_add hx hy), toOv_apply_of_intV hx, toOv_apply_of_intV hy]
  rfl

theorem reduceVector_smul (c : LocalIntegerRing w) {x : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) :
    residueVector₂ (co w c • x) = IsLocalRing.residue _ c • residueVector₂ x := by
  funext i
  show IsLocalRing.residue _ (integralLiftVector (co w c • x) i) = IsLocalRing.residue _ c * IsLocalRing.residue _ (integralLiftVector x i)
  rw [← map_mul, toOv_apply_of_intV (integralVector_smul (int_co c) hx), toOv_apply_of_intV hx]
  rfl

theorem reduceVector_zero₃ : residueVector₂ (0 : Fin n → Ew E w) = 0 := by
  funext i
  exact (residueVector_apply_eq_zero_iff integralVector_zero₂ i).2 (by simp)

theorem reduceVector_sub₂ {x y : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) (hy : IsIntegralLocalVector₂ y) :
    residueVector₂ (x - y) = residueVector₂ x - residueVector₂ y := by
  rw [eq_sub_iff_add_eq, ← reduceVector_add₂ (integralVector_sub₂ hx hy) hy, sub_add_cancel]

theorem reduceVector_smul_eq_zero_of_val_lt_one {c : Ew E w} {x : Fin n → Ew E w} (hc : Valued.v c < 1) (hx : IsIntegralLocalVector₂ x) :
    residueVector₂ (c • x) = 0 := by
  funext i
  refine (residueVector_apply_eq_zero_iff (integralVector_smul hc.le hx) i).2 ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_lt_one_of_lt_of_le hc (hx i)

theorem valuation_uniformizer_lt_one₄ : Valued.v (pw w).val < 1 := by
  rw [valuation_uniformizer₃, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem exists_eq_uniformizer_smul_of_reduce_eq_zero {x : Fin n → Ew E w} (hx : IsIntegralLocalVector₂ x) (h : residueVector₂ x = 0) :
    ∃ b, IsIntegralLocalVector₂ b ∧ x = (pw w).val • b := by
  refine ⟨(pw w).val⁻¹ • x, fun i => ?_, by rw [smul_smul, mul_inv_cancel₀ (pw w).ne_zero, one_smul]⟩
  have h1 := le_exp_neg_one ((residueVector_apply_eq_zero_iff hx i).1 (congrFun h i))
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, valuation_uniformizer₃]
  rwa [inv_mul_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), mul_one]

def ReducedSubspace₂ (U : Submodule (Ew E w) (Fin n → Ew E w)) : Submodule (kw w) (Fin n → kw w) where
  carrier := {s | ∃ x ∈ U, IsIntegralLocalVector₂ x ∧ residueVector₂ x = s}
  add_mem' := by
    rintro _ _ ⟨x, hx, ix, rfl⟩ ⟨y, hy, iy, rfl⟩
    exact ⟨x + y, U.add_mem hx hy, integralVector_add ix iy, reduceVector_add₂ ix iy⟩
  zero_mem' := ⟨0, U.zero_mem, integralVector_zero₂, reduceVector_zero₃⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, ix, rfl⟩
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨co w y • x, U.smul_mem _ hx, integralVector_smul (int_co y) ix, reduceVector_smul y ix⟩

theorem mem_reducedSubspace {U : Submodule (Ew E w) (Fin n → Ew E w)} {s : Fin n → kw w} :
    s ∈ ReducedSubspace₂ U ↔ ∃ x ∈ U, IsIntegralLocalVector₂ x ∧ residueVector₂ x = s := Iff.rfl

end LatticeReductionBounds
end ModularityOverCMFields
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
noncomputable section
namespace ModularityOverCMFields
namespace LatticeReductionBounds
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem prim {x : Fin n → Ew E w} (hx : x ≠ 0) :
    ∃ c : Ew E w, c ≠ 0 ∧ IsIntegralLocalVector₂ (c • x) ∧ residueVector₂ (c • x) ≠ 0 := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hx
  have : Nonempty (Fin n) := ⟨i0⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => Valued.v (x i))
  have hne : x i ≠ 0 := fun e => hi0 (by
    have := hi i0
    rw [e, map_zero, le_zero_iff, map_eq_zero] at this
    exact this)
  have hv : Valued.v (x i) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
  have hint : IsIntegralLocalVector₂ ((x i)⁻¹ • x) := fun j => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hv), mul_one]
    exact hi j
  refine ⟨(x i)⁻¹, inv_ne_zero hne, hint, fun h => ?_⟩
  have := (residueVector_apply_eq_zero_iff hint i).1 (congrFun h i)
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne, map_one] at this
  exact lt_irrefl _ this

theorem finrank_reducedSubspace_le (U : Submodule (Ew E w) (Fin n → Ew E w)) :
    Module.finrank (kw w) (ReducedSubspace₂ U) ≤ Module.finrank (Ew E w) U := by
  let b := Module.finBasis (kw w) (ReducedSubspace₂ U)
  choose x hxU hxI hxr using fun i => mem_reducedSubspace.1 (b i).2
  have hli : LinearIndependent (Ew E w) (fun i => (⟨x i, hxU i⟩ : U)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    by_contra hne
    have : Nonempty (Fin (Module.finrank (kw w) (ReducedSubspace₂ U))) := ⟨i0⟩
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => Valued.v (g i))
    have hgm : g m ≠ 0 := fun e => hne (by
      have := hm i0
      rw [e, map_zero, le_zero_iff, map_eq_zero] at this
      exact this)
    have hv : Valued.v (g m) ≠ 0 := (Valuation.ne_zero_iff _).2 hgm
    have hh : ∀ i, Valued.v ((g m)⁻¹ * g i) ≤ 1 := fun i => by
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hv), mul_one]
      exact hm i
    let hO : _ → LocalIntegerRing w := fun i => ⟨(g m)⁻¹ * g i, mem_adicCompletionIntegers_iff_valuation_le_one.2 (hh i)⟩
    have e : ∑ i, g i • x i = 0 := by
      have := congrArg U.subtype hg
      simpa using this
    have rel : ∀ j, ∑ i, hO i * integralLiftVector (x i) j = 0 := fun j => by
      apply Subtype.ext
      have e2 := congrFun e j
      rw [Finset.sum_apply] at e2
      have e3 : ∑ i, (g m)⁻¹ * g i * x i j = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e2
        simp only [mul_assoc, ← Finset.mul_sum, e2, mul_zero]
      simpa [hO, toOv_apply_of_intV (hxI _)] using e3
    have rel2 : ∑ i, IsLocalRing.residue _ (hO i) • b i = 0 := by
      ext j
      have := congrArg (IsLocalRing.residue (LocalIntegerRing w)) (rel j)
      rw [map_sum, map_zero] at this
      simpa [Submodule.coe_sum, Finset.sum_apply, ← hxr, residueVector₂] using this
    have h0 := Fintype.linearIndependent_iff.1 b.linearIndependent _ rel2 m
    have h1 : hO m = 1 := Subtype.ext (inv_mul_cancel₀ hgm)
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  have := hli.fintype_card_le_finrank
  simpa using this

theorem two_le_finrank_reducedSubspace {U : Submodule (Ew E w) (Fin n → Ew E w)} (hU : Module.finrank (Ew E w) U = 2) :
    2 ≤ Module.finrank (kw w) (ReducedSubspace₂ U) := by
  have hb : U ≠ ⊥ := fun e => by
    rw [e, finrank_bot] at hU
    omega
  obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨c, -, ix, rx⟩ := prim hx0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 rx
  have hk : LinearMap.ker ((LinearMap.proj i : (Fin n → Ew E w) →ₗ[Ew E w] Ew E w).comp U.subtype) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [hU, Module.finrank_self]; omega)
  obtain ⟨y, hyk, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hyi : (y : Fin n → Ew E w) i = 0 := hyk
  obtain ⟨d, -, iy, ry⟩ := prim (x := (y : Fin n → Ew E w)) (fun e => hy0 (Subtype.ext e))
  have h2 : residueVector₂ (d • (y : Fin n → Ew E w)) i = 0 :=
    (residueVector_apply_eq_zero_iff iy i).2 (by simp [hyi])
  have hli : LinearIndependent (kw w) ![(⟨residueVector₂ (c • x), _, U.smul_mem c hxU, ix, rfl⟩ : ReducedSubspace₂ U),
      ⟨residueVector₂ (d • (y : Fin n → Ew E w)), _, U.smul_mem d y.2, iy, rfl⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e := congrArg Subtype.val hst
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at e
    have es : s = 0 := by
      have := congrFun e i
      simp only [Pi.add_apply, Pi.smul_apply, h2, mul_zero, add_zero, Pi.zero_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hi
    refine ⟨es, ?_⟩
    rw [es, zero_smul, zero_add] at e
    exact (smul_eq_zero.1 e).resolve_right ry
  have := hli.fintype_card_le_finrank
  simpa using this

theorem finrank_reducedSubspace_eq_two {U : Submodule (Ew E w) (Fin n → Ew E w)} (hU : Module.finrank (Ew E w) U = 2) :
    Module.finrank (kw w) (ReducedSubspace₂ U) = 2 :=
  le_antisymm (hU ▸ finrank_reducedSubspace_le U) (two_le_finrank_reducedSubspace hU)

theorem mem_lattice_reducedSubspace {U : Submodule (Ew E w) (Fin n → Ew E w)} {y : Fin n → Ew E w} :
    y ∈ Lam (ReducedSubspace₂ U) ↔ ∃ a ∈ {y | IsIntegralLocalVector₂ y} ∩ (U : Set (Fin n → Ew E w)), ∃ b ∈ {y | IsIntegralLocalVector₂ y},
      ∃ c : Ew E w, Valued.v c < 1 ∧ y = a + c • b := by
  constructor
  · rintro ⟨iy, x, hxU, ix, hr⟩
    obtain ⟨b, ib, e⟩ := exists_eq_uniformizer_smul_of_reduce_eq_zero (integralVector_sub₂ iy ix) (by rw [reduceVector_sub₂ iy ix, hr, sub_self])
    exact ⟨x, ⟨ix, hxU⟩, b, ib, _, valuation_uniformizer_lt_one₄, by rw [← e, add_sub_cancel]⟩
  · rintro ⟨a, ⟨ia, haU⟩, b, ib, c, hc, rfl⟩
    have i2 := integralVector_smul hc.le ib
    refine ⟨integralVector_add ia i2, a, haU, ia, ?_⟩
    rw [reduceVector_add₂ ia i2, reduceVector_smul_eq_zero_of_val_lt_one hc ib, add_zero]

theorem smul_mem_preimageLattice₂ {P : Submodule (kw w) (Fin n → kw w)} {c : Ew E w} {x : Fin n → Ew E w}
    (hc : Valued.v c ≤ 1) (hx : x ∈ Lam P) : c • x ∈ Lam P := by
  refine ⟨integralVector_smul hc hx.1, ?_⟩
  have := reduceVector_smul (⟨c, mem_adicCompletionIntegers_iff_valuation_le_one.2 hc⟩ : LocalIntegerRing w) hx.1
  rw [show co w ⟨c, mem_adicCompletionIntegers_iff_valuation_le_one.2 hc⟩ = c from rfl] at this
  rw [this]
  exact P.smul_mem _ hx.2

theorem key {U : Submodule (Ew E w) (Fin 4 → Ew E w)} {P : Submodule (kw w) (Fin 4 → kw w)}
    {M : Set (Fin 4 → Ew E w)} (hM : ∀ y, y ∈ M ↔ (pw w).val • y ∈ Lam P)
    (hR : Module.finrank (kw w) (ReducedSubspace₂ U) = 2) (hP : Module.finrank (kw w) P = 2) :
    (∀ y, IsIntegralLocalVector₂ y ↔ ∃ a ∈ M ∩ (U : Set (Fin 4 → Ew E w)), ∃ b ∈ M, ∃ c : Ew E w,
      Valued.v c < 1 ∧ y = a + c • b) ↔ IsCompl (ReducedSubspace₂ U) P := by
  have hp0 := (pw w).ne_zero
  have hcb : ∀ {b : Fin 4 → Ew E w} {c : Ew E w}, b ∈ M → Valued.v c < 1 → c • b ∈ Lam P := fun {b c} hb hc => by
    have h1 : Valued.v ((pw w).val⁻¹ * c) ≤ 1 := by
      rw [map_mul, map_inv₀, valuation_uniformizer₃, inv_mul_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), mul_one]
      exact le_exp_neg_one hc
    have := smul_mem_preimageLattice₂ h1 ((hM b).1 hb)
    rwa [smul_smul, mul_assoc, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
  have hint : ∀ {y : Fin 4 → Ew E w}, IsIntegralLocalVector₂ y → y ∈ M := fun {y} hy => (hM y).2
    ⟨integralVector_smul valuation_uniformizer_lt_one₄.le hy, by rw [reduceVector_smul_eq_zero_of_val_lt_one valuation_uniformizer_lt_one₄ hy]; exact P.zero_mem⟩
  constructor
  · intro H
    have hsup : ReducedSubspace₂ U ⊔ P = ⊤ := by
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨y, iy, rfl⟩ := exists_integral_residueVector_eq z
      obtain ⟨a, ⟨ha, haU⟩, b, hb, c, hc, rfl⟩ := (H y).1 iy
      have ia : IsIntegralLocalVector₂ a := (H a).2 ⟨a, ⟨ha, haU⟩, 0, hint integralVector_zero₂, 0, by simp, by simp⟩
      have h2 := hcb hb hc
      rw [reduceVector_add₂ ia h2.1]
      exact Submodule.add_mem_sup ⟨a, haU, ia, rfl⟩ h2.2
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (ReducedSubspace₂ U) P
    rw [hsup, finrank_top, hR, hP, Module.finrank_fin_fun] at hd
    have hinf : ReducedSubspace₂ U ⊓ P = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact ⟨disjoint_iff.2 hinf, codisjoint_iff.2 hsup⟩
  · intro hC y
    constructor
    · intro iy
      have : residueVector₂ y ∈ ReducedSubspace₂ U ⊔ P := by
        rw [hC.sup_eq_top]
        trivial
      obtain ⟨r, ⟨x, hxU, ix, rfl⟩, p, hp, e⟩ := Submodule.mem_sup.1 this
      have h3 : y - x ∈ Lam P := ⟨integralVector_sub₂ iy ix, by
        rw [reduceVector_sub₂ iy ix, ← e, add_sub_cancel_left]; exact hp⟩
      refine ⟨x, ⟨hint ix, hxU⟩, (pw w).val⁻¹ • (y - x), (hM _).2 ?_, _, valuation_uniformizer_lt_one₄, ?_⟩
      · rwa [smul_smul, mul_inv_cancel₀ hp0, one_smul]
      · rw [smul_smul, mul_inv_cancel₀ hp0, one_smul, add_sub_cancel]
    · rintro ⟨a, ⟨ha, haU⟩, b, hb, c, hc, rfl⟩
      have h1 := (hM a).1 ha
      have h2 : residueVector₂ ((pw w).val • a) = 0 :=
        (Submodule.disjoint_def.1 hC.disjoint) _ ⟨_, U.smul_mem _ haU, h1.1, rfl⟩ h1.2
      obtain ⟨a', ia', e⟩ := exists_eq_uniformizer_smul_of_reduce_eq_zero h1.1 h2
      rw [smul_right_injective _ hp0 e]
      exact integralVector_add ia' (hcb hb hc).1

end LatticeReductionBounds
end ModularityOverCMFields
end
end
