import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AsaiProductHolomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
section
open Topology
noncomputable section
namespace CyclicBaseChange.A.AsaiOrderAnalysis
def HasNonvanishingEntireExtension (P a : ℂ → ℂ) : Prop := ∃ (Φ : ℂ → ℂ) (x : ℝ), Differentiable ℂ Φ ∧ (∀ s : ℂ, 1 ≤ s.re → Φ s ≠ 0) ∧
  ∀ z : ℂ, x < z.re → Φ z = P z * a z
theorem idt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (x₀ : ℝ) (h : ∀ s : ℂ, x₀ < s.re → f s = g s) : f = g := by
  have o : {s : ℂ | x₀ < s.re} ∈ 𝓝 ((x₀ + 1 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z)
    (Filter.eventually_of_mem o fun s hs => h s hs)
theorem sp {f a : ℂ → ℂ} {c : ℂ} {x : ℝ} (hf : Differentiable ℂ f) (h : ∀ z : ℂ, x < z.re → f z = (z - c) * a z) (h0 : f c = 0) :
    ∃ (Φ : ℂ → ℂ) (y : ℝ), Differentiable ℂ Φ ∧ ∀ z : ℂ, y < z.re → Φ z = a z := by
  refine ⟨dslope f c, max x c.re, ?_, fun z hz => ?_⟩
  · have := (Complex.differentiableOn_dslope (s := Set.univ) (f := f) (c := c) Filter.univ_mem).2 hf.differentiableOn
    exact differentiableOn_univ.1 this
  · have hx : x < z.re := lt_of_le_of_lt (le_max_left _ _) hz
    have hc : c.re < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have ne : z ≠ c := fun e => by rw [e] at hc; exact lt_irrefl _ hc
    have ne' : z - c ≠ 0 := sub_ne_zero.2 ne
    rw [dslope_of_ne _ ne, slope_def_field, h0, sub_zero, h z hx]
    field_simp
theorem nz_l {p q L : ℂ → ℂ} (e : ∀ s, L s = p s * q s) {s : ℂ} (h : L s ≠ 0) : p s ≠ 0 := fun c => h (by rw [e, c, zero_mul])
theorem nz_r {p q L : ℂ → ℂ} (e : ∀ s, L s = p s * q s) {s : ℂ} (h : L s ≠ 0) : q s ≠ 0 := fun c => h (by rw [e, c, mul_zero])
theorem core_none {f g a b L : ℂ → ℂ} {c₁ c₂ : ℂ} {x : ℝ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ha : ∀ z : ℂ, x < z.re → f z = (z - c₁) * a z) (hb : ∀ z : ℂ, x < z.re → g z = (z - c₂) * b z)
    (hL : Differentiable ℂ L) (hL0 : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) (hab : ∀ z : ℂ, x < z.re → L z = a z * b z)
    (n1 : f c₁ = 0) (n2 : g c₂ = 0) : HasNonvanishingEntireExtension 1 a ∧ HasNonvanishingEntireExtension 1 b := by
  obtain ⟨Φ, y, dΦ, eΦ⟩ := sp hf ha n1
  obtain ⟨Ψ, y', dΨ, eΨ⟩ := sp hg hb n2
  have e : L = fun s => Φ s * Ψ s := idt hL (dΦ.mul dΨ) (max x (max y y')) fun s hs => by
    have h1 : x < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have h2 : max y y' < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    rw [hab s h1, eΦ s (lt_of_le_of_lt (le_max_left _ _) h2), eΨ s (lt_of_le_of_lt (le_max_right _ _) h2)]
  have e' : ∀ s, L s = Φ s * Ψ s := fun s => congrFun e s
  exact ⟨⟨Φ, y, dΦ, fun s hs => nz_l e' (hL0 s hs), fun z hz => by simp [eΦ z hz]⟩,
    ⟨Ψ, y', dΨ, fun s hs => nz_r e' (hL0 s hs), fun z hz => by simp [eΨ z hz]⟩⟩
theorem core_pole {f g a b F : ℂ → ℂ} {c₁ c₂ c : ℂ} {x : ℝ} (hc : 1 ≤ c.re) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ha : ∀ z : ℂ, x < z.re → f z = (z - c₁) * a z) (hb : ∀ z : ℂ, x < z.re → g z = (z - c₂) * b z)
    (hF : Differentiable ℂ F) (hF0 : ∀ s : ℂ, 1 ≤ s.re → F s ≠ 0) (hab : ∀ z : ℂ, x < z.re → F z = (z - c) * (a z * b z))
    (n1 : f c₁ ≠ 0 → c₁ = c) (n2 : g c₂ ≠ 0 → c₂ = c) :
    (HasNonvanishingEntireExtension (fun s => s - c) a ∧ HasNonvanishingEntireExtension 1 b) ∨ (HasNonvanishingEntireExtension 1 a ∧ HasNonvanishingEntireExtension (fun s => s - c) b) := by
  have dl : Differentiable ℂ fun s : ℂ => s - c := by fun_prop
  by_cases u : f c₁ = 0
  · obtain ⟨Φ, y, dΦ, eΦ⟩ := sp hf ha u
    by_cases v : g c₂ = 0
    · exfalso
      obtain ⟨Ψ, y', dΨ, eΨ⟩ := sp hg hb v
      have e : F = fun s => (s - c) * (Φ s * Ψ s) := idt hF (dl.mul (dΦ.mul dΨ)) (max x (max y y')) fun s hs => by
        have h1 : x < s.re := lt_of_le_of_lt (le_max_left _ _) hs
        have h2 : max y y' < s.re := lt_of_le_of_lt (le_max_right _ _) hs
        rw [hab s h1, eΦ s (lt_of_le_of_lt (le_max_left _ _) h2), eΨ s (lt_of_le_of_lt (le_max_right _ _) h2)]
      exact hF0 c hc (by rw [e]; simp)
    · right
      have cc := n2 v
      subst cc
      have e : F = fun s => Φ s * g s := idt hF (dΦ.mul hg) (max x y) fun s hs => by
        have h1 : x < s.re := lt_of_le_of_lt (le_max_left _ _) hs
        rw [hab s h1, eΦ s (lt_of_le_of_lt (le_max_right _ _) hs), hb s h1]; ring
      have e' : ∀ s, F s = Φ s * g s := fun s => congrFun e s
      exact ⟨⟨Φ, y, dΦ, fun s hs => nz_l e' (hF0 s hs), fun z hz => by simp [eΦ z hz]⟩,
        ⟨g, x, hg, fun s hs => nz_r e' (hF0 s hs), hb⟩⟩
  · have cc := n1 u
    subst cc
    by_cases v : g c₂ = 0
    · left
      obtain ⟨Ψ, y', dΨ, eΨ⟩ := sp hg hb v
      have e : F = fun s => f s * Ψ s := idt hF (hf.mul dΨ) (max x y') fun s hs => by
        have h1 : x < s.re := lt_of_le_of_lt (le_max_left _ _) hs
        rw [hab s h1, eΨ s (lt_of_le_of_lt (le_max_right _ _) hs), ha s h1]; ring
      have e' : ∀ s, F s = f s * Ψ s := fun s => congrFun e s
      exact ⟨⟨f, x, hf, fun s hs => nz_l e' (hF0 s hs), ha⟩,
        ⟨Ψ, y', dΨ, fun s hs => nz_r e' (hF0 s hs), fun z hz => by simp [eΨ z hz]⟩⟩
    · exfalso
      have cc := n2 v
      subst cc
      have e : (fun s => f s * g s) = fun s => (s - c₂) * F s := idt (hf.mul hg) (dl.mul hF) x fun s hs => by
        rw [ha s hs, hb s hs, hab s hs]; ring
      have := congrFun e c₂
      simp only [sub_self, zero_mul] at this
      exact (mul_ne_zero u v) this
end CyclicBaseChange.A.AsaiOrderAnalysis
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiOrderAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open CMBaseChange (aE asaiFactor_split asaiFactor_of_unique_place asaiEuler_eq_asaiFactor_satake IsSplitOrInertPlace eventually_goodPlace_quadratic tau tens_smul eval_asaiPolynomial_map_mul eval_eulerPolynomial_map_mul asaiPolynomial_def e2 e2_cons e2_zero tens_cons eulerPolynomial_add_eq_mul asP)
open BaseChangeAndInduction.UnitarityOfLifts (one_lt_residueCard₁₁ cpow_pow residueCard_eq_pow_inertiaDeg₂ place_cases)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
abbrev CuspFormTwist (ρ : CF k') (g : Hecke k') : CF k' := cf (ρ.f.tw g) ρ.2
theorem isobaricSatake_singleton₄ (ρ : CF k') (w : AutomorphicTensorProduct.Pl k') : satI {ρ} w = sat (ρ.f.loc w) := by simp [satI]
theorem sat_tw_ae (hG : Glob) (ρ : CF k') (g : Hecke k') :
    ∀ᶠ w in cofinite, sat ((CuspFormTwist ρ g).f.loc w) = (sat (ρ.f.loc w)).map (cx g w * ·) := by
  filter_upwards [UnitarityOfLifts.glob_sph hG ρ, UnitarityOfLifts.glob_sph hG (CuspFormTwist ρ g)] with w a b
  rw [show (CuspFormTwist ρ g).f = ρ.f.tw g from rfl, SupportCharacterSeparation.sat_tw hG ρ.f ρ.2 g a b]
  exact Multiset.map_congr rfl fun x _ => mul_comm _ _
theorem heckeUniformizerValue_ne_zero (g : Hecke k') (w : AutomorphicTensorProduct.Pl k') : cx g w ≠ 0 := Units.ne_zero _
theorem gp2 (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) : ∀ᶠ v in cofinite,
    (∃ w₁ w₂, w₁ ≠ w₂ ∧ ov C.le v = {w₁, w₂} ∧ fd C.le w₁ = 1 ∧ fd C.le w₂ = 1 ∧ tau σ w₁ = w₂ ∧ tau σ w₂ = w₁ ∧ cx η v = 1) ∨
    (∃ w, ov C.le v = {w} ∧ fd C.le w = 2 ∧ tau σ w = w ∧ cx η v = -1) := by
  filter_upwards [eventually_goodPlace_quadratic hPl C, LocalCoefficients.BaseChangeRankOne.unr_ae η] with v g hur
  rcases place_cases hPl C Nat.prime_two v hur with ⟨-, h1, hc, -⟩ | ⟨w, hw, -, hp⟩
  · rcases g with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨w, e, -, -⟩
    · exact Or.inl ⟨w₁, w₂, ne, e, f1, f2, t1, t2, h1⟩
    · rw [e] at hc; simp at hc
  · rcases g with ⟨w₁, w₂, ne, e, -⟩ | ⟨w', e, f, t⟩
    · exfalso
      rw [hw] at e
      have a1 : w₁ ∈ ({w} : Finset (AutomorphicTensorProduct.Pl k')) := by rw [e]; simp
      have a2 : w₂ ∈ ({w} : Finset (AutomorphicTensorProduct.Pl k')) := by rw [e]; simp
      simp only [Finset.mem_singleton] at a1 a2
      exact ne (a1.trans a2.symm)
    · exact Or.inr ⟨w', e, f, t, hp.eq_neg_one_of_two_right⟩
theorem eval_tw (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (g : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) : ∀ᶠ v in cofinite, ∀ z : ℂ,
    evq v (CMBaseChange.asE C.le {CuspFormTwist ρ g} v) z = (CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)) := by
  filter_upwards [eventually_goodPlace_quadratic hPl C, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le (sat_tw_ae hG ρ g), hc] with v gp hs hc z
  rw [asaiEuler_eq_asaiFactor_satake, asaiEuler_eq_asaiFactor_satake, evq]
  rcases gp with ⟨w₁, w₂, ne, e, -⟩ | ⟨w, e, -⟩
  · have m1 : w₁ ∈ ov C.le v := by rw [e]; simp
    have m2 : w₂ ∈ ov C.le v := by rw [e]; simp
    rw [e, Finset.prod_pair ne] at hc
    rw [asaiFactor_split _ _ _ ne e, asaiFactor_split _ _ _ ne e]
    simp only [isobaricSatake_singleton₄]
    rw [hs w₁ m1, hs w₂ m2, tens_smul, eval_eulerPolynomial_map_mul, hc]
  · have m1 : w ∈ ov C.le v := by rw [e]; simp
    rw [e, Finset.prod_singleton] at hc
    rw [asaiFactor_of_unique_place _ _ _ e, asaiFactor_of_unique_place _ _ _ e]
    simp only [isobaricSatake_singleton₄]
    rw [hs w m1, eval_asaiPolynomial_map_mul, hc]
theorem tens_sq (T : Multiset ℂ) : tens T T = T.map (· ^ 2) + e2 T + e2 T := by
  induction T using Multiset.induction_on with
  | empty => simp [tens, e2_zero]
  | cons a T ih =>
    rw [tens_cons, AutomorphicTensorProduct.b7_tens_comm T, tens_cons, ih, e2_cons, Multiset.map_cons, Multiset.map_cons, pow_two,
      ← Multiset.singleton_add, ← Multiset.singleton_add]
    abel
theorem eul_neg (T : Multiset ℂ) (y : ℂ) : (eulerPolynomial₂ T).eval y * (eulerPolynomial₂ T).eval (-y) = (eulerPolynomial₂ (T.map (· ^ 2))).eval (y ^ 2) := by
  induction T using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a T ih =>
    rw [Multiset.map_cons]
    simp only [eulerPolynomial₂, Multiset.map_cons, Multiset.prod_cons, eval_mul] at ih ⊢
    rw [← ih]
    simp
    ring
theorem asaiPoly_eval_mul_eval_neg (T : Multiset ℂ) (y : ℂ) : (asP T).eval y * (asP T).eval (-y) = (eulerPolynomial₂ (tens T T)).eval (y ^ 2) := by
  rw [tens_sq, eulerPolynomial_add_eq_mul, eulerPolynomial_add_eq_mul, asaiPolynomial_def, eval_mul, eval_mul, eval_mul, eval_mul, expand_eval, expand_eval, neg_sq, ← eul_neg]
  ring
theorem asai_mul_twisted_asai_eq_prod_rankinSelberg (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (g : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) : ∀ᶠ v in cofinite, ∀ z : ℂ,
    (CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)) * (CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)) =
      ∏ w ∈ ov C.le v, (eulerPolynomial₂ (tens (sat ((CuspFormTwist ρ g).f.loc w)) (sat ((CuspFormTwist ρ g).f.loc (tau σ w))))).eval ((SymplecticTransfer.qv w : ℂ) ^ (-z)) := by
  filter_upwards [gp2 hPl C, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le (sat_tw_ae hG ρ g), hc] with v gp hs hc z
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith [one_lt_residueCard₁₁ v]
  rw [asaiEuler_eq_asaiFactor_satake]
  rcases gp with ⟨w₁, w₂, ne, e, f1, f2, t1, t2, h1⟩ | ⟨w, e, f, t, h1⟩
  · have m1 : w₁ ∈ ov C.le v := by rw [e]; simp
    have m2 : w₂ ∈ ov C.le v := by rw [e]; simp
    have u1 := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m1
    have u2 := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m2
    have e1 : SymplecticTransfer.qv w₁ = SymplecticTransfer.qv v := by rw [residueCard_eq_pow_inertiaDeg₂ C.le w₁, u1, f1, pow_one]
    have e2' : SymplecticTransfer.qv w₂ = SymplecticTransfer.qv v := by rw [residueCard_eq_pow_inertiaDeg₂ C.le w₂, u2, f2, pow_one]
    rw [e, Finset.prod_pair ne] at hc
    rw [e, Finset.prod_pair ne, t1, t2, hs w₁ m1, hs w₂ m2, tens_smul, tens_smul, eval_eulerPolynomial_map_mul, eval_eulerPolynomial_map_mul, e1, e2',
      asaiFactor_split _ _ _ ne e, h1, mul_one, mul_comm (cx g w₂), hc, AutomorphicTensorProduct.b7_tens_comm (sat (ρ.f.loc w₂))]
    simp only [isobaricSatake_singleton₄]
  · have m1 : w ∈ ov C.le v := by rw [e]; simp
    have u1 := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m1
    have e1 : SymplecticTransfer.qv w = SymplecticTransfer.qv v ^ 2 := by rw [residueCard_eq_pow_inertiaDeg₂ C.le w, u1, f]
    rw [e, Finset.prod_singleton] at hc
    rw [e, Finset.prod_singleton, t, hs w m1, tens_smul, eval_eulerPolynomial_map_mul, asaiFactor_of_unique_place _ _ _ e, h1, e1,
      show (((SymplecticTransfer.qv v ^ 2 : ℝ)) : ℂ) ^ (-z) = ((SymplecticTransfer.qv v : ℂ) ^ (-z)) ^ 2 from cpow_pow _ q0 2 z, hc]
    simp only [isobaricSatake_singleton₄]
    rw [show c v * -1 * (SymplecticTransfer.qv v : ℂ) ^ (-z) = -(c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)) by ring, asaiPoly_eval_mul_eval_neg]
    congr 1
    ring
end CyclicBaseChange.A.AsaiOrderAnalysis
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.AsaiOrderAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open CMBaseChange (eventually_goodPlace_quadratic)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def E (G : AutomorphicTensorProduct.Pl k' → Prop) (σ : k' ≃+* k') (ρ₁ : CF k') (t : ℝ) : Prop := ∀ᶠ w in cofinite, G w →
  (sat (ρ₁.f.loc (CMBaseChange.tau σ w))).map (((SymplecticTransfer.qv w : ℂ) ^ (-((t : ℂ) * Complex.I))) * ·) = (sat (ρ₁.f.loc w)).map (·⁻¹)
theorem q_ne (w : AutomorphicTensorProduct.Pl k') (t : ℝ) : (SymplecticTransfer.qv w : ℂ) ^ ((t : ℂ) * Complex.I) ≠ 0 := by
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  rw [Complex.cpow_def_of_ne_zero q0]
  exact Complex.exp_ne_zero _
theorem map_inj {u : ℂ} (hu : u ≠ 0) {X Y : Multiset ℂ} : X = Y ↔ X.map (u * ·) = Y.map (u * ·) :=
  ⟨fun e => by rw [e], fun e => Multiset.map_injective (mul_right_injective₀ hu) e⟩
theorem ms1 (A B : Multiset ℂ) {r : ℂ} (hr : r ≠ 0) : A.map (r⁻¹ * ·) = B.map (·⁻¹) ↔ A = B.map fun x => r * x⁻¹ := by
  rw [map_inj hr, Multiset.map_map, Multiset.map_map]
  have e : ((r * ·) ∘ (r⁻¹ * ·) : ℂ → ℂ) = id := by funext x; simp [hr]
  rw [e, Multiset.map_id]
  rfl
theorem ms2 (A B : Multiset ℂ) (a : ℂ) {b r : ℂ} (hb : b ≠ 0) (hr : r ≠ 0) :
    (A.map (a * ·)).map (r⁻¹ * ·) = (B.map (b * ·)).map (·⁻¹) ↔ A.map ((a * b) * ·) = B.map fun x => r * x⁻¹ := by
  rw [map_inj (mul_ne_zero hr hb), Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  have e1 : ((r * b * ·) ∘ (r⁻¹ * ·) ∘ (a * ·) : ℂ → ℂ) = ((a * b) * ·) := by
    funext x; simp only [Function.comp]; field_simp
  have e2 : ((r * b * ·) ∘ (·⁻¹) ∘ (b * ·) : ℂ → ℂ) = fun x => r * x⁻¹ := by
    funext x; simp only [Function.comp, mul_inv]; field_simp
  simp only [Function.comp_assoc] at e1 e2 ⊢
  rw [e1, e2]
theorem E_one (h : k ≤ k') (G : AutomorphicTensorProduct.Pl k' → Prop) (ρ₁ : CF k') (t : ℝ) : E G σ ρ₁ t ↔ IsConjugateSelfDualTwist₂ G h σ ρ₁ (fun _ => 1) t := by
  unfold E IsConjugateSelfDualTwist₂
  refine Filter.eventually_congr (Eventually.of_forall fun w => imp_congr_right fun _ => ?_)
  rw [Complex.cpow_neg, ms1 _ _ (q_ne w t), isobaricSatake_singleton₄, isobaricSatake_singleton₄]
  simp
theorem tt (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) : ∀ᶠ w in cofinite, CMBaseChange.tau σ (CMBaseChange.tau σ w) = w :=
  (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).2 (by filter_upwards [eventually_goodPlace_quadratic hPl C] with v g w hw using (CMBaseChange.tau_tau g hw).2)
theorem at_tau (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {Q : AutomorphicTensorProduct.Pl k' → Prop} (h : ∀ᶠ w in cofinite, Q w) :
    ∀ᶠ w in cofinite, Q (CMBaseChange.tau σ w) := by
  refine (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).2 ?_
  filter_upwards [(BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).1 h, eventually_goodPlace_quadratic hPl C] with v a g w hw using a _ (CMBaseChange.tau_tau g hw).1
theorem E_tw (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (g : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ w in cofinite, cx g (CMBaseChange.tau σ w) * cx g w = c (und C.le w) ^ fd C.le w) (G : AutomorphicTensorProduct.Pl k' → Prop) (t : ℝ) :
    E G σ (CuspFormTwist ρ g) t ↔ IsConjugateSelfDualTwist₂ G C.le σ ρ c t := by
  unfold E IsConjugateSelfDualTwist₂
  refine Filter.eventually_congr ?_
  filter_upwards [sat_tw_ae hG ρ g, at_tau hPl C (sat_tw_ae hG ρ g), hc] with w a b d
  refine imp_congr_right fun _ => ?_
  rw [a, b, isobaricSatake_singleton₄, isobaricSatake_singleton₄, Complex.cpow_neg, ms2 _ _ _ (heckeUniformizerValue_ne_zero g w) (q_ne w t), d]
theorem eventually_cx_tau_mul_cx (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (g : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) :
    ∀ᶠ w in cofinite, cx g (CMBaseChange.tau σ w) * cx g w = c (und C.le w) ^ fd C.le w := by
  refine (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).2 ?_
  filter_upwards [eventually_goodPlace_quadratic hPl C, hc] with v gp hc w hw
  rw [BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw]
  rcases gp with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨w', e, f, t⟩
  · rw [e, Finset.prod_pair ne] at hc
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [t1, f1, pow_one, mul_comm, hc]
    · rw [t2, f2, pow_one, hc]
  · rw [e, Finset.prod_singleton] at hc
    rw [e, Finset.mem_singleton] at hw
    subst hw
    rw [t, f, hc, pow_two]
theorem split_fd (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) :
    ∀ᶠ w in cofinite, CMBaseChange.tau σ w ≠ w → fd C.le w = 1 ∧ cx η (und C.le w) = 1 := by
  refine (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).2 ?_
  filter_upwards [gp2 hPl C] with v gp w hw n
  rw [BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw]
  rcases gp with ⟨w₁, w₂, ne, e, f1, f2, t1, t2, h1⟩ | ⟨w', e, f, t, h1⟩
  · rw [e, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨f1, h1⟩
    · exact ⟨f2, h1⟩
  · rw [e, Finset.mem_singleton] at hw
    subst hw
    exact absurd t n
theorem isConjugateSelfDualTwist_of_mul_quadraticChar (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (t : ℝ)
    (h : IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ ρ (fun v => c v * cx η v) t) : IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ ρ c t := by
  unfold IsConjugateSelfDualTwist₂ at h ⊢
  filter_upwards [h, split_fd hPl C] with w a b n
  obtain ⟨f, e⟩ := b n
  have := a n
  simp only [f, pow_one, e, mul_one] at this ⊢
  exact this
theorem sat_c (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ₁ : CF k') (u : ρ₁.f.Unitary) :
    ∀ᶠ w in cofinite, ((ρ₁.f.cj σ).loc w).Sph ∧ sat ((ρ₁.f.cj σ).loc w) = sat (ρ₁.f.loc (CMBaseChange.tau σ w)) := by
  filter_upwards [tt hPl C, at_tau hPl C (UnitarityOfLifts.glob_sph I.glob ρ₁)] with w a b
  have c := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp ρ₁.f ρ₁.2 u σ (CMBaseChange.tau σ w) b
  rw [show below σ.toRingHom (CMBaseChange.tau σ w) = w from a] at c
  exact c
theorem sides (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ₁ : CF k') (u : ρ₁.f.Unitary) (t : ℝ) :
    ∀ᶠ w in cofinite, sat (((ρ₁.f.cj σ).twAbs ((t : ℂ) * Complex.I)).loc w) =
      (sat (ρ₁.f.loc (CMBaseChange.tau σ w))).map (((SymplecticTransfer.qv w : ℂ) ^ (-((t : ℂ) * Complex.I))) * ·) ∧
      sat (ρ₁.f.dual.loc w) = (sat (ρ₁.f.loc w)).map (·⁻¹) := by
  filter_upwards [UnitarityOfLifts.glob_sph I.glob ρ₁, sat_c I hPl C ρ₁ u] with w c d
  refine ⟨?_, (AutomorphicTensorProduct.sat_dual I.glob I.exp ρ₁.2 u c).2⟩
  rw [AutomorphicTensorProduct.sat_twAbs I ρ₁.2 _ d.1 (AutomorphicTensorProduct.Sl.sph_abs _ d.1), d.2]
theorem satake_relation_of_dual_conj (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ₁ : CF k') (u : ρ₁.f.Unitary) (t : ℝ) (G : AutomorphicTensorProduct.Pl k' → Prop)
    (d : RankinSelbergTheory.Du ρ₁.f (ρ₁.f.cj σ) t) : E G σ ρ₁ t := by
  obtain ⟨h, e⟩ := d
  have e' : (ρ₁.f.cj σ).twAbs ((t : ℂ) * Complex.I) = ρ₁.f.dual := e
  unfold E
  filter_upwards [sides I hPl C ρ₁ u t] with w a _
  rw [← a.1, ← a.2, e']
theorem dual_conj_of_satake_relation_split (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (hS : SplitStrongMultiplicityOne₃) (hCM : IsCMField k) (ρ₁ : CF k') (u : ρ₁.f.Unitary) (t : ℝ)
    (h : E (fun w => CMBaseChange.tau σ w ≠ w) σ ρ₁ t) : RankinSelbergTheory.Du ρ₁.f (ρ₁.f.cj σ) t := by
  have key := hS k k' s σ η C (Or.inr hCM) (cf ((ρ₁.f.cj σ).twAbs ((t : ℂ) * Complex.I)) ρ₁.2) (cf ρ₁.f.dual ρ₁.2)
    ((AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u σ).abs t) u.dual (by
      unfold E at h
      filter_upwards [sides I hPl C ρ₁ u t, h] with w a b n
      rw [isobaricSatake_singleton₄, isobaricSatake_singleton₄]
      exact a.1.trans ((b n).trans a.2.symm))
  have e1 := congrArg Subtype.val key
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj e1).2⟩
theorem dual_twist_parameter_unique (hP : RankinSelbergTheory.Part) {n m : ℕ} (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (S) (α β) (hn : 0 < n) (hm : 0 < m)
    (u : π.Unitary) (u' : π'.Unitary) (a : RankinSelbergTheory.Sat π S α) (b : RankinSelbergTheory.Sat π' S β) {t t' : ℝ} (d : RankinSelbergTheory.Du π π' t) (d' : RankinSelbergTheory.Du π π' t') : t = t' := by
  have P := hP k n m π π' S α β hn hm u u' a b
  obtain ⟨f, L, hf, -, hL, hf0, e⟩ := P.2 t d
  obtain ⟨f', L', hf', -, hL', -, e'⟩ := P.2 t' d'
  have id := idt (f := fun s => f s * (s - 1 - t' * Complex.I)) (g := fun s => f' s * (s - 1 - t * Complex.I))
    (hf.mul (by fun_prop)) (hf'.mul (by fun_prop)) 1 fun s hs => by
      have : L s = L' s := (hL s hs).unique (hL' s hs)
      rw [e s hs, e' s hs, this]; ring
  have h1 := congrFun id (1 + t * Complex.I)
  have z1 : (1 + (t : ℂ) * Complex.I) - 1 - t * Complex.I = 0 := by ring
  simp only [z1, mul_zero] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left (hf0 _ (by simp))
  have h3 : ((t : ℂ) - t') * Complex.I = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.1 h3).resolve_right Complex.I_ne_zero
  exact_mod_cast sub_eq_zero.1 h4
theorem eulerFactor_eq_asai_mul_twisted_asai (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (g : Hecke k') (u : (CuspFormTwist ρ g).f.Unitary) (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) : ∀ᶠ v in cofinite, ∀ z : ℂ,
    ∏ w ∈ ov C.le v, (RankinSelbergTheory.eul (UnitarityOfLifts.sa I.glob (CuspFormTwist ρ g) w) (UnitarityOfLifts.sa I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹ =
    ((CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹ * ((CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹ := by
  filter_upwards [asai_mul_twisted_asai_eq_prod_rankinSelberg I.glob hPl C ρ g c hc, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le ((UnitarityOfLifts.glob_sph I.glob (CuspFormTwist ρ g)).and (sat_c I hPl C (CuspFormTwist ρ g) u))] with v a b z
  rw [← mul_inv, a z, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨s1, s2, s3⟩ := b w hw
  have e1 : sat (((CuspFormTwist ρ g).f.cj σ).loc w) = ms (UnitarityOfLifts.sa I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) := (UnitarityOfLifts.sa_spec I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w s2).2
  rw [← s3, (UnitarityOfLifts.sa_spec I.glob (CuspFormTwist ρ g) w s1).2, e1, UnitarityOfLifts.eval_tens]
end CyclicBaseChange.A.AsaiOrderAnalysis
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AsaiOrderAnalysis
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
namespace AsaiOrderAnalysis
def PartialAsaiProduct (h : k ≤ k') (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (S : Finset (AutomorphicTensorProduct.Pl k)) (z : ℂ) : ℂ :=
  ∏' v : {v // v ∉ S}, ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹
theorem asaiL_of_hasProd {h : k ≤ k'} {ρ : CF k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {S : Finset (AutomorphicTensorProduct.Pl k)} {P : ℂ → ℂ} {X : ℝ}
    (H : HasNonvanishingEntireExtension P (PartialAsaiProduct h ρ c S))
    (p : ∀ z : ℂ, X < z.re → HasProd (fun v : {v // v ∉ S} => ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹) (PartialAsaiProduct h ρ c S z)) :
    AsL h ρ c S P := by
  obtain ⟨Φ, x, d, n, e⟩ := H
  exact ⟨Φ, max x X, d, n, fun z hz => ⟨PartialAsaiProduct h ρ c S z, p z (lt_of_le_of_lt (le_max_right _ _) hz), e z (lt_of_le_of_lt (le_max_left _ _) hz)⟩⟩
theorem pa {h : k ≤ k'} {ρ₁ ρ : CF k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {S : Finset (AutomorphicTensorProduct.Pl k)} {f : ℂ → ℂ} {x t : ℝ}
    (p : ∀ z : ℂ, x < z.re → ∃ a, HasProd (fun v : {v // v ∉ S} => (evq v.1 (CMBaseChange.asE h {ρ₁} v.1) z)⁻¹) a ∧ f z = (z - 1 - t * Complex.I) * a)
    (e : ∀ v ∉ S, ∀ z : ℂ, evq v (CMBaseChange.asE h {ρ₁} v) z = (CMBaseChange.asE h {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z))) (z : ℂ) (hz : x < z.re) :
    HasProd (fun v : {v // v ∉ S} => ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹) (PartialAsaiProduct h ρ c S z) ∧
      f z = (z - (1 + t * Complex.I)) * PartialAsaiProduct h ρ c S z := by
  obtain ⟨α, hα, e2⟩ := p z hz
  have e3 : (fun v : {v // v ∉ S} => (evq v.1 (CMBaseChange.asE h {ρ₁} v.1) z)⁻¹) =
      fun v : {v // v ∉ S} => ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ := funext fun v => by rw [e v.1 v.2 z]
  rw [e3] at hα
  have e4 : PartialAsaiProduct h ρ c S z = α := hα.tprod_eq
  rw [e4, e2]
  exact ⟨hα, by ring⟩
theorem isConjugateSelfDualTwist_of_all_places {h : k ≤ k'} {G : AutomorphicTensorProduct.Pl k' → Prop} {ρ : CF k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {t : ℝ}
    (H : IsConjugateSelfDualTwist₂ (fun _ => True) h σ ρ c t) : IsConjugateSelfDualTwist₂ G h σ ρ c t := by
  unfold IsConjugateSelfDualTwist₂ at H ⊢
  filter_upwards [H] with w a _ using a trivial
theorem fin (I : In) (hPl : AutomorphicTensorProduct.Places) {s} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) (hS : SplitStrongMultiplicityOne₃) (hCM : IsCMField k)
    (ρ : CF k') (g g₂ : Hecke k') (u₁ : (CuspFormTwist ρ g).f.Unitary) (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hg : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) (hg₂ : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g₂ w = c v * cx η v)
    (S' : Finset (AutomorphicTensorProduct.Pl k)) {t₁ t₂ x₁ x₂ : ℝ} {f₁ f₂ : ℂ → ℂ} (d₁ : Differentiable ℂ f₁) (d₂ : Differentiable ℂ f₂)
    (p₁ : ∀ z : ℂ, x₁ < z.re → ∃ a, HasProd (fun v : {v // v ∉ S'} => (evq v.1 (CMBaseChange.asE C.le {CuspFormTwist ρ g} v.1) z)⁻¹) a ∧ f₁ z = (z - 1 - t₁ * Complex.I) * a)
    (p₂ : ∀ z : ℂ, x₂ < z.re → ∃ a, HasProd (fun v : {v // v ∉ S'} => (evq v.1 (CMBaseChange.asE C.le {CuspFormTwist ρ g₂} v.1) z)⁻¹) a ∧ f₂ z = (z - 1 - t₂ * Complex.I) * a)
    (n₁ : f₁ (1 + t₁ * Complex.I) ≠ 0 → IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ (CuspFormTwist ρ g) (fun _ => 1) t₁)
    (n₂ : f₂ (1 + t₂ * Complex.I) ≠ 0 → IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ (CuspFormTwist ρ g₂) (fun _ => 1) t₂)
    (b1 : ∀ v ∉ S', ∀ z : ℂ, evq v (CMBaseChange.asE C.le {CuspFormTwist ρ g} v) z = (CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))
    (b2 : ∀ v ∉ S', ∀ z : ℂ, evq v (CMBaseChange.asE C.le {CuspFormTwist ρ g₂} v) z = (CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))
    (b3 : ∀ v ∉ S', ∀ z : ℂ, ∏ w ∈ ov C.le v, (RankinSelbergTheory.eul (UnitarityOfLifts.sa I.glob (CuspFormTwist ρ g) w) (UnitarityOfLifts.sa I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹ =
      ((CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹ * ((CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹)
    (b4 : ∀ v ∉ S', ∀ w ∈ ov C.le v, ((CuspFormTwist ρ g).f.loc w).Sph ∧ ((cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f.loc w).Sph) :
    ((∀ t, ¬ IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ c t) → AsL C.le ρ c S' 1 ∧ AsL C.le ρ (fun v => c v * cx η v) S' 1) ∧
    ∀ t : ℝ, IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ c t →
      (AsL C.le ρ c S' (fun s => s - 1 - t * Complex.I) ∧ AsL C.le ρ (fun v => c v * cx η v) S' 1) ∨
      (AsL C.le ρ c S' 1 ∧ AsL C.le ρ (fun v => c v * cx η v) S' fun s => s - 1 - t * Complex.I) := by
  have uc : (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f.Unitary := AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u₁ σ
  have hG := I.glob
  let S'' := S'.biUnion (ov C.le)
  have good : ∀ w ∉ S'', ((CuspFormTwist ρ g).f.loc w).Sph ∧ ((cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f.loc w).Sph := fun w hw =>
    b4 (und C.le w) (fun m => hw (Finset.mem_biUnion.2 ⟨_, m, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl⟩)) w (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl)
  have sA : RankinSelbergTheory.Sat (CuspFormTwist ρ g).f S'' (UnitarityOfLifts.sa hG (CuspFormTwist ρ g)) := fun w hw => (UnitarityOfLifts.sa_spec hG _ w (good w hw).1).1
  have sB : RankinSelbergTheory.Sat (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f S'' (UnitarityOfLifts.sa hG (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2)) := fun w hw => (UnitarityOfLifts.sa_spec hG _ w (good w hw).2).1
  have P := I.part k' _ _ (CuspFormTwist ρ g).f (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2).f S'' _ _ ρ.2 ρ.2 u₁ uc sA sB
  have A := pa p₁ b1
  have B := pa (c := fun v => c v * cx η v) p₂ b2
  let X : ℝ := max 1 (max x₁ x₂)
  have y0 : ∀ z : ℂ, X < z.re → 1 < z.re := fun z hz => lt_of_le_of_lt (le_max_left _ _) hz
  have y1 : ∀ z : ℂ, X < z.re → x₁ < z.re := fun z hz => lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz
  have y2 : ∀ z : ℂ, X < z.re → x₂ < z.re := fun z hz => lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz
  have LS : ∀ L, RankinSelbergTheory.IsPartialRankinSelbergL S'' (UnitarityOfLifts.sa hG (CuspFormTwist ρ g)) (UnitarityOfLifts.sa hG (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2)) L → ∀ z : ℂ, X < z.re →
      L z = PartialAsaiProduct C.le ρ c S' z * PartialAsaiProduct C.le ρ (fun v => c v * cx η v) S' z := by
    intro L hL z hz
    have h1 := BaseChangeAndInduction.UnitarityOfLifts.regroup C.le S' (fun w => (RankinSelbergTheory.eul (UnitarityOfLifts.sa hG (CuspFormTwist ρ g) w) (UnitarityOfLifts.sa hG (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹) _ (hL z (y0 z hz))
    have h2 := (A z (y1 z hz)).1.mul (B z (y2 z hz)).1
    have e : (fun v : {v // v ∉ S'} => ∏ w ∈ ov C.le v.1, (RankinSelbergTheory.eul (UnitarityOfLifts.sa hG (CuspFormTwist ρ g) w) (UnitarityOfLifts.sa hG (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹) =
        fun v : {v // v ∉ S'} => ((CMBaseChange.asE C.le {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ * ((CMBaseChange.asE C.le {ρ} v.1).eval (c v.1 * cx η v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ :=
      funext fun v => b3 v.1 v.2 z
    rw [e] at h1
    exact h1.unique h2
  have T1 := fun (G : AutomorphicTensorProduct.Pl k' → Prop) (t : ℝ) => E_tw hG hPl C ρ g c (eventually_cx_tau_mul_cx hPl C g c hg) G t
  have D1 : f₁ (1 + t₁ * Complex.I) ≠ 0 → RankinSelbergTheory.Du (CuspFormTwist ρ g).f ((CuspFormTwist ρ g).f.cj σ) t₁ := fun h =>
    dual_conj_of_satake_relation_split I hPl C hS hCM _ u₁ t₁ ((E_one C.le _ _ _).2 (n₁ h))
  have D2 : f₂ (1 + t₂ * Complex.I) ≠ 0 → RankinSelbergTheory.Du (CuspFormTwist ρ g).f ((CuspFormTwist ρ g).f.cj σ) t₂ := fun h =>
    dual_conj_of_satake_relation_split I hPl C hS hCM _ u₁ t₂ ((T1 _ t₂).2 (isConjugateSelfDualTwist_of_mul_quadraticChar hPl C ρ c t₂
      ((E_tw hG hPl C ρ g₂ _ (eventually_cx_tau_mul_cx hPl C g₂ _ hg₂) _ t₂).1 ((E_one C.le _ _ _).2 (n₂ h)))))
  have ha : ∀ z : ℂ, X < z.re → f₁ z = (z - (1 + t₁ * Complex.I)) * PartialAsaiProduct C.le ρ c S' z := fun z hz => (A z (y1 z hz)).2
  have hb : ∀ z : ℂ, X < z.re → f₂ z = (z - (1 + t₂ * Complex.I)) * PartialAsaiProduct C.le ρ (fun v => c v * cx η v) S' z := fun z hz => (B z (y2 z hz)).2
  have qa : ∀ z : ℂ, X < z.re → _ := fun z hz => (A z (y1 z hz)).1
  have qb : ∀ z : ℂ, X < z.re → _ := fun z hz => (B z (y2 z hz)).1
  refine ⟨fun hno => ?_, fun t hC => ?_⟩
  · have nd : ∀ t, ¬ RankinSelbergTheory.Du (CuspFormTwist ρ g).f ((CuspFormTwist ρ g).f.cj σ) t := fun t d => hno t ((T1 _ t).1 (satake_relation_of_dual_conj I hPl C _ u₁ t _ d))
    obtain ⟨L, dL, -, hL, hL0⟩ := P.1 nd
    have R := core_none d₁ d₂ ha hb dL hL0 (fun z hz => LS L hL z hz)
      (by_contra fun h => nd _ (D1 h)) (by_contra fun h => nd _ (D2 h))
    exact ⟨asaiL_of_hasProd R.1 qa, asaiL_of_hasProd R.2 qb⟩
  · have d : RankinSelbergTheory.Du (CuspFormTwist ρ g).f ((CuspFormTwist ρ g).f.cj σ) t := dual_conj_of_satake_relation_split I hPl C hS hCM _ u₁ t ((T1 _ t).2 (isConjugateSelfDualTwist_of_all_places hC))
    obtain ⟨F, L, dF, -, hL, hF0, e⟩ := P.2 t d
    have eP : (fun s : ℂ => s - 1 - t * Complex.I) = fun s => s - (1 + t * Complex.I) := by funext s; ring
    have R := core_pole (c := 1 + t * Complex.I) (by simp) d₁ d₂ ha hb dF hF0
      (fun z hz => by rw [e z (y0 z hz), LS L hL z hz]; ring)
      (fun h => by rw [dual_twist_parameter_unique I.part _ _ S'' _ _ ρ.2 ρ.2 u₁ uc sA sB (D1 h) d])
      (fun h => by rw [dual_twist_parameter_unique I.part _ _ S'' _ _ ρ.2 ρ.2 u₁ uc sA sB (D2 h) d])
    rw [eP]
    rcases R with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact Or.inl ⟨asaiL_of_hasProd r1 qa, asaiL_of_hasProd r2 qb⟩
    · exact Or.inr ⟨asaiL_of_hasProd r1 qa, asaiL_of_hasProd r2 qb⟩
end AsaiOrderAnalysis
theorem asF (I : AutomorphicTensorProduct.In) (hP : FlickerIntegralPole) (hE : UnramifiedHeckeExtension) (hS : SplitStrongMultiplicityOne₃) : AsF := by
  intro k k' _ _ s σ η C hCM ρ χ uρ uχ
  have hPl : AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
  haveI := hCM
  have hTC : IsTotallyComplex k := inferInstance
  have uη : UH η := BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C Nat.prime_two
  have uχη : UH (χ.mul η) := fun a => by
    show ‖(((χ.χ * η.χ) a : ℂˣ) : ℂ)‖ = 1
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, uχ a, uη a, one_mul]
  obtain ⟨g, ug, hg⟩ := hE k k' s σ η C hTC χ uχ
  obtain ⟨g₂, ug₂, hg₂'⟩ := hE k k' s σ η C hTC (χ.mul η) uχη
  have hg₂ : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g₂ w = cx χ v * cx η v := hg₂'.mono fun v e => e.trans (by
    rw [cx, localCharacter_mul]; rfl)
  have u₁ : (CuspFormTwist ρ g).f.Unitary := CuspFormLocalComponents₂.tw_unitary _ _ ug uρ
  have u₂ : (CuspFormTwist ρ g₂).f.Unitary := CuspFormLocalComponents₂.tw_unitary _ _ ug₂ uρ
  obtain ⟨t₁, S₁, H₁⟩ := hP k k' s σ η C hTC (CuspFormTwist ρ g) u₁
  obtain ⟨t₂, S₂, H₂⟩ := hP k k' s σ η C hTC (CuspFormTwist ρ g₂) u₂
  have hQ := (eval_tw I.glob hPl C ρ g _ hg).and ((eval_tw I.glob hPl C ρ g₂ _ hg₂).and ((eulerFactor_eq_asai_mul_twisted_asai I hPl C ρ g u₁ _ hg).and
    (BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le ((UnitarityOfLifts.glob_sph I.glob (CuspFormTwist ρ g)).and (UnitarityOfLifts.glob_sph I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2))))))
  have fn := Filter.eventually_cofinite.1 hQ
  refine ⟨S₁ ∪ S₂ ∪ fn.toFinset, fun S' hS' => ?_⟩
  have gd := fun v (hv : v ∉ S') => by_contra fun c => hv (hS' (Finset.mem_union_right _ (fn.mem_toFinset.2 c)))
  obtain ⟨f₁, x₁, d₁, p₁, n₁⟩ := H₁ S' (fun a m => hS' (Finset.mem_union_left _ (Finset.mem_union_left _ m)))
  obtain ⟨f₂, x₂, d₂, p₂, n₂⟩ := H₂ S' (fun a m => hS' (Finset.mem_union_left _ (Finset.mem_union_right _ m)))
  exact fin I hPl C hS hCM ρ g g₂ u₁ _ hg hg₂ S' d₁ d₂ p₁ p₂ n₁ n₂ (fun v hv => (gd v hv).1) (fun v hv => (gd v hv).2.1)
    (fun v hv => (gd v hv).2.2.1) (fun v hv => (gd v hv).2.2.2)
end CyclicBaseChange.A
end
end
