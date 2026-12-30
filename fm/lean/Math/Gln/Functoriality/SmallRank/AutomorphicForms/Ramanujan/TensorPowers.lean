import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace TwistShiftChains
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation one_lt_residueCard₁₁)
variable {k : Fld} [NumberField k]
theorem normTwist_normTwist (a y : ℝ) (ξ : CF k) : twF y (twF a ξ) = twF (a + y) ξ := by
  show cf ((ξ.f.twAbs (a : ℂ)).twAbs (y : ℂ)) ξ.2 = cf (ξ.f.twAbs ((a + y : ℝ) : ℂ)) ξ.2
  rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_tw]; push_cast; rfl
theorem tw_eq (y : ℝ) (τ : CF k) : twF y τ = twF (yy τ + y) (U τ) := by
  rw [← normTwist_normTwist, AutomorphicTensorProduct.absTwist_unitaryPart]
theorem U_tw (y : ℝ) (τ : CF k) : U (twF y τ) = U τ := by
  rw [tw_eq]; exact AutomorphicTensorProduct.U_twF _ _ (unitaryNormalisation_unitary τ)
theorem yy_twF_eq_add (y : ℝ) (τ : CF k) : yy (twF y τ) = yy τ + y := by
  rw [tw_eq]; exact AutomorphicTensorProduct.Pn.exponent_twist_of_unitary _ _ (unitaryNormalisation_unitary τ)
theorem shift_eq_zero_of_unitary {ρ : CF k} (u : ρ.f.Unitary) : yy ρ = 0 := by
  have := AutomorphicTensorProduct.Pn.exponent_twist_of_unitary 0 ρ u
  rwa [AutomorphicTensorProduct.absTwist_cuspForm_zero] at this
theorem U_unit {ρ : CF k} (u : ρ.f.Unitary) : U ρ = ρ := by
  have := AutomorphicTensorProduct.U_twF 0 ρ u
  rwa [AutomorphicTensorProduct.absTwist_cuspForm_zero] at this
theorem uOne (ρ : CF k) : AutomorphicTensorProduct.Unit ({U ρ} : Isob k) := fun π m => by
  rw [Multiset.mem_singleton.1 m]; exact unitaryNormalisation_unitary ρ
def IsUnitaryPartTensor (c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) (Bf : CF k → CF k → Isob k) : Prop :=
  ∀ ρ τ, AutomorphicTensorProduct.IsSatakeTensor (fun v => SphI (({U ρ} : Isob k) + {U τ}) (c v)) {U ρ} {U τ} (Bf ρ τ)
theorem pair {c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k} (t : HasTensorProductsForInvolution c) : ∃ Bf, IsUnitaryPartTensor c Bf := by
  choose Bf hB using fun ρ τ : CF k => t.2 {U ρ} {U τ} (uOne ρ) (uOne τ)
  exact ⟨Bf, hB⟩
theorem weakTensor_of_isSatakeTensor (I : In) {c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k} (t : HasTensorProductsForInvolution c) {X Z B : Isob k}
    (h : AutomorphicTensorProduct.IsSatakeTensor (fun v => SphI (X + Z) (c v)) X Z B) : IsWeakTensorProduct₂ X Z B := by
  have ev := t.1.injective.tendsto_cofinite.eventually (sph_ev I (X + Z))
  filter_upwards [ev, sph_ev I X, sph_ev I Z] with v a b d
  exact (h.2.1 v a b d).2
def bn (Bf : CF k → CF k → Isob k) (X Z : Isob k) : Isob k :=
  X.bind fun ρ => Z.bind fun τ => twA (yy ρ + yy τ) (Bf ρ τ)
theorem tensor_sum_spherical_satake_key (I : In) {c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k} {Bf} (hB : IsUnitaryPartTensor c Bf) {X Z : Isob k} {v : AutomorphicTensorProduct.Pl k}
    (sX : SphI X v) (sZ : SphI Z v) (cX : SphI X (c v)) (cZ : SphI Z (c v)) :
    SphI (bn Bf X Z) v ∧ satI (bn Bf X Z) v = tens (satI X v) (satI Z v) := by
  have pr : ∀ ρ ∈ X, ∀ τ ∈ Z, SphI (twA (yy ρ + yy τ) (Bf ρ τ)) v ∧
      satI (twA (yy ρ + yy τ) (Bf ρ τ)) v = tens (sat (ρ.f.loc v)) (sat (τ.f.loc v)) := fun ρ mρ τ mτ => by
    have h := (hB ρ τ).2.1 v
      (by
        intro π m
        rcases Multiset.mem_add.1 m with m | m <;> rw [Multiset.mem_singleton.1 m]
        · exact CMBaseChange.sph_U (cX ρ mρ)
        · exact CMBaseChange.sph_U (cZ τ mτ))
      (CMBaseChange.spherical_singleton_iff.2 (CMBaseChange.sph_U (sX ρ mρ))) (CMBaseChange.spherical_singleton_iff.2 (CMBaseChange.sph_U (sZ τ mτ)))
    rw [CMBaseChange.satake_singleton₃, CMBaseChange.satake_singleton₃] at h
    exact CMBaseChange.satake_normTwist_eq_tensor I (sX ρ mρ) (sZ τ mτ) h.1 h.2
  refine ⟨CMBaseChange.sph_bind fun ρ mρ => CMBaseChange.sph_bind fun τ mτ => (pr ρ mρ τ mτ).1, ?_⟩
  show satI (X.bind _) v = tens (X.bind _) (Z.bind _)
  rw [isobaricSatake_bind, CMBaseChange.tens_bind]
  refine Multiset.bind_congr fun ρ mρ => ?_
  rw [isobaricSatake_bind]
  exact Multiset.bind_congr fun τ mτ => (pr ρ mρ τ mτ).2
theorem gc_bn_and_satI_bn_eq_tens (I : In) {c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k} (t : HasTensorProductsForInvolution c) {Bf} (hB : IsUnitaryPartTensor c Bf) {X Z : Isob k} {v : AutomorphicTensorProduct.Pl k}
    (gX : SphericalAtConjugatePair c X v) (gZ : SphericalAtConjugatePair c Z v) : SphericalAtConjugatePair c (bn Bf X Z) v ∧ satI (bn Bf X Z) v = tens (satI X v) (satI Z v) := by
  have a := tensor_sum_spherical_satake_key I hB gX.1 gZ.1 gX.2 gZ.2
  have d := tensor_sum_spherical_satake_key I hB (v := c v) gX.2 gZ.2 (by rw [t.1 v]; exact gX.1) (by rw [t.1 v]; exact gZ.1)
  exact ⟨⟨a.1, d.1⟩, a.2⟩
theorem exists_of_mem_isobaricTensor {Bf : CF k → CF k → Isob k} {X Z : Isob k} {σ : CF k} (m : σ ∈ bn Bf X Z) :
    ∃ ρ ∈ X, ∃ τ ∈ Z, ∃ σ₀ ∈ Bf ρ τ, σ = twF (yy ρ + yy τ) σ₀ := by
  obtain ⟨ρ, mρ, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨τ, mτ, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨σ₀, m₀, rfl⟩ := Multiset.mem_map.1 m
  exact ⟨ρ, mρ, τ, mτ, σ₀, m₀, rfl⟩
theorem chain (I : In) {c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k} (t : HasTensorProductsForInvolution c) {Bf} (hB : IsUnitaryPartTensor c Bf) (X : Isob k) (Q : ℕ → CF k → Prop)
    (h0 : ∀ σ ∈ X, Q 0 σ) (hs : ∀ j, ∀ ρ ∈ X, ∀ τ, Q j τ → ∀ σ ∈ Bf ρ τ, Q (j + 1) (twF (yy ρ + yy τ) σ)) :
    ∀ j : ℕ, ∃ P : Isob k, (∀ σ ∈ P, Q j σ) ∧ ∀ v, SphericalAtConjugatePair c X v → SphericalAtConjugatePair c P v ∧ satI P v = multisetTensorPow (satI X v) (j + 1) := fun j => by
  induction j with
  | zero => exact ⟨X, h0, fun v g => ⟨g, by simp [multisetTensorPow, CMBaseChange.tens_one]⟩⟩
  | succ j ih =>
    obtain ⟨P, hP, hv⟩ := ih
    refine ⟨bn Bf X P, fun σ m => ?_, fun v g => ?_⟩
    · obtain ⟨ρ, mρ, τ, mτ, σ₀, m₀, rfl⟩ := exists_of_mem_isobaricTensor m
      exact hs j ρ mρ τ (hP τ mτ) σ₀ m₀
    · have a := gc_bn_and_satI_bn_eq_tens I t hB g (hv v g).1
      exact ⟨a.1, by rw [a.2, (hv v g).2]; rfl⟩
end TwistShiftChains
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace TwistShiftChains
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation one_lt_residueCard₁₁)
def chi (e : ℝ) : Multiplicative ℝ →* ℝ where
  toFun x := Real.exp (Multiplicative.toAdd x * e)
  map_one' := by simp
  map_mul' a b := by simp [add_mul, Real.exp_add]
theorem chi_inj : Function.Injective chi := fun a b h => by
  have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  simpa [chi] using this
theorem sum_S (s : Multiset ℝ) (S : Finset ℝ) (hS : s.toFinset ⊆ S) (f : ℝ → ℝ) :
    (s.map f).sum = ∑ e ∈ S, (s.count e : ℝ) * f e := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset hS fun e _ h => ?_
  rw [Multiset.count_eq_zero_of_notMem (by simpa using h)]; simp
theorem multiset_eq_of_sum_exp_eq₂ (s t : Multiset ℝ)
    (h : ∀ x : ℝ, (s.map fun e => Real.exp (x * e)).sum = (t.map fun e => Real.exp (x * e)).sum) : s = t := by
  have li : LinearIndependent ℝ (fun e : ℝ => ((chi e : Multiplicative ℝ →* ℝ) : Multiplicative ℝ → ℝ)) :=
    (linearIndependent_monoidHom (Multiplicative ℝ) ℝ).comp chi chi_inj
  rw [linearIndependent_iff'] at li
  let S : Finset ℝ := s.toFinset ∪ t.toFinset
  have hc := li S (fun e => (s.count e : ℝ) - t.count e) (by
    funext x
    have := h (Multiplicative.toAdd x)
    rw [sum_S s S Finset.subset_union_left, sum_S t S Finset.subset_union_right] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
    simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [mul_comm (Multiplicative.toAdd x)] at this ⊢
    linarith)
  ext e
  by_cases m : e ∈ S
  · have := hc e m
    have : (s.count e : ℝ) = t.count e := by linarith
    exact_mod_cast this
  · have m1 : e ∉ s := fun h => m (Finset.mem_union_left _ (Multiset.mem_toFinset.2 h))
    have m2 : e ∉ t := fun h => m (Finset.mem_union_right _ (Multiset.mem_toFinset.2 h))
    rw [Multiset.count_eq_zero_of_notMem m1, Multiset.count_eq_zero_of_notMem m2]
theorem le_of_pows {f g C : ℝ} (hg : 0 ≤ g) (h : ∀ j : ℕ, f ^ (j + 1) ≤ C * g ^ (j + 1)) : f ≤ g := by
  by_contra c
  push Not at c
  rcases hg.eq_or_lt with e | p
  · have := h 0
    rw [← e] at this
    simp at this
    linarith
  · have r1 : 1 < f / g := (one_lt_div p).2 c
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C r1
    have a := h n
    have b : (f / g) ^ n ≤ (f / g) ^ (n + 1) := pow_le_pow_right₀ r1.le (Nat.le_succ n)
    have d : f ^ (n + 1) = (f / g) ^ (n + 1) * g ^ (n + 1) := by
      rw [← mul_pow, div_mul_cancel₀ _ p.ne']
    rw [d] at a
    have := le_of_mul_le_mul_right a (pow_pos p _)
    linarith
def W (q x : ℝ) (α : ℂ) : ℝ := ‖α‖ ^ (x / Real.log q)
def F (q x : ℝ) (s : Multiset ℂ) : ℝ := (s.map (W q x)).sum
theorem W_mul (q x : ℝ) (a b : ℂ) : W q x (a * b) = W q x a * W q x b := by
  simp only [W, norm_mul]; exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
theorem F_tens (q x : ℝ) (s t : Multiset ℂ) : F q x (tens s t) = F q x s * F q x t := by
  simp only [F, tens, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, W_mul]
  simp only [Multiset.sum_map_mul_left]
  rw [Multiset.sum_map_mul_right]
theorem F_pow (q x : ℝ) (s : Multiset ℂ) : ∀ j : ℕ, F q x (multisetTensorPow s j) = F q x s ^ j
  | 0 => by simp [F, W, multisetTensorPow]
  | j + 1 => by rw [multisetTensorPow, F_tens, F_pow q x s j, pow_succ']
theorem F_nonneg (q x : ℝ) (s : Multiset ℂ) : 0 ≤ F q x s :=
  Multiset.sum_nonneg fun a m => by
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 m
    exact Real.rpow_nonneg (norm_nonneg _) _
section
variable {k : Fld} [NumberField k]
theorem W_bound (I : In) (σ : CF k) {v : AutomorphicTensorProduct.Pl k} (h : (σ.f.loc v).Sph) {α : ℂ} (m : α ∈ sat (σ.f.loc v)) (x : ℝ) :
    Real.exp (-|x| / 2) * Real.exp (-x * yy σ) ≤ W (SymplecticTransfer.qv v) x α ∧
      W (SymplecticTransfer.qv v) x α ≤ Real.exp (|x| / 2) * Real.exp (-x * yy σ) := by
  have hq := one_lt_residueCard₁₁ v
  have q0 : 0 < (SymplecticTransfer.qv v : ℝ) := by linarith
  have lq : 0 < Real.log (SymplecticTransfer.qv v) := Real.log_pos hq
  have hs := CMBaseChange.sph_U h
  rw [(satake_eq_map_unitaryNormalisation I.glob I.exp σ v hs).2] at m
  obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m
  have a0 := BaseChangeAndInduction.UnitarityOfLifts.sat_ne I.glob I.exp (uu σ) σ.2 (unitaryNormalisation_unitary σ) v hs a ma
  have na : 0 < ‖a‖ := norm_pos_iff.2 a0
  obtain ⟨b1, b2⟩ := ((I.exp k _ (uu σ) v σ.2 (unitaryNormalisation_unitary σ)).1 hs).1 a ma
  rw [norm_inv] at b2
  have l1 : 2 * Real.log ‖a‖ < Real.log (SymplecticTransfer.qv v) := by
    have := Real.log_lt_log (by positivity) b1
    rwa [Real.log_pow] at this
  have l2 : -(2 * Real.log ‖a‖) < Real.log (SymplecticTransfer.qv v) := by
    have := Real.log_lt_log (by positivity) b2
    rw [Real.log_pow, Real.log_inv] at this
    push_cast at this
    linarith
  set L := Real.log ‖a‖ with hL
  set l := Real.log (SymplecticTransfer.qv v) with hl
  have hy : 0 < (SymplecticTransfer.qv v : ℝ) ^ (-yy σ) := Real.rpow_pos_of_pos q0 _
  have e : W (SymplecticTransfer.qv v) x (a * (SymplecticTransfer.qv v : ℂ) ^ (-(yy σ : ℂ))) = Real.exp (L * (x / l) + -x * yy σ) := by
    rw [W, norm_mul, CMBaseChange.norm_c, Real.rpow_def_of_pos (mul_pos na hy), Real.log_mul na.ne' hy.ne', Real.log_rpow q0]
    congr 1
    rw [← hL, ← hl]
    field_simp
  have c : |L * (x / l)| ≤ |x| / 2 := by
    rw [abs_mul, abs_div, abs_of_pos lq]
    have : |L| ≤ l / 2 := by rw [abs_le]; constructor <;> linarith
    calc |L| * (|x| / l) ≤ l / 2 * (|x| / l) := by gcongr
      _ = |x| / 2 := by field_simp
  rw [abs_le] at c
  rw [e, ← Real.exp_add, ← Real.exp_add]
  constructor <;> apply Real.exp_le_exp.2 <;> linarith [c.1, c.2]
def G (x : ℝ) (P : Isob k) : ℝ := (P.map fun σ => (σ.rk : ℝ) * Real.exp (-x * yy σ)).sum
theorem F_one (I : In) (σ : CF k) {v : AutomorphicTensorProduct.Pl k} (h : (σ.f.loc v).Sph) (x : ℝ) :
    Real.exp (-|x| / 2) * ((σ.rk : ℝ) * Real.exp (-x * yy σ)) ≤ F (SymplecticTransfer.qv v) x (sat (σ.f.loc v)) ∧
      F (SymplecticTransfer.qv v) x (sat (σ.f.loc v)) ≤ Real.exp (|x| / 2) * ((σ.rk : ℝ) * Real.exp (-x * yy σ)) := by
  have cd := BaseChangeAndInduction.UnitarityOfLifts.card_sat I.glob σ.f σ.2 v h
  constructor
  · have := Multiset.card_nsmul_le_sum (s := (sat (σ.f.loc v)).map (W (SymplecticTransfer.qv v) x))
      (a := Real.exp (-|x| / 2) * Real.exp (-x * yy σ)) (fun a m => by
        obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
        exact (W_bound I σ h mb x).1)
    rw [Multiset.card_map, cd, nsmul_eq_mul] at this
    show _ ≤ ((sat (σ.f.loc v)).map (W (SymplecticTransfer.qv v) x)).sum
    linarith
  · have := Multiset.sum_le_card_nsmul ((sat (σ.f.loc v)).map (W (SymplecticTransfer.qv v) x))
      (Real.exp (|x| / 2) * Real.exp (-x * yy σ)) (fun a m => by
        obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
        exact (W_bound I σ h mb x).2)
    rw [Multiset.card_map, cd, nsmul_eq_mul] at this
    show ((sat (σ.f.loc v)).map (W (SymplecticTransfer.qv v) x)).sum ≤ _
    linarith
theorem F_bound (I : In) (P : Isob k) {v : AutomorphicTensorProduct.Pl k} (s : SphI P v) (x : ℝ) :
    Real.exp (-|x| / 2) * G x P ≤ F (SymplecticTransfer.qv v) x (satI P v) ∧
      F (SymplecticTransfer.qv v) x (satI P v) ≤ Real.exp (|x| / 2) * G x P := by
  induction P using Multiset.induction_on with
  | empty => simp [G, F, satI]
  | cons σ P ih =>
    have a := F_one I σ (s σ (Multiset.mem_cons_self _ _)) x
    have b := ih fun π m => s π (Multiset.mem_cons_of_mem m)
    have e : F (SymplecticTransfer.qv v) x (satI (σ ::ₘ P) v) = F (SymplecticTransfer.qv v) x (sat (σ.f.loc v)) + F (SymplecticTransfer.qv v) x (satI P v) := by
      simp [F, satI, Multiset.cons_bind]
    have g : G x (σ ::ₘ P) = (σ.rk : ℝ) * Real.exp (-x * yy σ) + G x P := by simp [G]
    rw [e, g, mul_add, mul_add]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
end
end TwistShiftChains
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace TwistShiftChains
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation one_lt_residueCard₁₁)
variable {k : Fld} [NumberField k]
theorem ne_sat (I : In) {X : Isob k} (uX : AutomorphicTensorProduct.Unit X) {v : AutomorphicTensorProduct.Pl k} (s : SphI X v) {α : ℂ} (m : α ∈ satI X v) : α ≠ 0 := by
  obtain ⟨π, mπ, ma⟩ := Multiset.mem_bind.1 m
  exact BaseChangeAndInduction.UnitarityOfLifts.sat_ne I.glob I.exp π.f π.2 (uX π mπ) v (s π mπ) α ma
theorem sum_exp_logExponents_eq (I : In) {X : Isob k} (uX : AutomorphicTensorProduct.Unit X) {v : AutomorphicTensorProduct.Pl k} (s : SphI X v) (x : ℝ) :
    ((lg X v).map fun e => Real.exp (x * e)).sum = F (SymplecticTransfer.qv v) x (satI X v) := by
  simp only [lg, F, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α m => ?_
  have := norm_pos_iff.2 (ne_sat I uX s m)
  simp only [Function.comp, W]
  rw [Real.rpow_def_of_pos this, Real.logb]
  congr 1
  ring
theorem F_le (I : In) {c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k} (t : HasTensorProductsForInvolution c) {X : Isob k} {v v' : AutomorphicTensorProduct.Pl k} (g : SphericalAtConjugatePair c X v) (g' : SphericalAtConjugatePair c X v') (x : ℝ) :
    F (SymplecticTransfer.qv v) x (satI X v) ≤ F (SymplecticTransfer.qv v') x (satI X v') := by
  obtain ⟨Bf, hB⟩ := pair t
  have ch := chain I t hB X (fun _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
  refine le_of_pows (C := Real.exp |x|) (F_nonneg _ _ _) fun j => ?_
  obtain ⟨P, -, hP⟩ := ch j
  obtain ⟨a, ea⟩ := hP v g
  obtain ⟨a', ea'⟩ := hP v' g'
  have b := (F_bound I P a.1 x).2
  have b' := (F_bound I P a'.1 x).1
  rw [ea, F_pow] at b
  rw [ea', F_pow] at b'
  have e2 : Real.exp (|x| / 2) * Real.exp (-|x| / 2) = 1 := by
    rw [← Real.exp_add, show |x| / 2 + -|x| / 2 = 0 by ring, Real.exp_zero]
  calc F (SymplecticTransfer.qv v) x (satI X v) ^ (j + 1) ≤ Real.exp (|x| / 2) * G x P := b
    _ = Real.exp (|x| / 2) * (Real.exp (|x| / 2) * (Real.exp (-|x| / 2) * G x P)) := by
        rw [← mul_assoc (Real.exp (|x| / 2)) (Real.exp (-|x| / 2)), e2, one_mul]
    _ ≤ Real.exp (|x| / 2) * (Real.exp (|x| / 2) * F (SymplecticTransfer.qv v') x (satI X v') ^ (j + 1)) := by gcongr
    _ = Real.exp |x| * F (SymplecticTransfer.qv v') x (satI X v') ^ (j + 1) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
theorem top_exponent_of_logExponents_eq (I : In) {X : Isob k} (uX : AutomorphicTensorProduct.Unit X) {v v' : AutomorphicTensorProduct.Pl k} (s : SphI X v) (s' : SphI X v')
    (E : lg X v = lg X v') {δ : ℝ} (T : CMBaseChange.Top X v δ) : CMBaseChange.Top X v' δ := by
  have hq := one_lt_residueCard₁₁ v
  have hq' := one_lt_residueCard₁₁ v'
  obtain ⟨le, α, m, e⟩ := T
  constructor
  · intro β mβ
    have b0 := norm_pos_iff.2 (ne_sat I uX s' mβ)
    have h1 : Real.logb (SymplecticTransfer.qv v') ‖β‖ ∈ lg X v := by
      rw [E]; exact Multiset.mem_map_of_mem _ mβ
    obtain ⟨γ, mγ, eγ⟩ := Multiset.mem_map.1 h1
    have g0 := norm_pos_iff.2 (ne_sat I uX s mγ)
    rw [← Real.logb_le_iff_le_rpow hq' b0, ← eγ, Real.logb_le_iff_le_rpow hq g0]
    exact le γ mγ
  · have h1 : δ ∈ lg X v := Multiset.mem_map.2 ⟨α, m, by rw [e, Real.logb_rpow (by linarith) hq.ne']⟩
    rw [E] at h1
    obtain ⟨β, mβ, eβ⟩ := Multiset.mem_map.1 h1
    refine ⟨β, mβ, ?_⟩
    rw [← eβ, Real.rpow_logb (by linarith) hq'.ne' (norm_pos_iff.2 (ne_sat I uX s' mβ))]
theorem pow_mem {s : Multiset ℂ} {α : ℂ} (m : α ∈ s) : ∀ j : ℕ, α ^ j ∈ multisetTensorPow s j
  | 0 => by simp [multisetTensorPow]
  | j + 1 => by
    rw [multisetTensorPow, pow_succ']
    exact Multiset.mem_bind.2 ⟨α, m, Multiset.mem_map_of_mem _ (pow_mem m j)⟩
theorem norm_lt (I : In) (σ : CF k) {v : AutomorphicTensorProduct.Pl k} (h : (σ.f.loc v).Sph) {β : ℂ} (m : β ∈ sat (σ.f.loc v)) :
    ‖β‖ < (SymplecticTransfer.qv v : ℝ) ^ (1 / 2 - yy σ) := by
  have hq := one_lt_residueCard₁₁ v
  have q0 : 0 < (SymplecticTransfer.qv v : ℝ) := by linarith
  have hs := CMBaseChange.sph_U h
  rw [(satake_eq_map_unitaryNormalisation I.glob I.exp σ v hs).2] at m
  obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m
  have sm := CMBaseChange.small I (uu σ) σ.2 (unitaryNormalisation_unitary σ) hs ma
  rw [norm_mul, CMBaseChange.norm_c, sub_eq_add_neg, Real.rpow_add q0]
  exact mul_lt_mul_of_pos_right sm (Real.rpow_pos_of_pos q0 _)
end TwistShiftChains
open TwistShiftChains
open AutomorphicTensorProduct (In)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U one_lt_residueCard₁₁)
theorem exE (I : In) : ExE := fun k _ c t X uX v v' g g' => multiset_eq_of_sum_exp_eq₂ _ _ fun x => by
  rw [sum_exp_logExponents_eq I uX g.1, sum_exp_logExponents_eq I uX g'.1]
  exact le_antisymm (F_le I t g g' x) (F_le I t g' g x)
theorem delT (I : In) : ExponentBelowHalfExists := fun k _ c t X uX h0 => by
  by_cases g : ∃ v, SphericalAtConjugatePair c X v
  · obtain ⟨v₀, g₀⟩ := g
    obtain ⟨δ, d0, T⟩ := CMBaseChange.ex_top I uX h0 g₀.1
    refine ⟨δ, d0, ?_, fun v gv => top_exponent_of_logExponents_eq I uX g₀.1 gv.1 (exE I k c t X uX v₀ v g₀ gv) T⟩
    obtain ⟨-, α, m, e⟩ := T
    obtain ⟨π, mπ, ma⟩ := Multiset.mem_bind.1 m
    have := CMBaseChange.small I π.f π.2 (uX π mπ) (g₀.1 π mπ) ma
    rw [e] at this
    exact (Real.rpow_lt_rpow_left_iff (one_lt_residueCard₁₁ v₀)).1 this
  · exact ⟨0, le_rfl, by norm_num, fun v gv => (g ⟨v, gv⟩).elim⟩
theorem pow (I : In) : Pow := fun k _ c t 𝒞 η π h0 hu hπ hcl v gv => by
  have uπ := hu π hπ
  obtain ⟨Bf, hB⟩ := pair t
  have ch := chain I t hB {π} (fun j σ => 𝒞 (U σ) ∧ |yy σ| ≤ j * η)
    (fun σ m => by
      show 𝒞 (U σ) ∧ |yy σ| ≤ ((0 : ℕ) : ℝ) * η
      rw [Multiset.mem_singleton.1 m, U_unit uπ, shift_eq_zero_of_unitary uπ]
      simpa using hπ)
    (fun j ρ m τ hτ σ mσ => by
      show 𝒞 (U _) ∧ |yy _| ≤ ((j + 1 : ℕ) : ℝ) * η
      have e := Multiset.mem_singleton.1 m
      rw [e] at mσ ⊢
      have Wt : AutomorphicTensorProduct.IsWeakTensorProduct₂ {π} {U τ} (Bf π τ) := by
        have := weakTensor_of_isSatakeTensor I t (hB π τ)
        rwa [U_unit uπ] at this
      obtain ⟨a, b⟩ := hcl (U τ) _ hτ.1 Wt σ mσ
      refine ⟨by rw [U_tw]; exact a, ?_⟩
      rw [yy_twF_eq_add, shift_eq_zero_of_unitary uπ]
      have b' := abs_le.1 b
      have c' := abs_le.1 hτ.2
      rw [abs_le]
      push_cast
      constructor <;> linarith [b'.1, b'.2, c'.1, c'.2])
  intro α mα
  by_contra cn
  push Not at cn
  have hq := one_lt_residueCard₁₁ v
  have q0 : 0 < (SymplecticTransfer.qv v : ℝ) := by linarith
  have uX : AutomorphicTensorProduct.Unit ({π} : AutomorphicTensorProduct.Isob k) := fun p m => by rw [Multiset.mem_singleton.1 m]; exact uπ
  have a0 := norm_pos_iff.2 (ne_sat I uX gv.1 mα)
  obtain ⟨d, eα⟩ : ∃ d : ℝ, (SymplecticTransfer.qv v : ℝ) ^ d = ‖α‖ := ⟨_, Real.rpow_logb q0 hq.ne' a0⟩
  have dη : η < d := (Real.rpow_lt_rpow_left_iff hq).1 (by rw [eα]; exact cn)
  have bound : ∀ j : ℕ, ((j : ℝ) + 1) * d < j * η + 1 / 2 := fun j => by
    obtain ⟨P, hP, hv⟩ := ch j
    obtain ⟨gP, eP⟩ := hv v gv
    have m : α ^ (j + 1) ∈ AutomorphicTensorProduct.satI P v := by rw [eP]; exact pow_mem mα _
    obtain ⟨σ, mσ, mb⟩ := Multiset.mem_bind.1 m
    have l := norm_lt I σ (gP.1 σ mσ) mb
    rw [norm_pow, ← eα, ← Real.rpow_natCast, ← Real.rpow_mul q0.le] at l
    have l' := (Real.rpow_lt_rpow_left_iff hq).1 l
    have := abs_le.1 (hP σ mσ).2
    push_cast at l'
    linarith [this.1, this.2]
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (d - η))
  have p : 0 < d - η := by linarith
  have h1 : 1 < (j : ℝ) * (d - η) := by rwa [div_lt_iff₀ p] at hj
  have := bound j
  nlinarith
end CyclicBaseChange
end
end
