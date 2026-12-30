import Gln.Functoriality.Icosahedral.TotallyComplexTemperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTensorProducts
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TotallyComplexBase
namespace SphericalWeakTensor
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary satake_eq_map_unitaryNormalisation one_lt_residueCard₁₁)
open CyclicBaseChange.TwistShiftChains (normTwist_normTwist tw_eq U_tw yy_twF_eq_add shift_eq_zero_of_unitary U_unit uOne bn exists_of_mem_isobaricTensor F_nonneg F_pow F_bound le_of_pows ne_sat sum_exp_logExponents_eq top_exponent_of_logExponents_eq
  pow_mem norm_lt multiset_eq_of_sum_exp_eq₂)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem ex_pt (v : AutomorphicTensorProduct.Pl K) : ∃ P hP, (PolarisedDeformation.pt K P hP).v = v :=
  ⟨(ptV K v).P, (ptV K v).max, IsDedekindDomain.HeightOneSpectrum.ext (ptV K v).ov⟩
theorem sphI_of_good {h : k ≤ K} {X : Isob K} {w : AutomorphicTensorProduct.Pl K} (g : SolubleTowers.Gd h X w) : SphI X w := by
  obtain ⟨P, hP, e⟩ := ex_pt w
  have s := (g P hP (by rw [← SolubleTowers.E3.under_pointPlace_eq h P hP, e])).2
  rwa [e] at s
theorem good_at_point {h : k ≤ K} {X : Isob K} {w : AutomorphicTensorProduct.Pl K} (g : SolubleTowers.Gd h X w) (P hP)
    (e : (PolarisedDeformation.pt k P hP).v = und h w) : SolubleTowers.Gd h X (PolarisedDeformation.pt K P hP).v := fun P' hP' e' =>
  g P' hP' (e'.trans ((SolubleTowers.E3.under_pointPlace_eq h P hP).trans e))
theorem sph_add {X Z : Isob K} {v : AutomorphicTensorProduct.Pl K} : SphI (X + Z) v ↔ SphI X v ∧ SphI Z v :=
  ⟨fun s => ⟨fun π m => s π (Multiset.mem_add.2 (Or.inl m)), fun π m => s π (Multiset.mem_add.2 (Or.inr m))⟩,
   fun s π m => (Multiset.mem_add.1 m).elim (s.1 π) (s.2 π)⟩
theorem good_add_iff {h : k ≤ K} {X Z : Isob K} {w : AutomorphicTensorProduct.Pl K} : SolubleTowers.Gd h (X + Z) w ↔ SolubleTowers.Gd h X w ∧ SolubleTowers.Gd h Z w :=
  ⟨fun g => ⟨fun P hP e => ⟨(g P hP e).1, (sph_add.1 (g P hP e).2).1⟩, fun P hP e => ⟨(g P hP e).1, (sph_add.1 (g P hP e).2).2⟩⟩,
   fun g P hP e => ⟨(g.1 P hP e).1, sph_add.2 ⟨(g.1 P hP e).2, (g.2 P hP e).2⟩⟩⟩
theorem gd_singleton_U_of_mem {h : k ≤ K} {X : Isob K} {w : AutomorphicTensorProduct.Pl K} (g : SolubleTowers.Gd h X w) {ρ : CF K} (m : ρ ∈ X) : SolubleTowers.Gd h {U ρ} w :=
  fun P hP e => ⟨(g P hP e).1, CMBaseChange.spherical_singleton_iff.2 (CMBaseChange.sph_U ((g P hP e).2 ρ m))⟩
def IsUnitaryPartTensorProduct (h : k ≤ K) (Bf : CF K → CF K → Isob K) : Prop :=
  ∀ ρ τ, SolubleTowers.IsTensorAt h (fun _ => True) {U ρ} {U τ} (Bf ρ τ)
theorem pair {h : k ≤ K} (t : SolubleTowers.HasTensorProducts h) : ∃ Bf, IsUnitaryPartTensorProduct h Bf := by
  choose Bf hB using fun ρ τ : CF K => t {U ρ} {U τ} (uOne ρ) (uOne τ)
  exact ⟨Bf, hB⟩
theorem weakTensor_of_isTensorAt (I : In) {h : k ≤ K} {X Z B : Isob K} (t : SolubleTowers.IsTensorAt h (fun _ => True) X Z B) : IsWeakTensorProduct₂ X Z B :=
  (SolubleTowers.E3.eventually_good_place_cofinite I h (X + Z)).mono fun w g => (t w trivial g).2
theorem spherical_and_satake_eq_tensor_key (I : In) {h : k ≤ K} {Bf} (hB : IsUnitaryPartTensorProduct h Bf) {X Z : Isob K} {w : AutomorphicTensorProduct.Pl K}
    (gX : SolubleTowers.Gd h X w) (gZ : SolubleTowers.Gd h Z w) :
    SphI (bn Bf X Z) w ∧ satI (bn Bf X Z) w = tens (satI X w) (satI Z w) := by
  have sX := sphI_of_good gX
  have sZ := sphI_of_good gZ
  have pr : ∀ ρ ∈ X, ∀ τ ∈ Z, SphI (twA (yy ρ + yy τ) (Bf ρ τ)) w ∧
      satI (twA (yy ρ + yy τ) (Bf ρ τ)) w = tens (sat (ρ.f.loc w)) (sat (τ.f.loc w)) := fun ρ mρ τ mτ => by
    have hh := (hB ρ τ) w trivial (good_add_iff.2 ⟨gd_singleton_U_of_mem gX mρ, gd_singleton_U_of_mem gZ mτ⟩)
    rw [CMBaseChange.satake_singleton₃, CMBaseChange.satake_singleton₃] at hh
    exact CMBaseChange.satake_normTwist_eq_tensor I (sX ρ mρ) (sZ τ mτ) hh.1 hh.2
  refine ⟨CMBaseChange.sph_bind fun ρ mρ => CMBaseChange.sph_bind fun τ mτ => (pr ρ mρ τ mτ).1, ?_⟩
  show satI (X.bind _) w = tens (X.bind _) (Z.bind _)
  rw [isobaricSatake_bind, CMBaseChange.tens_bind]
  refine Multiset.bind_congr fun ρ mρ => ?_
  rw [isobaricSatake_bind]
  exact Multiset.bind_congr fun τ mτ => (pr ρ mρ τ mτ).2
theorem gd_bn_and_satI_bn_eq_tens (I : In) {h : k ≤ K} {Bf} (hB : IsUnitaryPartTensorProduct h Bf) {X Z : Isob K} {w : AutomorphicTensorProduct.Pl K}
    (gX : SolubleTowers.Gd h X w) (gZ : SolubleTowers.Gd h Z w) : SolubleTowers.Gd h (bn Bf X Z) w ∧ satI (bn Bf X Z) w = tens (satI X w) (satI Z w) :=
  ⟨fun P hP e => ⟨(gX P hP e).1, (spherical_and_satake_eq_tensor_key I hB (good_at_point gX P hP e) (good_at_point gZ P hP e)).1⟩, (spherical_and_satake_eq_tensor_key I hB gX gZ).2⟩
theorem chain (I : In) {h : k ≤ K} {Bf} (hB : IsUnitaryPartTensorProduct h Bf) (X : Isob K) (Q : ℕ → CF K → Prop)
    (h0 : ∀ σ ∈ X, Q 0 σ) (hs : ∀ j, ∀ ρ ∈ X, ∀ τ, Q j τ → ∀ σ ∈ Bf ρ τ, Q (j + 1) (twF (yy ρ + yy τ) σ)) :
    ∀ j : ℕ, ∃ P : Isob K, (∀ σ ∈ P, Q j σ) ∧ ∀ v, SolubleTowers.Gd h X v → SolubleTowers.Gd h P v ∧ satI P v = multisetTensorPow (satI X v) (j + 1) := fun j => by
  induction j with
  | zero => exact ⟨X, h0, fun v g => ⟨g, by simp [multisetTensorPow, CMBaseChange.tens_one]⟩⟩
  | succ j ih =>
    obtain ⟨P, hP, hv⟩ := ih
    refine ⟨bn Bf X P, fun σ m => ?_, fun v g => ?_⟩
    · obtain ⟨ρ, mρ, τ, mτ, σ₀, m₀, rfl⟩ := exists_of_mem_isobaricTensor m
      exact hs j ρ mρ τ (hP τ mτ) σ₀ m₀
    · have a := gd_bn_and_satI_bn_eq_tens I hB g (hv v g).1
      exact ⟨a.1, by rw [a.2, (hv v g).2]; rfl⟩
theorem F_le (I : In) {h : k ≤ K} (t : SolubleTowers.HasTensorProducts h) {X : Isob K} {v v' : AutomorphicTensorProduct.Pl K} (g : SolubleTowers.Gd h X v) (g' : SolubleTowers.Gd h X v') (x : ℝ) :
    TwistShiftChains.F (SymplecticTransfer.qv v) x (satI X v) ≤ TwistShiftChains.F (SymplecticTransfer.qv v') x (satI X v') := by
  obtain ⟨Bf, hB⟩ := pair t
  have ch := chain I hB X (fun _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
  refine le_of_pows (C := Real.exp |x|) (F_nonneg _ _ _) fun j => ?_
  obtain ⟨P, -, hP⟩ := ch j
  obtain ⟨a, ea⟩ := hP v g
  obtain ⟨a', ea'⟩ := hP v' g'
  have b := (F_bound I P (sphI_of_good a) x).2
  have b' := (F_bound I P (sphI_of_good a') x).1
  rw [ea, F_pow] at b
  rw [ea', F_pow] at b'
  have e2 : Real.exp (|x| / 2) * Real.exp (-|x| / 2) = 1 := by
    rw [← Real.exp_add, show |x| / 2 + -|x| / 2 = 0 by ring, Real.exp_zero]
  calc TwistShiftChains.F (SymplecticTransfer.qv v) x (satI X v) ^ (j + 1) ≤ Real.exp (|x| / 2) * TwistShiftChains.G x P := b
    _ = Real.exp (|x| / 2) * (Real.exp (|x| / 2) * (Real.exp (-|x| / 2) * TwistShiftChains.G x P)) := by
        rw [← mul_assoc (Real.exp (|x| / 2)) (Real.exp (-|x| / 2)), e2, one_mul]
    _ ≤ Real.exp (|x| / 2) * (Real.exp (|x| / 2) * TwistShiftChains.F (SymplecticTransfer.qv v') x (satI X v') ^ (j + 1)) := by gcongr
    _ = Real.exp |x| * TwistShiftChains.F (SymplecticTransfer.qv v') x (satI X v') ^ (j + 1) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
theorem exE (I : In) {h : k ≤ K} (t : SolubleTowers.HasTensorProducts h) {X : Isob K} (uX : AutomorphicTensorProduct.Unit X) {v v' : AutomorphicTensorProduct.Pl K}
    (g : SolubleTowers.Gd h X v) (g' : SolubleTowers.Gd h X v') : lg X v = lg X v' := multiset_eq_of_sum_exp_eq₂ _ _ fun x => by
  rw [sum_exp_logExponents_eq I uX (sphI_of_good g), sum_exp_logExponents_eq I uX (sphI_of_good g')]
  exact le_antisymm (F_le I t g g' x) (F_le I t g' g x)
theorem exists_exponent_bound_lt_half (I : In) {h : k ≤ K} (t : SolubleTowers.HasTensorProducts h) {X : Isob K} (uX : AutomorphicTensorProduct.Unit X) (h0 : X ≠ 0) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 / 2 ∧ ∀ v, SolubleTowers.Gd h X v → CMBaseChange.Top X v δ := by
  by_cases g : ∃ v, SolubleTowers.Gd h X v
  · obtain ⟨v₀, g₀⟩ := g
    obtain ⟨δ, d0, T⟩ := CMBaseChange.ex_top I uX h0 (sphI_of_good g₀)
    refine ⟨δ, d0, ?_, fun v gv => top_exponent_of_logExponents_eq I uX (sphI_of_good g₀) (sphI_of_good gv) (exE I t uX g₀ gv) T⟩
    obtain ⟨-, α, m, e⟩ := T
    obtain ⟨π, mπ, ma⟩ := Multiset.mem_bind.1 m
    have := CMBaseChange.small I π.f π.2 (uX π mπ) (sphI_of_good g₀ π mπ) ma
    rw [e] at this
    exact (Real.rpow_lt_rpow_left_iff (one_lt_residueCard₁₁ v₀)).1 this
  · exact ⟨0, le_rfl, by norm_num, fun v gv => (g ⟨v, gv⟩).elim⟩
theorem pow (I : In) {h : k ≤ K} (t : SolubleTowers.HasTensorProducts h) (𝒞 : CF K → Prop) (η : ℝ) (π : CF K) (h0 : 0 ≤ η)
    (hu : ∀ ρ, 𝒞 ρ → ρ.f.Unitary) (hπ : 𝒞 π)
    (hcl : ∀ ρ B, 𝒞 ρ → IsWeakTensorProduct₂ {π} {ρ} B → ∀ σ ∈ B, 𝒞 (U σ) ∧ |yy σ| ≤ η) : ∀ v, SolubleTowers.Gd h {π} v → Bd {π} v η := by
  intro v gv
  have uπ := hu π hπ
  obtain ⟨Bf, hB⟩ := pair t
  have ch := chain I hB {π} (fun j σ => 𝒞 (U σ) ∧ |yy σ| ≤ j * η)
    (fun σ m => by
      show 𝒞 (U σ) ∧ |yy σ| ≤ ((0 : ℕ) : ℝ) * η
      rw [Multiset.mem_singleton.1 m, U_unit uπ, shift_eq_zero_of_unitary uπ]
      simpa using hπ)
    (fun j ρ m τ hτ σ mσ => by
      show 𝒞 (U _) ∧ |yy _| ≤ ((j + 1 : ℕ) : ℝ) * η
      have e := Multiset.mem_singleton.1 m
      rw [e] at mσ ⊢
      have Wt : AutomorphicTensorProduct.IsWeakTensorProduct₂ {π} {U τ} (Bf π τ) := by
        have := weakTensor_of_isTensorAt I (hB π τ)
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
  have uX : AutomorphicTensorProduct.Unit ({π} : AutomorphicTensorProduct.Isob K) := fun p m => by rw [Multiset.mem_singleton.1 m]; exact uπ
  have a0 := norm_pos_iff.2 (ne_sat I uX (sphI_of_good gv) mα)
  obtain ⟨d, eα⟩ : ∃ d : ℝ, (SymplecticTransfer.qv v : ℝ) ^ d = ‖α‖ := ⟨_, Real.rpow_logb q0 hq.ne' a0⟩
  have dη : η < d := (Real.rpow_lt_rpow_left_iff hq).1 (by rw [eα]; exact cn)
  have bound : ∀ j : ℕ, ((j : ℝ) + 1) * d < j * η + 1 / 2 := fun j => by
    obtain ⟨P, hP, hv⟩ := ch j
    obtain ⟨gP, eP⟩ := hv v gv
    have m : α ^ (j + 1) ∈ AutomorphicTensorProduct.satI P v := by rw [eP]; exact TwistShiftChains.pow_mem mα _
    obtain ⟨σ, mσ, mb⟩ := Multiset.mem_bind.1 m
    have l := norm_lt I σ (sphI_of_good gP σ mσ) mb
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
end SphericalWeakTensor
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open SphericalWeakTensor in
theorem integralExponentsForceTempered : IntegralExponentsForceTempered₂ := by
  intro k K _ _ h tg ex iv π uπ c1
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  obtain ⟨E, T⟩ := CyclicBaseChange.Top.sym K
  have gc : ∀ᶠ v in cofinite, SolubleTowers.Gd h {π} v := SolubleTowers.E3.eventually_good_place_cofinite I h {π}
  obtain ⟨δ, d0, d1, top⟩ := SphericalWeakTensor.exists_exponent_bound_lt_half I tg (CyclicBaseChange.ExponentSymmetry.u1 uπ) (by simp)
  have bd : ExponentBoundAE {π} δ := gc.mono fun v g => (top v g).1
  have b := SphericalWeakTensor.pow I tg (fun ρ => ρ.f.Unitary ∧ Cong 1 (ex ρ)) 0 π le_rfl (fun ρ h => h.1) ⟨uπ, c1⟩ (by
    intro ρ B cρ W σ m
    obtain ⟨c, M, hM⟩ := CyclicBaseChange.ExponentSymmetry.congruence_closed_under_weakTensor E T iv 1 1 (by norm_num) π ρ uπ cρ.1 c1 cρ.2 B W σ m
    exact ⟨⟨BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary σ, c⟩, CyclicBaseChange.ExponentSymmetry.y0 d1
      (CyclicBaseChange.Top.sh K {π} {ρ} B δ (CyclicBaseChange.ExponentSymmetry.u1 uπ) (CyclicBaseChange.ExponentSymmetry.u1 cρ.1) W d0 bd σ m) hM⟩)
  filter_upwards [gc] with v g
  refine ⟨sphI_of_good g, fun α m => ?_⟩
  have b1 := b v g
  have sI : satI {π} v = sat (π.f.loc v) := by simp [satI]
  rw [sI] at m
  have hv : (π.f.loc v).Sph := sphI_of_good g π (Multiset.mem_singleton_self _)
  have le1 : ∀ β ∈ sat (π.f.loc v), ‖β‖ ≤ 1 := fun β hβ => by
    have := b1 β (by rw [sI]; exact hβ)
    simpa using this
  have mi : α⁻¹ ∈ (sat (π.f.loc v)).map (starRingEnd ℂ) := by
    rw [BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 uπ v hv]
    exact Multiset.mem_map_of_mem (·⁻¹) m
  obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 mi
  have n1 : ‖α‖⁻¹ ≤ 1 := by
    rw [← norm_inv, ← e, RCLike.norm_conj]
    exact le1 β hβ
  have ne : α ≠ 0 := BaseChangeAndInduction.UnitarityOfLifts.sat_ne I.glob I.exp π.f π.2 uπ v hv α m
  exact le_antisymm (le1 α m) ((inv_le_one₀ (norm_pos_iff.2 ne)).1 n1)
end CyclicBaseChange.E.TotallyComplexBase
