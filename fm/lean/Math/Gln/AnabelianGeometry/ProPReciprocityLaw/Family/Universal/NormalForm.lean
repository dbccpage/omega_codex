import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Connection
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.One

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Universal
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.J MumfordTateTateForms.LG.LevelRing.D

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b}

variable (Φ r) in
abbrev parameters (y : Fin n → ℂ) : Option (Fin g) → Fn g :=
  fj (fun j i => (r j i : ℂ)) (Φ.θ · y)

variable (Φ r) in
def HasQuadrics : Prop :=
  ∀ i, ∃ (c : Φ.ι × Φ.ι → Φ.Reg) (m : Option (Fin g) → Φ.Reg), ∀ y ∈ Φ.T,
    (∀ u, ∑ s, (c s).1 y * (Φ.θ s.1 y u * Φ.θ s.2 y u) = 0) ∧ ∀ v : Φ.ι → ℂ,
      v i = ∑ s, (c s).1 y * (Φ.θ s.1 y 0 * v s.2 + v s.1 * Φ.θ s.2 y 0) +
        ∑ j, (m j).1 y * ∑ i', (r j i' : ℂ) * v i'

theorem HasQuadrics.gradient (hq : HasQuadrics Φ r) (h : Pre Φ) (i : Φ.ι) :
    ∃ m : Option (Fin g) → Φ.Reg, ∀ y ∈ Φ.T,
      gr (Φ.θ i y) = ∑ j, (m j).1 y • gr (parameters Φ r y j) := by
  obtain ⟨c, m, e⟩ := hq i
  refine ⟨m, fun y hy => funext fun k => ((e y hy).2 fun i => gr (Φ.θ i y) k).trans ?_⟩
  rw [(quadric_jets (function_is_analytic h hy) (e y hy).1 k k).1, zero_add, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (gr_sum (function_is_analytic h hy) _ k).symm

theorem HasQuadrics.reframe (hq : HasQuadrics Φ r) (A B S : (Fin n → ℂ) → Mat ℂ g) :
    HasQuadrics (changeFrame Φ A B S) r := fun i => by
  obtain ⟨c, m, e⟩ := hq i
  refine ⟨c, m, fun y hy => ⟨fun u => ?_, fun v => ((e y hy).2 v).trans ?_⟩⟩
  · refine Eq.trans ?_ (mul_eq_zero_of_right (Complex.exp (u ⬝ᵥ S y *ᵥ u) ^ 2)
      ((e y hy).1 (B y *ᵥ u)))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (s : Φ.ι × Φ.ι) _ => ?_
    change (c s).1 y * (rf (B y) (S y) (Φ.θ s.1 y) u * rf (B y) (S y) (Φ.θ s.2 y) u) = _
    simp only [rf]
    ring
  · simp only [← reframe_apply_zero (f := Φ.θ _ y) (B y) (S y)]
    rfl

theorem HasDuplication.reframe (hd : HasDuplication Φ) (h : Pre Φ)
    {A B S : (Fin n → ℂ) → Mat ℂ g} (ha : Adm Φ A B S) : HasDuplication (changeFrame Φ A B S) := by
  obtain ⟨φ, hφ, hmul⟩ := hd
  refine ⟨fun i y => rf (B y) (S y + S y) (φ i y), fun y hy (i : Φ.ι) => ?_, fun i j => ?_⟩
  · obtain ⟨an, value, grad⟩ := hφ y hy i
    have symm := (ha.1 y hy).2
    refine ⟨analyticEverywhere_reframe an _ _, (reframe_apply_zero _ _).trans (value.trans (congrArg (· / 2) (reframe_apply_zero _ _).symm)),
      (gradient_reframe an _ (symm.add symm)).trans ?_⟩
    rw [grad]
    exact (gradient_reframe (function_is_analytic h hy i) _ symm).symm
  · obtain ⟨c, hc⟩ := hmul i j
    refine ⟨c, fun y hy z => ?_⟩
    have e := hc y hy (B y *ᵥ z)
    change _ = ∑ s : Φ.ι, (c s).1 y * rf (B y) (S y) (Φ.θ s y) (z + z)
    simp only [rf, mul_left_comm ((c _).1 y), ← Finset.mul_sum, mulVec_add, add_mulVec,
      add_dotProduct, dotProduct_add, Complex.exp_add] at e ⊢
    rw [← e]
    ring

variable (hs : Std Φ Z 0) (hb : Bas Φ l) (hR : Rel Φ Φ.Reg) (hq : HasQuadrics Φ r)
  (hd : HasDuplication Φ) (one : ∀ y ∈ Φ.T, parameters Φ r y none 0 = 1)
include hs hb hR hq hd one

theorem fam_of_normal (hn : ∀ y ∈ Φ.T, Nm (parameters Φ r y)) :
    Φ.Fam l ∧ IsParameterSystem Φ r := by
  have an (y) (hy : y ∈ Φ.T) := function_is_analytic hb.pre hy
  have hr : IsParameterSystem Φ r := by
    refine ⟨fun y hy j => ?_, fun y hy j k => ?_, hq⟩
    · cases j with
      | none => exact one y hy
      | some j => exact (hs_odd (analyticEverywhere_sum_mul (an y hy) _) fun z => ((hn y hy).1 z).2 j).2
    · exact ((hn y hy).gr (an y hy) k j).trans (if_congr .rfl (one y hy) rfl)
  have first (i k) : (fun y => gr (Φ.θ i y) k) ∈ RegularFunctionSubring Φ := by
    obtain ⟨m, e⟩ := hq.gradient hb.pre i
    refine ⟨m (some k), fun y hy => ?_⟩
    have unit (j) : gr (parameters Φ r y j) k = _ := (gr_sum (an y hy) _ k).trans (hr.deriv y hy j k)
    simp [e y hy, unit]
  have second (i k k') : (fun y => HessianAtOrigin (Φ.θ i y) k k') ∈ RegularFunctionSubring Φ := by
    obtain ⟨c, m, e⟩ := hq i
    refine regularOnBase_congr (neg_mem (regular_sum fun s => mul_mem (mem_regularOnBase_of_regular (c s).2)
      (add_mem (mul_mem (first s.1 k) (first s.2 k')) (mul_mem (first s.1 k') (first s.2 k)))))
      fun y hy => ((e y hy).2 fun i => HessianAtOrigin (Φ.θ i y) k k').trans ?_
    rw [(quadric_jets (an y hy) (e y hy).1 k k').2]
    simp [(hn y hy).hs (an y hy)]
  have normal : LevelRing.Nrm Φ := by
    refine ⟨⟨fun j i => LevelRing.K.ringHomToField _ _ (r j i), 1, fun y hy => ?_⟩, fun i k k' => ?_⟩
    · have := (hn y hy).dm fun _ => analyticEverywhere_sum_mul (an y hy) _
      exact ⟨(one_mul _).trans (one y hy), this.1, this.2, (hn y hy).1⟩
    · obtain ⟨c, e⟩ := first i k
      obtain ⟨c', e'⟩ := second i k k'
      exact ⟨c, c', fun y hy => ⟨e y hy, e' y hy⟩⟩
  exact ⟨fam_of (shapeRow_of stk) hs hb hR normal
    (connection_regular hs hb.pre hR (j2_of hb hR normal) hr hd)
    (PeriodBoundSiegelFamilies.klein PeriodBoundSiegelFamilies.law _ _ _ Φ Z 0 l hs hb hR) (apartRow_of stk _ _ _ Φ Z 0 l hs hb hR), hr⟩

theorem exists_reframe (hp : ∀ y ∈ Φ.T, Par (parameters Φ r y)) :
    ∃ A B S, Std (changeFrame Φ A B S) Z 0 ∧ (changeFrame Φ A B S).Fam l ∧
      IsParameterSystem (changeFrame Φ A B S) r := by
  have an (y) (hy : y ∈ Φ.T) := function_is_analytic hb.pre hy
  obtain ⟨β, fibre⟩ := fib hs hb (PeriodBoundSiegelFamilies.klein PeriodBoundSiegelFamilies.law _ _ _ Φ Z 0 l hs hb hR)
  have serves (y) (hy : y ∈ Φ.T) : NormalFrameCondition (parameters Φ r y) := by
    refine ⟨hp y hy, (one y hy).trans_ne one_ne_zero, fun zero => ?_⟩
    obtain ⟨v, ne, hv⟩ := exists_mulVec_eq_zero_iff.2 zero
    refine ne ((fibre y hy).imm v fun i => ?_)
    obtain ⟨m, e⟩ := hq.gradient hb.pre i
    have odd (j) : gr (parameters Φ r y (some j)) ⬝ᵥ v = 0 := congrFun hv j
    have even : gr (parameters Φ r y none) = 0 :=
      gr_even (analyticEverywhere_sum_mul (an y hy) _) fun z => (hp y hy z).1
    simp [e y hy, sum_dotProduct, odd, even]
  have ha := adm (r := fun j i => LevelRing.K.ringHomToField _ _ (r j i)) hb serves
  refine ⟨_, _, _, ha.std hs, fam_of_normal (ha.std hs) (ha.bas hb) (relations_changeFrame hR)
    (hq.reframe _ _ _) (hd.reframe hb.pre ha) (fun y hy => Eq.trans ?_ (one y hy))
    fun y hy => isNormal_jet_normalizedTheta (an y hy) (serves y hy)⟩
  exact Finset.sum_congr rfl fun i _ => congrArg _ (reframe_apply_zero _ _)

end MainClauses.AnabelianReciprocity.ProP.Family.Universal
