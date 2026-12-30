import Gln.Functoriality.SmallRank.Statements.TraceFormula.TwistedTraceFormula
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.Commutation
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.PolynomialAction
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.LocalUnitaryGroups
section
open scoped NumberField Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
def IsRightSphericalInvariant {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (V : Finset (Pl E)) (φ : SimpleTraceFormula.GF E N → ℂ) : Prop :=
  ∀ w ∈ V, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ∀ x, φ (x * UnitaryTraceFormula.inc w k) = φ x
def HeckePolynomialMultiplicativity : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (V : Finset (Pl E)) (P Q : MvPolynomial (V × Fin N) ℂ)
  (φ : SimpleTraceFormula.GF E N → ℂ), IsRightSphericalInvariant V φ → IsRightSphericalInvariant V (UnitaryTraceFormula.hP V Q φ) ∧ UnitaryTraceFormula.hP V (P * Q) φ = UnitaryTraceFormula.hP V P (UnitaryTraceFormula.hP V Q φ)
end TwistedTraceFormula
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
open _root_.TwistedTraceFormula.HeckeCommutation
section
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

def RightInvariantFunctions₅ (E : Type) [Field E] [NumberField E] (N : ℕ) (V : Finset (Pl E)) : Submodule ℂ (SimpleTraceFormula.GF E N → ℂ) where
  carrier := {φ | ∀ w ∈ V, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ∀ x, φ (x * UnitaryTraceFormula.inc w k) = φ x}
  add_mem' ha hb w hw k hk x := by
    simp only [Pi.add_apply, ha w hw k hk x, hb w hw k hk x]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c _ ha w hw k hk x := by
    simp only [Pi.smul_apply, ha w hw k hk x]

theorem mem_fixK_of_mem_WV {V : Finset (Pl E)} {y : SimpleTraceFormula.GF E N → ℂ} (hy : y ∈ RightInvariantFunctions₅ E N V) {w : Pl E} (hw : w ∈ V) :
    y ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (rr (localInclusionHom w)) := fix_iff.2 (hy w hw)

theorem Tk_mem_WV {V : Finset (Pl E)} (u : Pl E) (l : ℕ) {y : SimpleTraceFormula.GF E N → ℂ} (hy : y ∈ RightInvariantFunctions₅ E N V) :
    SphericalHeckeLinearMap₂ u N l y ∈ RightInvariantFunctions₅ E N V := by
  intro w hw k hk x
  by_cases h : u = w
  · subst h; exact fix_iff.1 (Tk_mem_fixK l (mem_fixK_of_mem_WV hy hw)) k hk x
  · have e : rr (localInclusionHom w) k y = y := funext (hy w hw k hk)
    have c := congrArg (fun A : Module.End ℂ (SimpleTraceFormula.GF E N → ℂ) => A y) (commute_Tk_rr_of_ne h l k).eq
    simp only [Module.End.mul_apply, e] at c
    exact (congrFun c x).symm

theorem foldr_val {V : Finset (Pl E)} (T' : V × Fin N → Module.End ℂ (RightInvariantFunctions₅ E N V))
    (hT : ∀ p (y : RightInvariantFunctions₅ E N V), (T' p y).1 = UnitaryTraceFormula.hT p.1.1 (p.2 + 1) y.1) (m : V × Fin N →₀ ℕ) (L : List (V × Fin N))
    (y : RightInvariantFunctions₅ E N V) : (L.foldr (fun p ψ => (T' p)^[m p] ψ) y).1 =
      L.foldr (fun p ψ => (UnitaryTraceFormula.hT p.1.1 (p.2 + 1))^[m p] ψ) y.1 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have sc : Function.Semiconj Subtype.val (T' p) (UnitaryTraceFormula.hT p.1.1 (p.2 + 1)) := hT p
    simp only [List.foldr_cons]
    rw [(sc.iterate_right (m p)) _, ih]

theorem hp_rep (V : Finset (Pl E)) : ∃ Ψ : MvPolynomial (V × Fin N) ℂ →ₐ[ℂ] Module.End ℂ (RightInvariantFunctions₅ E N V),
    ∀ P (y : RightInvariantFunctions₅ E N V), UnitaryTraceFormula.hP V P y.1 = (Ψ P y).1 := by
  let T' : V × Fin N → Module.End ℂ (RightInvariantFunctions₅ E N V) := fun p =>
    (SphericalHeckeLinearMap₂ p.1.1 N (p.2 + 1)).restrict fun y hy => Tk_mem_WV _ _ hy
  have hT : ∀ p (y : RightInvariantFunctions₅ E N V), (T' p y).1 = UnitaryTraceFormula.hT p.1.1 (p.2 + 1) y.1 := fun p y => (hT_eq _ _ _).symm
  have hc : ∀ p q, Commute (T' p) (T' q) := by
    intro p q
    refine LinearMap.ext fun y => Subtype.ext ?_
    show SphericalHeckeLinearMap₂ _ N _ (SphericalHeckeLinearMap₂ _ N _ y.1) = SphericalHeckeLinearMap₂ _ N _ (SphericalHeckeLinearMap₂ _ N _ y.1)
    by_cases h : p.1.1 = q.1.1
    · rw [h]; exact Tk_comm_of_mem_fixK _ _ (mem_fixK_of_mem_WV y.2 q.1.2)
    · exact congrArg (fun A : Module.End ℂ (SimpleTraceFormula.GF E N → ℂ) => A y.1) (commute_Tk_Tk_of_ne h _ _).eq
  obtain ⟨Ψ, hΨ⟩ := poly_rep T' hc
  refine ⟨Ψ, fun P y => ?_⟩
  rw [hΨ, UnitaryTraceFormula.hP, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Submodule.coe_smul, foldr_val T' hT]
end

theorem hpMul : HeckePolynomialMultiplicativity := by
  intro E _ N V P Q φ hφ
  obtain ⟨Ψ, R⟩ := hp_rep (N := N) V
  let y : RightInvariantFunctions₅ E N V := ⟨φ, hφ⟩
  have e : UnitaryTraceFormula.hP V Q φ = (Ψ Q y).1 := R Q y
  refine ⟨e ▸ (Ψ Q y).2, ?_⟩
  rw [e, R P, show UnitaryTraceFormula.hP V (P * Q) φ = _ from R (P * Q) y, map_mul, Module.End.mul_apply]
end TwistedTraceFormula
end
end
section
open Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
namespace HeckeMultiplicativity₂
variable {G : Type} [Group G]

def FT (H : Subgroup G) (L : (G → ℂ) → G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (a : ι → G), (∀ i, a i ∈ H) ∧ ∀ ψ x, L ψ x = ∑ i, c i * ψ (x * a i)

variable {H : Subgroup G}

theorem FT.id : FT H (fun ψ => ψ) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => H.one_mem, fun ψ x => by simp⟩

theorem FT.comp {L M : (G → ℂ) → G → ℂ} (hL : FT H L) (hM : FT H M) : FT H (fun ψ => L (M ψ)) := by
  obtain ⟨ι, _, c, a, ha, e⟩ := hL
  obtain ⟨κ, _, d, b, hb, f⟩ := hM
  refine ⟨ι × κ, inferInstance, fun p => c p.1 * d p.2, fun p => a p.1 * b p.2,
    fun p => H.mul_mem (ha _) (hb _), fun ψ x => ?_⟩
  beta_reduce
  rw [e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_assoc]

theorem FT.iter {L : (G → ℂ) → G → ℂ} (hL : FT H L) (m : ℕ) : FT H (L^[m]) := by
  induction m with
  | zero => exact FT.id
  | succ m ih =>
    have : L^[m + 1] = fun ψ => L^[m] (L ψ) := funext fun ψ => rfl
    rw [this]; exact ih.comp hL

theorem FT.zero : FT H (fun _ _ => 0) :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 1, fun _ => H.one_mem, fun ψ x => by simp⟩

theorem FT.add {L M : (G → ℂ) → G → ℂ} (hL : FT H L) (hM : FT H M) : FT H (fun ψ x => L ψ x + M ψ x) := by
  obtain ⟨ι, _, c, a, ha, e⟩ := hL
  obtain ⟨κ, _, d, b, hb, f⟩ := hM
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim a b, ?_, fun ψ x => ?_⟩
  · rintro (i | j)
    · exact ha i
    · exact hb j
  · beta_reduce
    rw [e, f, Fintype.sum_sum_type]; rfl

theorem FT.smul {L : (G → ℂ) → G → ℂ} (z : ℂ) (hL : FT H L) : FT H (fun ψ x => z * L ψ x) := by
  obtain ⟨ι, _, c, a, ha, e⟩ := hL
  refine ⟨ι, inferInstance, fun i => z * c i, a, ha, fun ψ x => ?_⟩
  beta_reduce
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem FT.sum {α : Type} (s : Finset α) {L : α → (G → ℂ) → G → ℂ} (h : ∀ i ∈ s, FT H (L i)) :
    FT H (fun ψ x => ∑ i ∈ s, L i ψ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FT.zero
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (congrArg (FT H) ?_).mp this
    funext ψ x
    rw [Finset.sum_insert hi]

theorem FT.bound {L : (G → ℂ) → G → ℂ} (hL : FT H L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : G → ℂ) (M : ℝ), (∀ y, ‖ψ y‖ ≤ M) → ∀ y, ‖L ψ y‖ ≤ C * M := by
  obtain ⟨ι, _, c, a, ha, e⟩ := hL
  refine ⟨∑ i, ‖c i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ψ M h y => ?_⟩
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem FT.iter_bound {L : (G → ℂ) → G → ℂ} (hL : FT H L) {φ : G → ℂ} {M : ℝ} (hM : ∀ y, ‖φ y‖ ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ m y, ‖(L^[m] φ) y‖ ≤ B ^ (m + 1) := by
  obtain ⟨C, hC, h⟩ := hL.bound
  refine ⟨max 1 (max C M), le_max_left _ _, fun m => ?_⟩
  set B := max 1 (max C M)
  have h1 : 1 ≤ B := le_max_left _ _
  have hCB : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hMB : M ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  induction m with
  | zero => intro y; simpa using (hM y).trans hMB
  | succ m ih =>
    intro y
    rw [Function.iterate_succ_apply']
    refine (h _ _ ih y).trans ?_
    rw [pow_succ' B (m + 1)]
    exact mul_le_mul_of_nonneg_right hCB (by positivity)

theorem FT.iter_supp {L : (G → ℂ) → G → ℂ} (hL : FT H L) {l : G → ℝ} (hl : ∀ x y, l (x * y) ≤ l x + l y) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (φ : G → ℂ) (R : ℝ), (∀ y, φ y ≠ 0 → l y ≤ R) → ∀ (m : ℕ) y, (L^[m] φ) y ≠ 0 → l y ≤ R + m * D := by
  obtain ⟨ι, _, c, a, ha, e⟩ := hL
  obtain ⟨D, hD⟩ := (Set.finite_range fun i => l (a i)⁻¹).bddAbove
  have hD' : ∀ i, l (a i)⁻¹ ≤ max 0 D := fun i => (hD ⟨i, rfl⟩).trans (le_max_right _ _)
  refine ⟨max 0 D, le_max_left _ _, fun φ R hφ m => ?_⟩
  induction m with
  | zero => intro y hy; simpa using hφ y hy
  | succ m ih =>
    intro y hy
    rw [Function.iterate_succ_apply', e] at hy
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have h1 := ih _ (right_ne_zero_of_mul hi)
    have h2 := hl (y * a i) (a i)⁻¹
    rw [mul_inv_cancel_right] at h2
    have h3 := hD' i
    push_cast
    linarith

theorem bdd_compact [TopologicalSpace G] [IsTopologicalGroup G] {l : G → ℝ} (hl : ∀ x y, l (x * y) ≤ l x + l y)
    {C : ℝ} (hC : ∀ᶠ y in 𝓝 (1 : G), l y ≤ C) {S : Set G} (hS : IsCompact S) : ∃ R, ∀ y ∈ S, l y ≤ R := by
  refine hS.induction_on (p := fun S => ∃ R, ∀ y ∈ S, l y ≤ R) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨R, h⟩; exact ⟨R, fun y hy => h y (hst hy)⟩
  · rintro s t ⟨R, h⟩ ⟨R', h'⟩
    refine ⟨max R R', ?_⟩
    rintro y (hy | hy)
    · exact (h y hy).trans (le_max_left _ _)
    · exact (h' y hy).trans (le_max_right _ _)
  · intro x _
    have c : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) :=
      (continuous_const.mul continuous_id).tendsto' _ _ (by simp)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (c.eventually hC), l x + C, fun y hy => ?_⟩
    have h := hl x (x⁻¹ * y)
    rw [mul_inv_cancel_left] at h
    have hy' : l (x⁻¹ * y) ≤ C := hy
    linarith
end HeckeMultiplicativity₂
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
namespace HeckeMultiplicativity₂
open _root_.TwistedTraceFormula.HeckeCommutation

section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def LC (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Submodule ℂ (G → ℂ) where
  carrier := {f | SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f}
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨(h.1.comp (fun z => c • z) : IsLocallyConstant _), h.2.smul_left (f := fun _ => c)⟩

theorem locallyConstantCompact_comp_mul_right {f : G → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (a : G) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun x => f (x * a) :=
  ⟨h.1.comp_continuous (continuous_mul_const a), h.2.comp_homeomorph (Homeomorph.mulRight a)⟩
end gen

variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem hT_sum (w : Pl E) (k : ℕ) (ψ : SimpleTraceFormula.GF E N → ℂ) (x : SimpleTraceFormula.GF E N) :
    UnitaryTraceFormula.hT w k ψ x = ∑ c ∈ (finite_doubleCoset_integralGL w (UnitaryTraceFormula.tk w N k)⁻¹).toFinset, ψ (x * UnitaryTraceFormula.inc w c.out) := by
  rw [UnitaryTraceFormula.hT, finsum_mem_eq_finite_toFinset_sum _ (finite_doubleCoset_integralGL w _)]

def TrivialAtConjugatePair (N : ℕ) (u : Pl E) [IsCMField E] : Subgroup (SimpleTraceFormula.GF E N) := (SimpleTraceFormula.cp u).ker ⊓ (SimpleTraceFormula.cp (UnitaryLift.cP u)).ker

theorem inclusion_mem_trivialAtConjugatePair [IsCMField E] {u w : Pl E} (h1 : w ≠ u) (h2 : w ≠ UnitaryLift.cP u) (g : GLv (Fin N) w) : UnitaryTraceFormula.inc w g ∈ TrivialAtConjugatePair N u :=
  ⟨(inc_spec w g).2 u h1.symm, (inc_spec w g).2 _ h2.symm⟩

theorem heckeOperator_trivialAtConjugatePair [IsCMField E] {u w : Pl E} (h1 : w ≠ u) (h2 : w ≠ UnitaryLift.cP u) (k : ℕ) : FT (TrivialAtConjugatePair N u) (UnitaryTraceFormula.hT (N := N) w k) := by
  refine ⟨(finite_doubleCoset_integralGL w (UnitaryTraceFormula.tk w N k)⁻¹).toFinset, inferInstance, fun _ => 1, fun c => UnitaryTraceFormula.inc w c.1.out,
    fun _ => inclusion_mem_trivialAtConjugatePair h1 h2 _, fun ψ x => ?_⟩
  rw [hT_sum, ← Finset.sum_coe_sort]
  simp only [one_mul]

theorem foldr_heckeOperator_subgroupProperty {H : Subgroup (SimpleTraceFormula.GF E N)} {V : Finset (Pl E)} (h : ∀ p : V × Fin N, FT H (UnitaryTraceFormula.hT (N := N) p.1.1 (p.2 + 1)))
    (m : V × Fin N →₀ ℕ) (L : List (V × Fin N)) :
    FT H (fun ψ => L.foldr (fun p ψ' => (UnitaryTraceFormula.hT (N := N) p.1.1 (p.2 + 1))^[m p] ψ') ψ) := by
  induction L with
  | nil => exact FT.id
  | cons p L ih => exact ((h p).iter (m p)).comp ih

theorem heckePolynomial_subgroupProperty {H : Subgroup (SimpleTraceFormula.GF E N)} {V : Finset (Pl E)} (h : ∀ p : V × Fin N, FT H (UnitaryTraceFormula.hT (N := N) p.1.1 (p.2 + 1)))
    (P : MvPolynomial (V × Fin N) ℂ) : FT H (UnitaryTraceFormula.hP V P) := by
  have := FT.sum P.support (L := fun m ψ x => P.coeff m *
    (Finset.univ.toList.foldr (fun p ψ' => (UnitaryTraceFormula.hT (N := N) p.1.1 (p.2 + 1))^[m p] ψ') ψ) x)
    fun m _ => (foldr_heckeOperator_subgroupProperty h m _).smul (P.coeff m)
  refine (congrArg (FT H) ?_).mp this
  funext ψ x
  simp [UnitaryTraceFormula.hP, Finset.sum_apply]

theorem hP_mem {S : Submodule ℂ (SimpleTraceFormula.GF E N → ℂ)} {V : Finset (Pl E)}
    (h : ∀ p : V × Fin N, ∀ ψ ∈ S, UnitaryTraceFormula.hT (N := N) p.1.1 (p.2 + 1) ψ ∈ S) (P : MvPolynomial (V × Fin N) ℂ)
    {ψ : SimpleTraceFormula.GF E N → ℂ} (hψ : ψ ∈ S) : UnitaryTraceFormula.hP V P ψ ∈ S := by
  refine S.sum_mem fun m _ => S.smul_mem _ ?_
  generalize (Finset.univ : Finset (V × Fin N)).toList = L
  induction L with
  | nil => exact hψ
  | cons p L ih =>
    rw [List.foldr_cons]
    generalize L.foldr _ _ = ψ' at ih
    induction m p with
    | zero => exact ih
    | succ i hi => rw [Function.iterate_succ_apply']; exact h p _ hi

theorem hP_pow (V : Finset (Pl E)) (P : MvPolynomial (V × Fin N) ℂ) {φ : SimpleTraceFormula.GF E N → ℂ}
    (hφ : φ ∈ RightInvariantFunctions₅ E N V) (m : ℕ) : UnitaryTraceFormula.hP V (P ^ m) φ = (UnitaryTraceFormula.hP V P)^[m] φ := by
  obtain ⟨Ψ, R⟩ := hp_rep (N := N) V
  have key : ∀ (m : ℕ) (y : RightInvariantFunctions₅ E N V), (Ψ (P ^ m) y).1 = (UnitaryTraceFormula.hP V P)^[m] y.1 := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ, map_mul, Module.End.mul_apply, ih, Function.iterate_succ_apply, ← R]
  exact (R (P ^ m) ⟨φ, hφ⟩).trans (key m ⟨φ, hφ⟩)
end HeckeMultiplicativity₂
end TwistedTraceFormula
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula
namespace HeckeMultiplicativity₂
open _root_.TwistedTraceFormula.HeckeCommutation
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}

def TS (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (u : Pl E) : Submodule ℂ (SimpleTraceFormula.GF E (n + 1) → ℂ) where
  carrier := {φ | TestFn J u φ}
  add_mem' {a b} ha hb := ⟨(LC _).add_mem ha.testFnLocallyConstantCompactSupport hb.testFnLocallyConstantCompactSupport,
    fun j hj x => by
      simp only [Pi.add_apply, (ha.inv j hj x).1, (ha.inv j hj x).2, (hb.inv j hj x).1, (hb.inv j hj x).2, and_self],
    fun x hx => by
      by_cases h : a x = 0
      · exact hb.reg x fun h' => hx (by simp [h, h'])
      · exact ha.reg x h⟩
  zero_mem' := ⟨(LC _).zero_mem, fun _ _ _ => ⟨rfl, rfl⟩, fun x hx => absurd rfl hx⟩
  smul_mem' c a ha := ⟨(LC _).smul_mem c ha.testFnLocallyConstantCompactSupport,
    fun j hj x => by simp only [Pi.smul_apply, (ha.inv j hj x).1, (ha.inv j hj x).2, and_self],
    fun x hx => ha.reg x fun h => hx (by simp [h])⟩

theorem cp_star_eq_one {u : Pl E} {a : SimpleTraceFormula.GF E (n + 1)} (h : SimpleTraceFormula.cp (UnitaryLift.cP u) a = 1) : SimpleTraceFormula.cp u (star a) = 1 := by
  rw [OrbitalEulerProduct.localComponent_star (AutomorphyLiftingStatement.cPl_cPl u), h, map_one, inv_one]

theorem reg_eq {u : Pl E} (x : SimpleTraceFormula.GF E (n + 1)) {a : SimpleTraceFormula.GF E (n + 1)} (ha : a ∈ TrivialAtConjugatePair (n + 1) u) :
    SimpleTraceFormula.cp u ((star (x * a))⁻¹ * (x * a)) = SimpleTraceFormula.cp u ((star x)⁻¹ * x) := by
  have h1 : SimpleTraceFormula.cp u a = 1 := ha.1
  have h2 := cp_star_eq_one (n := n) (u := u) (a := a) ha.2
  simp only [map_mul, map_inv, star_mul, h1, h2, one_mul, mul_one]

theorem inc_J {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {w : Pl E} {k : GLv (Fin (n + 1)) w} (hk : k ∈ J w) (v : Pl E) :
    SimpleTraceFormula.cp v (UnitaryTraceFormula.inc w k) ∈ J v := by
  by_cases h : v = w
  · subst h; rw [(inc_spec v k).1]; exact hk
  · rw [(inc_spec w k).2 v h]; exact one_mem _

theorem testFn_heckeOperator {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {u w : Pl E} (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)))
    (h1 : w ≠ u) (h2 : w ≠ UnitaryLift.cP u) (k : ℕ) {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : TestFn J u ψ) :
    TestFn J u (UnitaryTraceFormula.hT w k ψ) := by
  have eq : UnitaryTraceFormula.hT w k ψ = ∑ c ∈ (finite_doubleCoset_integralGL w (UnitaryTraceFormula.tk w (n + 1) k)⁻¹).toFinset, fun x => ψ (x * UnitaryTraceFormula.inc w c.out) :=
    funext fun x => by rw [hT_sum, Finset.sum_apply]
  refine ⟨?_, fun j hj x => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [eq]; exact (LC _).sum_mem fun c _ => locallyConstantCompact_comp_mul_right h.testFnLocallyConstantCompactSupport _
  · rw [hT_sum, hT_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc]; exact (h.inv j hj _).1
  · have hk0 : SimpleTraceFormula.cp w j ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := hJ ▸ hj w
    set k0 := SimpleTraceFormula.cp w j with hk0'
    set j' := (UnitaryTraceFormula.inc w k0)⁻¹ * j with hj'
    have e1 : SimpleTraceFormula.cp w j' = 1 := by
      rw [hj', map_mul, map_inv, (inc_spec w k0).1, ← hk0', inv_mul_cancel]
    have e2 : ∀ v, SimpleTraceFormula.cp v j' ∈ J v := fun v => by
      rw [hj', map_mul, map_inv]
      exact (J v).mul_mem ((J v).inv_mem (inc_J (hJ.symm ▸ hk0) v)) (hj v)
    have comm : ∀ g, UnitaryTraceFormula.inc w g * j' = j' * UnitaryTraceFormula.inc w g := fun g => SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun v => by
      by_cases hv : v = w
      · subst hv; simp [(inc_spec v g).1, e1]
      · simp [(inc_spec w g).2 v hv]
    have s1 : ∀ y, UnitaryTraceFormula.hT w k ψ (y * j') = UnitaryTraceFormula.hT w k ψ y := fun y => by
      rw [hT_sum, hT_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_assoc, ← comm, ← mul_assoc]; exact (h.inv j' e2 _).2
    have fx : ψ ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (rr (localInclusionHom w)) :=
      fix_iff.2 fun g hg x => (h.inv _ (inc_J (hJ ▸ hg)) x).2
    have s2 := fix_iff.1 (Tk_mem_fixK k fx) k0 hk0 x
    rw [← hT_eq] at s2
    have e3 : j = UnitaryTraceFormula.inc w k0 * j' := by rw [hj', mul_inv_cancel_left]
    rw [e3, ← mul_assoc, s1, s2]
  · rw [hT_sum] at hx
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have := h.reg _ hc
    rwa [reg_eq x (inclusion_mem_trivialAtConjugatePair h1 h2 _)] at this

theorem testFn_iterate_hP {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {u : Pl E} {V : Finset (Pl E)}
    (hJ : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (hu : u ∉ V) (hc : UnitaryLift.cP u ∉ V)
    (P : MvPolynomial (V × Fin (n + 1)) ℂ) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : TestFn J u φ) (m : ℕ) :
    TestFn J u ((UnitaryTraceFormula.hP V P)^[m] φ) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hP_mem (S := TS J u) (fun p ψ hψ => testFn_heckeOperator (hJ _ p.1.2) (show p.1.1 ≠ u from fun e => hu (e ▸ p.1.2))
      (show p.1.1 ≠ UnitaryLift.cP u from fun e => hc (e ▸ p.1.2)) _ hψ) P ih

theorem mem_WV_of_testFn {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {u : Pl E} {V : Finset (Pl E)}
    (hJ : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {φ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : TestFn J u φ) : φ ∈ RightInvariantFunctions₅ E (n + 1) V :=
  fun w hw k hk x => (h.inv _ (inc_J ((hJ w hw).symm ▸ hk)) x).2
end HeckeMultiplicativity₂
end TwistedTraceFormula
end
end
