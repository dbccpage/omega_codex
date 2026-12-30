import Gln.GaussianModel.ArthurParameters.BaseChange.TestFunctions
import Gln.GaussianModel.ArthurParameters.BaseChange.ConvolutionKernel
import Gln.GaussianModel.ArthurParameters.BaseChange.Matching

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArthurParameters.Change
open MeasureTheory Filter Topology Arithmetic
open scoped CompactlySupported Pointwise ENNReal NNReal
variable {A A' R : Type} [Group A] [TopologicalSpace A] [Group A'] [TopologicalSpace A'] [Group R] [TopologicalSpace R] {m : ℕ}

theorem tsum_of_bijective {I J : Type} {f : I → ℝ≥0∞} {g : J → ℝ≥0∞} (e : I → J) (b : e.Bijective) (h : ∀ i, f i = g (e i)) : ∑' i, f i = ∑' j, g j :=
  (tsum_congr h).trans ((Equiv.ofBijective e b).tsum_eq g)

variable (A A' R m) in
structure Ascent where
  S : Level A R
  S' : Level A' (Fin (m + 1) → R)
  j : A →* A'
  θ : A' →* A'
  continuous_j : Continuous j
  continuous_θ : Continuous θ
  injective : Function.Injective j
  θ_j (g) : θ (j g) = j g
  real_j (g k) : S'.real (j g) k = S.real g
  real_θ (g k) : S'.real (θ g) k = S'.real g (k + 1)
  j_inc (r) : j (S.inc r) = S'.inc fun _ => r
  mem (g) : j g ∈ S'.L ↔ g ∈ S.L

attribute [fun_prop] Ascent.continuous_j Ascent.continuous_θ

structure Orbit (j : A →* A') (Λ' : Subgroup A') where
  Λ : Subgroup A
  [discrete : DiscreteTopology Λ]
  [measurable : MeasurableSpace (A ⧸ Λ)]
  [borel : BorelSpace (A ⧸ Λ)]
  μ : Measure (A ⧸ Λ)
  [probability : IsProbabilityMeasure μ]
  [invariant : SMulInvariantMeasure A _ μ]
  emb : A ⧸ Λ → A' ⧸ Λ'
  emb_smul (g x) : emb (g • x) = j g • emb x

attribute [instance high] Orbit.discrete Orbit.measurable Orbit.borel Orbit.probability Orbit.invariant

def steps (z : Fin m → R) (r : R) (k : Fin (m + 1)) : R := Matrix.vecCons 1 z k * Pi.mulSingle (M := fun _ => R) (Fin.last m) r k * (Matrix.vecCons 1 z (k + 1))⁻¹

variable [IsTopologicalGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [IsTopologicalGroup R] [T2Space R] [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R] [SecondCountableTopology R]

@[fun_prop] theorem continuous_steps : Continuous fun p : (Fin m → R) × R => steps p.1 p.2 := continuous_pi fun k => by
  have (k : Fin (m + 1)) : Continuous fun p : (Fin m → R) × R => Matrix.vecCons 1 p.1 k := (continuous_apply k).comp (continuous_const.matrixVecCons continuous_fst)
  exact ((this k).mul ((continuous_apply k).comp ((continuous_mulSingle (A := fun _ => R) (Fin.last m)).comp continuous_snd))).mul (this _).inv

section
variable {Λ : Subgroup A} [DiscreteTopology Λ]

theorem Level.exists_weight (S : Level A R) (Z : Subgroup A) (x : A ⧸ Λ) (le : ∀ z ∈ Z, z • x = x) :
    ∃ β : A → ℝ≥0∞, Measurable β ∧ (∀ k ∈ S.K, ∀ g, β (k * g) = β g) ∧ ∀ g, ∑' z : Z, β (g * z) = 1 := by
  induction x using QuotientGroup.induction_on with | H x
  have : DiscreteTopology Z := .of_continuous_injective (f := fun z : Z => (⟨x⁻¹ * (z * x), QuotientGroup.eq.1 (le z z.2).symm⟩ : Λ)) (by fun_prop) fun _ => by simp
  let _ := borel (A ⧸ Z)
  have : BorelSpace (A ⧸ Z) := ⟨rfl⟩
  obtain ⟨β, mβ, sum⟩ : ∃ β : A → ℝ≥0∞, Measurable β ∧ ∀ g, ∑' z : Z, β (g * z) = 1 := by
    refine ⟨(Set.range (sec Z)).indicator 1, measurable_const.indicator measurableEmbedding_sec.measurableSet_range, fun g => ?_⟩
    rw [← tsum_coset _ (mk_sec (g : A ⧸ Z)), tsum_eq_single 1]
    · simp
    intro z ne
    refine Set.indicator_of_notMem (s := Set.range _) (fun ⟨y, e⟩ => ne ?_) _
    obtain rfl : y = g := by simpa using congr((↑$e : A ⧸ Z))
    simpa using e.symm
  have : SecondCountableTopology S.K := inferInstanceAs (SecondCountableTopology (S.K : Set A))
  let κ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts S.K)
  refine ⟨fun g => ∫⁻ k : S.K, β (k.1⁻¹ * g) ∂κ, by fun_prop, fun k m g => ?_, fun g => ?_⟩
  · simpa [mul_assoc] using (lintegral_mul_left_eq_self (μ := κ) (fun l => β (l.1⁻¹ * (k * g))) ⟨k, m⟩).symm
  rw [← lintegral_tsum fun _ => by fun_prop]
  simpa [← mul_assoc, sum] using Measure.haarMeasure_self (G := S.K) (K₀ := ⊤)

variable {θ : A →* A} {τ : A ⧸ Λ → A ⧸ Λ} {J : Type} {δ : J → A} {x : J → A ⧸ Λ} (spin : ∀ g x, τ (g • x) = θ g • τ x) (loop : ∀ c, δ c • τ (x c) = x c)
  (distinct : ∀ c d g, g * δ c * (θ g)⁻¹ = δ d → g • x c = x d → c = d)
include spin loop distinct

theorem countable_classes : Countable J := by
  choose g e using fun c => MulAction.exists_smul_eq A (x c) (1 : A)
  obtain ⟨t, f⟩ := QuotientGroup.mk_surjective (τ (1 : A))
  have (c : J) : (g c * δ c * (θ (g c))⁻¹) • (t : A ⧸ Λ) = (1 : A) := by rw [f, ← e c]; simp [spin, mul_smul, loop]
  refine Function.Injective.countable (f := fun c => (⟨_, QuotientGroup.eq.1 (this c).symm⟩ : Λ)) fun c d h =>
    distinct c d ((g d)⁻¹ * g c) ?_ (by rw [mul_smul, inv_smul_eq_iff, e, e])
  simpa [mul_assoc] using congr((g d)⁻¹ * $h.1 * t⁻¹ * θ (g d))

theorem lintegral_classes [MeasurableSpace (A ⧸ Λ)] [BorelSpace (A ⧸ Λ)] (μ : Measure (A ⧸ Λ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure A _ μ]
    [(lift μ).IsMulRightInvariant] (cont : Continuous θ) {F : A ⧸ Λ → A → ℝ≥0∞} (mF : Measurable F.uncurry)
    (cover : ∀ b y, b • τ y = y → F y b ≠ 0 → ∃ c g, g * δ c * (θ g)⁻¹ = b ∧ g • x c = y) {β : J → A → ℝ≥0∞} (mβ : ∀ c, Measurable (β c))
    (sum : ∀ c g, ∑' z : {z // z * δ c * (θ z)⁻¹ = δ c ∧ z • x c = x c}, β c (g * z) = 1) :
    ∫⁻ y, kernel (F y) y (τ y) ∂μ = ∑' c, ∫⁻ g, β c g * F (g • x c) (g * δ c * (θ g)⁻¹) ∂lift μ := by
  have := countable_classes spin loop distinct
  have m (c) : Measurable fun g => β c g * F (g • x c) (g * δ c * (θ g)⁻¹) :=
    (mβ c).mul (mF.comp (Continuous.measurable (f := fun g => (g • x c, g * δ c * (θ g)⁻¹)) (by fun_prop)))
  simp only [fun c => (lintegral_kernel μ (m c) (x c)).symm]
  rw [← lintegral_tsum fun c => (measurable_kernel (x := fun y => y) (F := fun _ g => β c g * F (g • x c) (g * δ c * (θ g)⁻¹)) ((m c).comp measurable_snd) measurable_id measurable_const).aemeasurable]
  refine lintegral_congr fun y => ?_
  simp only [kernel]
  rw [← ENNReal.tsum_sigma, ← ENNReal.tsum_fiberwise _ fun p : Σ c, {g : A // g • x c = y} =>
    (⟨p.2 * δ p.1 * (θ p.2)⁻¹, by obtain ⟨c, g, rfl⟩ := p; simp [spin, mul_smul, loop]⟩ : {b : A // b • τ y = y})]
  refine tsum_congr fun b => .trans ?_ (tsum_congr (f := fun p => β p.1.1 p.1.2 * F y b) fun p => by rw [p.1.2.2, ← congrArg Subtype.val p.2])
  rw [ENNReal.tsum_mul_right]
  by_cases ne : F y b = 0
  · simp [ne]
  obtain ⟨c, g, e, f⟩ := cover b y b.2 ne
  refine (one_mul _).symm.trans (congrArg (· * _) ((sum c g).symm.trans ?_))
  refine tsum_of_bijective (fun z => ⟨⟨c, g * z, by rw [mul_smul, z.2.2, f]⟩, Subtype.ext (.trans ?_ e)⟩) ⟨fun _ _ h => ?_, ?_⟩ fun _ => rfl
  · simpa [mul_assoc] using congrArg (g * · * (θ g)⁻¹) z.2.1
  · exact Subtype.ext (mul_left_cancel (congrArg (·.1.2.1) h))
  rintro ⟨⟨d, h, p⟩, q⟩
  have r : g⁻¹ * h * δ d * (θ (g⁻¹ * h))⁻¹ = δ c := by simpa [← e, mul_assoc] using congr(g⁻¹ * $(congrArg Subtype.val q) * θ g)
  have s : (g⁻¹ * h) • x d = x c := by rw [mul_smul, p, ← f, inv_smul_smul]
  obtain rfl := distinct _ _ _ r s
  exact ⟨⟨_, r, s⟩, by simp⟩

end

variable [IsTopologicalGroup A'] [T2Space A'] [MeasurableSpace A'] [BorelSpace A'] [LocallyCompactSpace A'] [SecondCountableTopology A']

@[fun_prop] theorem Orbit.continuous_emb {j : A →* A'} {Λ'} (O : Orbit j Λ') (c : Continuous j) : Continuous O.emb :=
  QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 ((c.smul (continuous_const (y := O.emb (1 : A)))).congr (by simp [← O.emb_smul]))

namespace Ascent
variable (U : Ascent A A' R m) (ρ : Measure R) [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant]

local notation "ρ'" => Measure.pi fun _ => ρ

def up (z : Fin m → R) : A' := U.S'.inc (Matrix.vecCons 1 z)

@[fun_prop] theorem continuous_up : Continuous U.up := by unfold up; fun_prop

theorem lintegral_up (ν : Measure A) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (ν' : Measure A') [ν'.IsHaarMeasure] [ν'.IsMulRightInvariant]
    {F : A' → ℝ≥0∞} (mF : Measurable F) (inv : ∀ k ∈ U.S'.K, ∀ x, F (k * x) = F x) (cover : ∀ x, F x ≠ 0 → ∃ g, x * (U.j g)⁻¹ ∈ U.S'.L) :
    U.S'.scale ν' ρ' * ∫⁻ x, F x ∂ν' = ∫⁻ z, U.S.scale ν ρ * ∫⁻ g, F (U.up z * U.j g) ∂ν ∂ρ' := by
  have := QuotientGroup.discreteTopology U.S.isOpen
  have : Countable (A ⧸ U.S.L) := countable_of_Lindelof_of_discrete
  obtain ⟨g, inj, onto⟩ : ∃ g : A ⧸ U.S.L → A, (∀ i j, g i * (g j)⁻¹ ∈ U.S.L → i = j) ∧ ∀ x, ∃ j, x * (g j)⁻¹ ∈ U.S.L :=
    ⟨(·.out⁻¹), by simp [← QuotientGroup.eq], fun x => ⟨(x⁻¹ : A), by simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((x⁻¹ : A) : A ⧸ U.S.L)).symm⟩⟩
  rw [U.S'.lintegral_cosets ν' _ (fun i => U.j (g i)) (by simpa [← U.mem] using inj) mF inv fun x ne => let ⟨y, m⟩ := cover x ne
      (onto y).imp fun _ k => by simpa [mul_assoc] using mul_mem m ((U.mem _).2 k),
    lintegral_congr fun z => U.S.lintegral_cosets ν ρ g inj (by fun_prop) (fun k h x => ?_) fun x _ => onto x, lintegral_tsum fun _ => by fun_prop]
  · refine tsum_congr fun i => ?_
    rw [lintegral_lintegral_swap (by fun_prop), ← (measurePreserving_piFinSuccAbove (fun _ => ρ) 0).symm.lintegral_comp (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun r => (lintegral_mul_right_eq_self _ fun _ => r).symm.trans (lintegral_congr fun z => ?_)
    rw [map_mul U.j, U.j_inc, up, ← mul_assoc, ← map_mul]
    congr 3; ext k; cases k using Fin.cases <;> simp
  have e : U.S'.real (U.j k) = 1 := funext fun _ => (U.real_j ..).trans h.2
  rw [map_mul, up, ← (U.S'.commute e _).left_comm, inv _ ⟨(U.mem k).2 h.1, e⟩]

variable {Λ' : Subgroup A'} [DiscreteTopology Λ'] [MeasurableSpace (A' ⧸ Λ')] [BorelSpace (A' ⧸ Λ')] (μ : Measure (A' ⧸ Λ')) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure A' _ μ] [(lift μ).IsMulRightInvariant] {J : Type} [Fintype J] (O : J → Orbit U.j Λ') [∀ i, (lift (O i).μ).IsMulRightInvariant]
  {τ : A' ⧸ Λ' → A' ⧸ Λ'} {a : A} {a' : A'} (M : Matching U.j U.θ τ U.S'.L (U.S.cell a) (U.S'.cell a')) (spin : ∀ g x, τ (g • x) = U.θ g • τ x)
  (orbits : Set.BijOn (fun p : Σ i, A ⧸ (O i).Λ => (O p.1).emb p.2) .univ {x | τ x = x})
  (root : ∀ c, U.S'.real (M.δ c) = Pi.mulSingle (Fin.last m) (U.S.real (M.h c)))
include spin orbits root

set_option maxHeartbeats 800000 in
open Classical in
theorem lintegral_loops {F' : A' ⧸ Λ' → (Fin (m + 1) → R) → ℝ≥0∞} {F : (Fin m → R) → A' ⧸ Λ' → R → ℝ≥0∞} (mF' : Measurable ↿F') (mF : Measurable ↿F)
    (inv : ∀ k ∈ U.S'.K, ∀ x, F' (k • x) = F' x) (same : ∀ c g z, g * M.h c * g⁻¹ ∈ U.S.cell a →
      F' (U.up z • U.j g • M.ω' c) (steps z (U.S.real (g * M.h c * g⁻¹))) = F z (U.j g • M.ω c) (U.S.real (g * M.h c * g⁻¹))) :
    U.S'.scale (lift μ) ρ' * ∫⁻ x, kernel ((U.S'.cell a').indicator (F' x ∘ U.S'.real)) x (τ x) ∂μ =
      ∑ i, ∫⁻ z, U.S.scale (lift (O i).μ) ρ * ∫⁻ x, kernel ((U.S.cell a).indicator (F z ((O i).emb x) ∘ U.S.real)) x x ∂(O i).μ ∂ρ' := by
  have := countable_classes spin M.loop' M.distinct'
  choose β mβ left sum using fun c => U.S'.exists_weight
    { carrier := {z | z * M.δ c * (U.θ z)⁻¹ = M.δ c ∧ z • M.ω' c = M.ω' c}
      one_mem' := by simp
      mul_mem' := fun {y z} p q => ⟨.trans (by simpa [mul_assoc] using congrArg (y * · * (U.θ y)⁻¹) q.1) p.1, by rw [mul_smul, q.2, p.2]⟩
      inv_mem' := fun {z} p => ⟨by simpa [mul_assoc] using congrArg (z⁻¹ * · * U.θ z) p.1.symm, inv_smul_eq_iff.2 p.2.symm⟩ } (M.ω' c) fun _ h => h.2
  have m' : Measurable fun p : (A' ⧸ Λ') × A' => (U.S'.cell a').indicator (F' p.1 ∘ U.S'.real) p.2 :=
    .ite (measurable_snd (U.S'.isClopen_cell a').1.measurableSet) (mF'.comp (measurable_id.prodMap U.S'.continuous_real.measurable)) measurable_const
  let I (i) := {p : M.Class × A ⧸ (O i).Λ // (O i).emb p.2 = M.ω p.1}
  have inj (i) {x y} : (O i).emb x = (O i).emb y ↔ x = y := by simpa using orbits.injOn.eq_iff (x := ⟨i, x⟩) (y := ⟨i, y⟩) trivial trivial
  have bij : Function.Bijective fun p : Σ i, I i => p.2.1.1 := by
    refine ⟨?_, fun c => let ⟨p, _, e⟩ := orbits.surjOn (M.fixed c); ⟨⟨p.1, (c, p.2), e⟩, rfl⟩⟩
    rintro ⟨i, ⟨c, x⟩, e⟩ ⟨k, ⟨d, y⟩, f⟩ (rfl : c = d)
    cases orbits.injOn (x₁ := ⟨i, x⟩) (x₂ := ⟨k, y⟩) trivial trivial (e.trans f.symm); rfl
  rw [lintegral_classes spin M.loop' M.distinct' μ U.continuous_θ (F := fun x => (U.S'.cell a').indicator (F' x ∘ U.S'.real)) m'
    (fun b y e ne => M.cover' b y e (Set.mem_of_indicator_ne_zero ne)) mβ sum, ← ENNReal.tsum_mul_left, ← (Equiv.ofBijective _ bij).tsum_eq, ENNReal.tsum_sigma', tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Countable (I i) := (bij.1.comp sigma_mk_injective).countable
  let Φ (c g) := β c g * (U.S'.cell a').indicator (F' (g • M.ω' c) ∘ U.S'.real) (g * M.δ c * (U.θ g)⁻¹)
  have mΦ (c) : Measurable (Φ c) := (mβ c).mul (m'.comp (Continuous.measurable (f := fun g => (g • M.ω' c, g * M.δ c * (U.θ g)⁻¹)) (by fun_prop)))
  have level (c g l) (m : l ∈ U.S'.L) : l * g * M.δ c * (U.θ (l * g))⁻¹ ∈ U.S'.cell a' ↔ g * M.δ c * (U.θ g)⁻¹ ∈ U.S'.cell a' := by
    rw [M.support, M.support]; simp only [mul_assoc l, U.S'.L.mul_mem_cancel_left m]
  refine (tsum_congr fun c : I i => U.lintegral_up ρ (lift (O i).μ) (lift μ) (mΦ c.1.1) (fun k m g => ?_) fun g ne =>
    ((M.support ..).1 (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul ne))).imp fun _ h => h.1).trans ?_
  · have : U.S'.real (U.θ k) = 1 := funext (by simp [U.real_θ, Level.real_eq_one m])
    simp only [Φ, left _ k m, Set.indicator_apply, level _ g k m.1]
    simp [mul_smul, inv k m, this, Level.real_eq_one m]
  rw [← lintegral_tsum fun c => by
    exact (((mΦ _).comp (Continuous.measurable (f := fun p : _ × A => U.up p.1 * U.j p.2) (by fun_prop))).lintegral_prod_right'.const_mul _).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.tsum_mul_left, lintegral_classes (θ := .id A) (τ := fun x => x) (J := I i) (δ := (M.h ·.1.1)) (x := (·.1.2)) (β := fun c g => β c.1.1 (U.up z * U.j g))
    (fun _ _ => rfl) (fun c => by rw [← inj, Orbit.emb_smul, c.2, M.loop]) (fun c d g e f => sigma_mk_injective (β := I) <| bij.1 <|
      M.distinct _ _ g e (by rwa [← inj, Orbit.emb_smul, c.2, d.2] at f)) (O i).μ continuous_id]
  · refine congrArg _ (tsum_congr fun c => lintegral_congr fun g => congrArg (_ * ·) ?_)
    have mem : U.up z * U.j g * M.δ c.1.1 * (U.θ (U.up z * U.j g))⁻¹ ∈ U.S'.cell a' ↔ g * M.h c.1.1 * g⁻¹ ∈ U.S.cell a := by
      rw [level _ _ (U.up z) (U.S'.inc_mem _), M.support]
      refine ⟨fun ⟨h, p, q⟩ => ?_, fun p => ⟨g, by simp, p⟩⟩
      obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.1 q
      rw [← map_inv, ← map_mul, U.mem] at p
      exact DoubleCoset.mem_doubleCoset.2 ⟨_, mul_mem p hx, _, mul_mem hy (inv_mem p), by simpa [mul_assoc] using congr(g * h⁻¹ * $e * h * g⁻¹)⟩
    refine if_ctx_congr mem (fun p => ?_) fun _ => rfl
    rw [Orbit.emb_smul, c.2, mul_smul]
    exact .trans (congrArg (F' _) (funext (by simp [steps, U.real_θ, U.real_j, root, up, Pi.mulSingle_apply, mul_assoc]))) (same _ g z p)
  · exact .ite (measurable_snd (U.S.isClopen_cell a).1.measurableSet) (mF.comp ((measurable_const (a := z)).prodMk
      (((O i).continuous_emb U.continuous_j).measurable.prodMap U.S.continuous_real.measurable))) measurable_const
  · intro b y e ne
    obtain ⟨c, g, p, q⟩ := M.cover b ((O i).emb y) (orbits.mapsTo (x := ⟨i, y⟩) trivial) (by rw [← Orbit.emb_smul, e]) (Set.mem_of_indicator_ne_zero ne)
    exact ⟨⟨(c, g⁻¹ • y), by simp [Orbit.emb_smul, ← q]⟩, g, p, by simp⟩
  · exact fun c => (mβ _).comp (by fun_prop)
  refine fun c g => .trans ?_ (sum c.1.1 (U.up z * U.j g))
  simp only [map_mul, ← mul_assoc]
  have fix (h : A) : h • c.1.2 = c.1.2 ↔ U.j h • M.ω c.1.1 = M.ω c.1.1 := by rw [← inj, Orbit.emb_smul, c.2]
  exact tsum_of_bijective (fun h => ⟨U.j h.1, (M.stabilizer ..).2 ⟨_, rfl, h.2.1, (fix _).1 h.2.2⟩⟩) ⟨fun _ _ e => Subtype.ext (U.injective (congrArg Subtype.val e)),
    fun y => let ⟨h, e, p, q⟩ := (M.stabilizer ..).1 y.2; ⟨⟨h, p, (fix _).2 q⟩, Subtype.ext e⟩⟩ fun _ => rfl

end Ascent
end ArthurParameters.Change
