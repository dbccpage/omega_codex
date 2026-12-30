import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.CharacterKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Commutant.GrowthBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type} {V : Subgroup X.Q} {M : OnePunctureFrame X} {o : Fin M.C.g} {T : X.F → X.F}
theorem coeffwise_operator_eq_sum_mul_of_eqOn (an : LogarithmConvergenceBounds₂) (g : IsBoundedBiderivation T) (h : EvOp T) (u : IsOpen (V : Set X.Q)) {κ : Type} [Fintype κ] {F : κ → X.Q → PS p σ} {G} (r : κ → PS p σ) (a : ∀ m, F m ∈ seriesValuedFunctionSpace X σ) (b : G ∈ seriesValuedFunctionSpace X σ)
    (e : ∀ v ∈ V, G v = ∑ m, F m v * r m) (v) (m : v ∈ V) : cf T G v = ∑ m, cf T (F m) v * r m := by
  obtain ⟨l, s⟩ := h.lin
  have t {F} (a : F ∈ seriesValuedFunctionSpace X σ) : cf T F = SurfaceGroupOuterActions.M.mkL l F := funext₂ fun q I => congrFun (s _ (a I)) q
  have c : ∑ m, r m • F m ∈ seriesValuedFunctionSpace X σ := sum_mem fun m _ => Submodule.smul_mem _ _ (a m)
  refine (show cf T G v = cf T (∑ m, r m • F m) v from funext fun I => ?_).trans (by simp [t c, t (a _), mul_comm])
  simpa [ctI, m, cf, -Finset.sum_apply] using congrFun (indicator_mul_operator_eq_of_eqOn an g u (b I) (c I) fun x n => congrFun ((e x n).trans (by simp [mul_comm])) I) v
theorem map_mem_and_commutes_coeffwise_operator {φ : PS p σ → PS p Unit} (h : ∀ I, ∃ (S : Finset (σ →₀ ℕ)) (r : _ → ℂ_[p]), ∀ f, φ f I = ∑ J ∈ S, r J * f J) {F} (a : F ∈ seriesValuedFunctionSpace X σ) :
    (fun q => φ (F q)) ∈ seriesValuedFunctionSpace X Unit ∧ ∀ T, EvOp T → ∀ q, φ (cf T F q) = cf T (fun q => φ (F q)) q := by
  choose S r h using h
  have e (I) : (fun q => φ (F q) I) = ∑ J ∈ S I, r I J • fun q => F q J := funext fun q => by simp [h]
  have c (I) : (fun q => φ (F q) I) ∈ evS X := e I ▸ sum_mem fun J _ => Submodule.smul_mem _ _ (a J)
  refine ⟨c, fun T t q => funext fun I => ?_⟩
  obtain ⟨l, s⟩ := t.lin
  rw [h, cf, s _ (c I), e]; simp [cf, s _ (a _)]
theorem continuous_coeffwise_operator (h : EvOp T) {F} (a : F ∈ seriesValuedFunctionSpace X σ) : Continuous (cf T F) := continuous_of_mem_seriesValuedFunctionSpace fun I => h.mem (a I)
theorem CharacterLine.two_character_sum_eq_mul_character_sub_one (L : CharacterLine M o) (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V) (an : LogarithmConvergenceBounds₂) {ε ζ l} {d : M.J o → X.Q → PS p Unit} (s : ∀ k, (∀ I, Continuous fun y => d k y I) ∧ (∀ i, d k (M.z i) = 0) ∧
    ∀ x y, d k (x * y) = d k x + L.ch (ε * ζ) x * d k y + L.c ε l x 0 • (L.ch ζ x * L.c ζ k y)) : (∀ k, d k ∈ seriesValuedFunctionSpace X Unit) ∧ ∀ w (g : IsBoundedBiderivation (ev w)), (∀ η, ⇑(L.ch η) ∈ evR X Unit (operatorKernelSubmodule g) ∧ ∀ k, (L.c η k · 0) ∈ operatorKernelSubmodule g) →
    ∀ k, ∃ β β', ∀ x, (L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) (L.c ζ k) x = (L.ch ζ (M.z (.inl o)) - 1) * ∑ i, L.A ζ w i k * L.c ζ i x + β * (L.ch ζ x - 1) ∧
      (L.ch (ε * ζ) (M.z (.inl o)) - 1) * ((L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) (d k) x - (L.ch ζ (M.z (.inl o)) - 1) * ∑ i, L.A ζ w i k * d i x - β * (C (L.c ε l x 0) * L.ch ζ x) -
        ∑ i : M.J o, ((L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) (d k) (M.z i) - L.c ε l (M.z i) 0 • cf (ev w) (L.c ζ k) (M.z (.inl o))) * L.c (ε * ζ) i x) = β' * (L.ch (ε * ζ) x - 1) := by
  have u := h.2.2.1
  have a (k) : d k ∈ seriesValuedFunctionSpace X Unit := (coeffDegreeBelow_succ_of_cocycle (a := d k) (a' := fun x => L.c ε l x 0 • L.ch ζ x) (s k).1 (coeffDegreeBelow_succ_of_invariant u (H := 1) (fun _ _ _ => rfl) 1) ((L.coeffDegreeBelow_two_character_and_cocycle h z ζ).2 k)
    fun x m => ⟨L.rootOfUnity_character_trivial_on_subgroup h z (ε * ζ) x m, by simp [(s k).2.2]⟩).mem an u
  refine ⟨a, fun w g t k => ?_⟩
  have c := ((L.coeffDegreeBelow_two_character_and_cocycle h z ζ).2 k).mem an u
  have e1 := L.cocycle_expansion_mul_character_sub_one ζ (continuous_coeffwise_operator (ev_ev an w) c) (by simpa using coeffwise_operator_cocycle_eq an g c c (t ζ).1 (zero_mem _) (by simp [L.cocycleIdentity₂]))
  have e2 := coeffwise_operator_cocycle_eq (a := fun x => L.c ε l x 0 • L.ch ζ x) an g (a k) c (t (ε * ζ)).1 (fun I => operatorKernelSubmodule_mul_mem ((t ε).2 l) ((t ζ).1 I)) (by simp [(s k).2.2])
  have := continuous_coeffwise_operator (ev_ev an w) (a k)
  have := fun i => continuous_of_mem_seriesValuedFunctionSpace (a i)
  have := L.continuous_rootOfUnity_seriesCharacter ζ
  have : Continuous fun x => (C (L.c ε l x 0) : PS p Unit) := WithPiTopology.continuous_C.comp ((L.con ε 0).2 l)
  have e3 := L.cocycle_expansion_mul_character_sub_one (ε * ζ) (F := fun x => (L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) (d k) x - (L.ch ζ (M.z (.inl o)) - 1) * ∑ i, L.A ζ w i k * d i x -
    cf (ev w) (L.c ζ k) (M.z (.inl o)) * (C (L.c ε l x 0) * L.ch ζ x)) (by fun_prop) fun x y => by
      have q := (L.twistedCocycleFamily_cocycle (fun _ => ε) (some (0, l))).2 x y
      simp only [CharacterLine.twistedCocycleFamily, Option.elim] at q
      simp only [e2, (s _).2.2, q, map_add, map_mul, mul_add, Finset.sum_add_distrib, smul_eq_C_mul, L.line_character_mul_root, mul_left_comm (L.A ζ w _ k), mul_assoc, ← Finset.mul_sum]
      simp only [CharacterLine.A, of_apply]
      linear_combination C (L.c ε l x 0) * L.ch ζ x * e1 y
  refine ⟨_, _, fun x => ⟨e1 x, (mul_sub _ _ _).trans (sub_eq_iff_eq_add'.2 ((e3 x).trans (congrArg (_ * · + _) (Finset.sum_congr rfl fun i _ => ?_))))⟩⟩
  simp only [(s _).2.1, (L.val ζ i).1, if_neg i.2, smul_eq_C_mul, mul_zero, Finset.sum_const_zero]; ring
end ProPGrothendieck.SurfaceGroupOuterActions.K
