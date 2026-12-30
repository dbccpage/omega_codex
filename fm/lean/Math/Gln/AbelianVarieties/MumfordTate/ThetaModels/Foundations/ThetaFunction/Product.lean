import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SectionSpace

section

open Abc.Holomorphic
namespace Abc.ThetaFunction

open Complex Matrix Topology

theorem exists_character_of_prod_four_eq {E A : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have o1 : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have o2 : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have i1 : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have i2 : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := i1 (x + y) x a (by simpa using b)
    have q := i1 (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have i3 : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨z1, z2⟩, z3⟩, z4⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (o1 0)).inter_of_isOpen_right (d2 t) (o2 t)).nonempty
    have a := i2 _ _ z1 z2
    have b := i2 _ _ z3 z4
    have c := i2 _ _ z1 z3
    have d := i2 _ _ z2 z4
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, i3, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, i3, i2 _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem dense_ne_zero_of_differentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analyticOnNhd_of_differentiableOn isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

omit [DecidableEq n] in
theorem symplectic_add_fst (a b c : RealVector n) :
    realSymplectic (a + b) c = realSymplectic a c + realSymplectic b c := by
  simp only [realSymplectic, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem symplectic_add_snd (a b c : RealVector n) :
    realSymplectic a (b + c) = realSymplectic a b + realSymplectic a c := by
  simp only [realSymplectic, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem symplectic_smul_fst (r : ℝ) (a b : RealVector n) :
    realSymplectic (r • a) b = r * realSymplectic a b := by
  simp only [realSymplectic, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem symplectic_smul_snd (r : ℝ) (a b : RealVector n) :
    realSymplectic a (r • b) = r * realSymplectic a b := by
  simp only [realSymplectic, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem symplectic_swap_eq_neg (a b : RealVector n) :
    realSymplectic a b = - realSymplectic b a := by
  simp only [realSymplectic]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem symplectic_zero_snd (a : RealVector n) : realSymplectic a 0 = 0 := by simp [realSymplectic]

theorem neg_one_zpow_mul_self (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem theta_add_latticePoint_eq (h : IsPeriodMatrix Ω) (l : (n → ℤ) × (n →
    ℤ)) (y : RealVector n) :
    realTheta Ω (y + latticeVector l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expPiI
      (-(realSymplectic (latticeVector l) y : ℝ)) * realTheta Ω y := by
  have := congrFun (h.levelTranslate_latticeVector_realTheta l) y
  simp only [levelTranslate, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← expPiI_add]
  simp [expPiI_zero]

theorem holomorphic_prod_four_theta (h : IsPeriodMatrix Ω) {a b c d : RealVector n}
    (hs : a + b + c + d = 0) :
    IsHolomorphicSection Ω 1 fun x => realTheta Ω ((1 / 2 : ℝ) • x + a) * realTheta Ω
      ((1 / 2 : ℝ) • x + b) *
      realTheta Ω ((1 / 2 : ℝ) • x + c) * realTheta Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  have := IsHolomorphicSection.prod (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ =>
    h) (l := fun _ => 1)
    (G := fun i => levelTranslate 1 (![a, b, c, d] i) (realTheta Ω)) (fun i =>
      h.isHolomorphicSection_realTheta.levelTranslate h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, symplectic_smul_fst,
        symplectic_smul_snd, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, levelTranslate, LinearMap.smul_apply, LinearMap.id_apply,
    ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : expPiI (realSymplectic a y) * expPiI (realSymplectic b y) * expPiI
    (realSymplectic c y) * expPiI (realSymplectic d y) = 1 := by
    rw [← expPiI_add, ← expPiI_add, ← expPiI_add, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← symplectic_add_fst, ← symplectic_add_fst, ← symplectic_add_fst, hs, symplectic_swap_eq_neg,
      symplectic_zero_snd]
    simp [expPiI_zero]
  linear_combination (-(realTheta Ω (y + a) * realTheta Ω (y + b) * realTheta Ω
    (y + c) * realTheta Ω (y + d))) * e

theorem exists_sum_thetaVector_eq_prod (h : IsPeriodMatrix Ω) (hm : Even m) (h0 : m ≠ 0)
    {a b c d : RealVector n} (hs : a + b + c + d = 0) :
    ∃ e : LevelIndex n m → ℂ, ∀ x : RealVector n, ∑ i, e i * thetaCoordinate m Ω x i =
      realTheta Ω ((m / 2 : ℝ) • x + a) * realTheta Ω ((m / 2 : ℝ) • x + b) *
      realTheta Ω ((m / 2 : ℝ) • x + c) * realTheta Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ :=
    h.exists_eq_sum_levelTranslate hm h0 (holomorphic_prod_four_theta h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • latticeVector l) =
        (1 / 2 : ℝ) • x + latticeVector ((k : ℤ) • l) := by
      ext i <;> simp [latticeVector] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • latticeVector l = (2 : ℝ) • latticeVector ((k : ℤ) • l) := by
      ext i <;> simp [latticeVector] <;> ring
    simp only [levelTranslate, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have e3 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at e3
    subst e3
    simp only [add_right_comm y (latticeVector l'), theta_add_latticePoint_eq h]
    have s := neg_one_zpow_mul_self (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : expPiI ((1 : ℝ) * realSymplectic ((2 : ℝ) • latticeVector l') ((2 : ℝ) • y)) * expPiI
      (-(realSymplectic (latticeVector l') (y + a) : ℝ)) *
        expPiI (-(realSymplectic (latticeVector l') (y + b) : ℝ)) * expPiI
          (-(realSymplectic (latticeVector l') (y + c) : ℝ)) *
        expPiI (-(realSymplectic (latticeVector l') (y + d) : ℝ)) = 1 := by
      have z : realSymplectic (latticeVector l') a + realSymplectic
        (latticeVector l') b + realSymplectic (latticeVector l') c + realSymplectic
        (latticeVector l') d = 0 := by
        rw [← symplectic_add_snd, ← symplectic_add_snd, ← symplectic_add_snd, hs,
          symplectic_zero_snd]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← expPiI_add, ← expPiI_add, ← expPiI_add, ← expPiI_add, ← expPiI_zero]
      congr 1
      simp only [symplectic_add_snd, symplectic_smul_fst, symplectic_smul_snd]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (realTheta Ω (y + a) * realTheta Ω (y + b) * realTheta Ω
      (y + c) * realTheta Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end Abc.ThetaFunction

end

section

open Abc.Galois
namespace Abc.ThetaFunction

open Complex ComplexConjugate NumberField
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : AlgNumbers →+* ℂ}

open Matrix in
theorem exists_conj_theta_eq_of_conj_section {n : Type} [Fintype n] [DecidableEq n]
    {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : RealVector n → ℂ} (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (hm : Even m)
      (hF : IsHolomorphicSection Ω 1 F) (hF' : IsHolomorphicSection Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, levelTranslate 1 ((m : ℝ) • latticeVector l) F = F) (hl' : ∀ l,
      levelTranslate 1 ((m : ℝ) • latticeVector l) F' = F')
    (T : RealVector n →ₗ[ℝ] RealVector n) (Λ : AddSubgroup (RealVector n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (latticeVector l) = latticeVector (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (latticeVector l) = (m : ℝ) • latticeVector l' → ∃ l'',
      latticeVector l = (m : ℝ) • latticeVector l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (expPiI (realSymplectic a b)) = expPiI (realSymplectic (T a) (T b)))
    (h₅ : ∀ l, latticeVector l ∈ Λ) (h₆ : ∀ b : LevelIndex n m, realCharacteristic b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (realTheta Ω a) = d * realTheta Ω' (T a) := by
  have k : (Fintype.card (LevelIndex n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_eigenPart (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := exists_eigenPart_eq_smul h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := exists_smul_realCharacteristic_eq b
  have hu' : (m : ℝ) • T (realCharacteristic b) = latticeVector (u + (2 : ℤ) • U u) := by
    rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := exists_eigenPart_eq_smul_translate h' hm hF' hl' hu'
  choose r hr using fun c : LevelIndex n m => exists_characteristic_integralLift_add (m := m)
    (integralLift c + (2 : ℤ) • U (integralLift c))
  choose w hw using fun c => hr c 0
  simp only [show integralLift (0 : LevelIndex n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (integralLift c + (-1 : ℤ) • integralLift c') (w c + (-1 : ℤ) • w c') (by
      rw [latticeVector_add, latticeVector_zsmul, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [latticeVector_add, latticeVector_zsmul]
      push_cast
      module)
    rw [← Int.cast_natCast, ← latticeVector_zsmul] at hl
    exact eq_of_lift_eq_add_smul (l := l) (by rw [← latticePoint_injective hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (realTheta Ω a) = c * c₁ * realTheta Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - realCharacteristic b))
    have e' := congrFun hc' (T (a - realCharacteristic b))
    rw [characterPart, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => expPiI (-2 * realSymplectic (T (realCharacteristic b))
        (latticeVector (integralLift c))) • latticeAction (integralLift c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ =>
      (twistedShift_add_smul hm hl' hu' (integralLift (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [eigenPart, latticeAction, levelTranslate, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (expPiI_ne_zero (realSymplectic (T (realCharacteristic b))
      (T (a - realCharacteristic b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (integralLift l))
    rw [map_neg, map_add, realSymplectic_neg_fst, realSymplectic_neg_fst, realSymplectic_add_fst,
      realSymplectic_add_fst, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), expPiI_intCast_eq_zpow,
      map_zpow₀, map_neg,
      map_one, ← expPiI_intCast_eq_zpow,
        expPiI_congr (s := ((integralLift l + (2 : ℤ) • U (integralLift l)).1 ⬝ᵥ
        (integralLift l + (2 : ℤ) • U (integralLift l)).2 :
          ℤ)) (t := ((integralLift l).1 ⬝ᵥ (integralLift l).2 : ℤ))
        ((integralLift l).1 ⬝ᵥ (U (integralLift l)).2 + (U (integralLift l)).1 ⬝ᵥ
          (integralLift l).2 + 2 * ((U (integralLift l)).1 ⬝ᵥ (U (integralLift l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end Abc.ThetaFunction

end
