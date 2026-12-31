import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
theorem y2_lin {A U : Type} [CommRing A] [IsDomain A] [Fintype U] (W : Submodule A (U → A)) (ε : U → A) (h : ∀ g : A, g • ε ∈ W → g = 0) :
    ∃ Φ : (U → A) →ₗ[A] A, (∀ r ∈ W, Φ r = 0) ∧ Φ ε ≠ 0 := by
  classical
  let K := FractionRing A
  let φ : (U → A) →ₗ[A] (U → K) := (Algebra.linearMap A K).compLeft U
  have i : Function.Injective φ := fun a b e => funext fun u => IsFractionRing.injective A K (congrFun e u)
  have n : φ ε ∉ Submodule.span K (W.map φ : Set (U → K)) := fun m => by
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors A) K _ _ m
    rw [Submodule.span_eq, Submonoid.smul_def, ← map_smul] at ht
    obtain ⟨r, m, e⟩ := ht
    exact nonZeroDivisors.ne_zero t.2 (h t (i e ▸ m))
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (fun u => f (Pi.single u 1))
  choose s hs using ht
  have k : ∀ r, algebraMap A K (Fintype.linearCombination A s r) = algebraMap A K t * f (φ r) := fun r => by
    rw [pi_eq_sum_univ' (φ r), map_sum, Finset.mul_sum, Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_eq_mul, map_mul, hs, map_smul, Algebra.smul_def, smul_eq_mul, mul_left_comm]
    rfl
  refine ⟨Fintype.linearCombination A s, fun r m => IsFractionRing.injective A K ?_, fun e => f1 ?_⟩
  · rw [k, map_zero, show f (φ r) = 0 from (Submodule.mem_bot K).1 (f2 ▸ Submodule.mem_map_of_mem (Submodule.subset_span (Submodule.mem_map_of_mem m))), mul_zero]
  · have := k ε
    rw [e, map_zero, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t.2)
section
variable {V A R I : Type} [Group V] [CommRing A] [CommRing R] [Fintype I]
def secondFoxExpression (e : A →+* R) (α : I → A) (β : Matrix I I A) (w v c : I → R) : R := ∑ i, e (α i) * w i + ∑ i, ∑ j, e (β i j) * v i * c j
theorem y2_add (e : A →+* R) (α α' γ γ' : I → A) (β β' : Matrix I I A) (u u' : A) (w v c : I → R) : secondFoxExpression e (α + u • α') (β + u • β' + of fun i j => γ i * u' * γ' j) w v c =
    secondFoxExpression e α β w v c + e u * secondFoxExpression e α' β' w v c + (∑ i, e (γ i) * v i) * e u' * ∑ i, e (γ' i) * c i := by
  simp only [secondFoxExpression, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, map_add, map_mul, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_assoc, mul_left_comm, add_assoc, add_left_comm]
def unipotentShapeMatrix (χ ψ : V →* R) (v c : V → R) (y : V) (B : R) : Matrix (Fin 3) (Fin 3) R := !![ψ y * χ y, v y * χ y, B; 0, χ y, c y; 0, 0, 1]
variable {χ ψ : V →* R} {v c : V → R} (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (hc : ∀ s t, c (s * t) = c s + χ s * c t)
include hv hc
theorem y2_one : unipotentShapeMatrix χ ψ v c 1 0 = 1 := by
  simp [unipotentShapeMatrix, twistedCocycle_one hv, twistedCocycle_one hc, one_fin_three]
theorem y2_mul (s t : V) (B B' : R) : unipotentShapeMatrix χ ψ v c s B * unipotentShapeMatrix χ ψ v c t B' = unipotentShapeMatrix χ ψ v c (s * t) (B + ψ s * χ s * B' + v s * χ s * c t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentShapeMatrix, Matrix.mul_apply, Fin.sum_univ_three, hv, hc] <;> ring
end
theorem y2_free {V A I : Type} [Group V] [CommRing A] [Fintype I] (x : I → V) (χ₁ χ₂ : V →* A) (γ₁ γ₂ : V → I → A) (g : FreeGroup I) : ∃ α β, ∀ (R : Type) [CommRing R] (e : A →+* R) (v c : V → R) (w : I → R)
    (M : I → GL (Fin 3) R), (∀ s t, v (s * t) = v s + e.toMonoidHom.comp χ₂ s * v t) → (∀ s t, c (s * t) = c s + e.toMonoidHom.comp χ₁ s * c t) → (∀ y, v y = ∑ i, e (γ₂ y i) * v (x i)) → (∀ y, c y = ∑ i, e (γ₁ y i) * c (x i)) →
    (∀ i, (M i).1 = unipotentShapeMatrix (e.toMonoidHom.comp χ₁) (e.toMonoidHom.comp χ₂) v c (x i) (w i)) →
    (FreeGroup.lift M g).1 = unipotentShapeMatrix (e.toMonoidHom.comp χ₁) (e.toMonoidHom.comp χ₂) v c (FreeGroup.lift x g) (secondFoxExpression e α β w (v ∘ x) (c ∘ x)) := by
  classical
  set π := FreeGroup.lift x
  induction g using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => exact ⟨0, 0, fun R _ e v c w M hv hc _ _ _ => by simpa [secondFoxExpression] using (y2_one hv hc).symm⟩
  | of i => exact ⟨Pi.single i 1, 0, fun R _ e v c w M hv hc _ _ h => by simp [π, secondFoxExpression, h, Pi.single_apply, apply_ite e]⟩
  | inv_of i ih =>
    obtain ⟨α, β, h⟩ := ih
    set s := π (.of i)
    refine ⟨0 + -(χ₂ s⁻¹ * χ₁ s⁻¹) • α, 0 + -(χ₂ s⁻¹ * χ₁ s⁻¹) • β + of fun i j => γ₂ s⁻¹ i * -χ₁ s⁻¹ * γ₁ s j, fun R _ e v c w M hv hc a b m => ?_⟩
    rw [map_inv, map_inv]
    refine Units.inv_eq_of_mul_eq_one_left ?_
    rw [h R e v c w M hv hc a b m, y2_mul hv hc, y2_add, inv_mul_cancel, ← y2_one hv hc]
    simp only [Function.comp_apply, ← a, ← b]
    congr 1
    simp [secondFoxExpression, s]
  | mul s t ih ih' =>
    obtain ⟨α, β, h⟩ := ih
    obtain ⟨α', β', h'⟩ := ih'
    refine ⟨α + (χ₂ (π s) * χ₁ (π s)) • α', β + (χ₂ (π s) * χ₁ (π s)) • β' + of fun i j => γ₂ (π s) i * χ₁ (π s) * γ₁ (π t) j, fun R _ e v c w M hv hc a b m => ?_⟩
    rw [map_mul, map_mul, Units.val_mul, h R e v c w M hv hc a b m, h' R e v c w M hv hc a b m, y2_mul hv hc, y2_add]
    simp only [Function.comp_apply, ← a, ← b]
    simp
section
variable {V A R I : Type} [Group V] [TopologicalSpace V] [CommRing A] [CommRing R] [TopologicalSpace R] [Fintype I]
def y2F (x : I → V) (χ ψ : V →* R) (e : A →+* R) (y : V) (α : I → A) (β : Matrix I I A) : Prop := ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ b : V → R, Continuous b →
  (∀ s t, b (s * t) = b s + ψ s * χ s * b t + v s * χ s * c t) → b y = secondFoxExpression e α β (b ∘ x) (v ∘ x) (c ∘ x)
open Classical in
def secondFoxRow (v c : I → A) (a b : I) (α : I → A) (β : Matrix I I A) : Option (I × I × I) → A :=
  ∑ i, α i • Pi.single (some (a, b, i)) 1 + (∑ i, ∑ j, β i j * v i * c j) • Pi.single none 1
open Classical in
omit [TopologicalSpace R] in
theorem y2_L {e : A →+* R} (Φ : (Option (I × I × I) → A) →ₛₗ[e] R) (v c : I → A) (a b : I) (α : I → A) (β : Matrix I I A) :
    Φ (secondFoxRow v c a b α β) = secondFoxExpression e α β (fun i => Φ (Pi.single (some (a, b, i)) 1)) (fun i => Φ (Pi.single none 1) * e (v i)) fun i => e (c i) := by
  simp only [secondFoxRow, secondFoxExpression, map_add, map_sum, map_smulₛₗ, smul_eq_mul, map_mul, Finset.sum_mul]
  simp only [mul_assoc, mul_comm, mul_left_comm]
end
theorem y2_core {V A I : Type} [Group V] [TopologicalSpace V] [CommRing A] [IsDomain A] [TopologicalSpace A] [IsTopologicalRing A] [Fintype I] (x : I → V) (χ₁ χ₂ : V →* A) (N : Set (V → V))
    (z₁ : I → ContinuousTwistedCocycles χ₁) (z₂ : I → ContinuousTwistedCocycles χ₂) (r₁ r₂ : A) (n₁ : r₁ ≠ 0) (n₂ : r₂ ≠ 0) (h₁ : ∀ c ∈ ContinuousTwistedCocycles χ₁, ∀ y, ∑ a, c (x a) * (z₁ a).1 y = r₁ * c y) (h₂ : ∀ c ∈ ContinuousTwistedCocycles χ₂, ∀ y, ∑ a, c (x a) * (z₂ a).1 y = r₂ * c y)
    (cχ : Continuous χ₁) (hN : ∀ k ∈ N, (∀ c ∈ ContinuousTwistedCocycles χ₁, c ∘ k ∈ ContinuousTwistedCocycles χ₁) ∧ ∀ c ∈ ContinuousTwistedCocycles χ₂, c ∘ k ∈ ContinuousTwistedCocycles χ₂) (α : V → I → A) (β : V → Matrix I I A) α₀ β₀ (hF : ∀ y, y2F x χ₁ χ₂ (.id A) y (α y) (β y))
    (h3 : ∀ v ∈ ContinuousTwistedCocycles χ₂, ∀ c ∈ ContinuousTwistedCocycles χ₁, ∀ w, secondFoxExpression (.id A) α₀ β₀ w (v ∘ x) (c ∘ x) = 0 → ∃ b : V → A, Continuous b ∧ (∀ s t, b (s * t) = b s + χ₂ s * χ₁ s * b t + v s * χ₁ s * c t) ∧ b ∘ x = w) (n : ¬ HasInvariantCupProductPrimitives χ₁ χ₂ N) :
    ∃ g ≠ 0, ∀ (R : Type) [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] (e : A →+* R) (χ ψ : V →* R), Continuous e → (∀ y, χ y = e (χ₁ y)) → (∀ y, ψ y = e (χ₂ y)) →
      (∀ y, y2F x χ ψ e y (α y) (β y)) → y2F x χ ψ e 1 α₀ β₀ → HasInvariantCupProductPrimitives χ ψ N → e g = 0 := by
  classical
  let L := fun a b => secondFoxRow ((z₂ a).1 ∘ x) ((z₁ b).1 ∘ x) a b
  let ε : Option (I × I × I) → A := Pi.single none 1
  let E : Set (Option (I × I × I) → A) := {r | (∃ a b, r = L a b α₀ β₀) ∨ ∃ y ∈ commutator V, (∃ a, r = ∑ b, (χ₁ (x b) - 1) • L a b (α y) (β y) - (r₁ * (z₂ a).1 y) • ε) ∨
    ∃ k ∈ N, ∃ a b, r = ∑ i, ∑ j, ((z₂ a).1 (k (x i)) * (z₁ b).1 (k (x j))) • L i j (α y) (β y) - (r₂ * r₁) • L a b (α (k y)) (β (k y))}
  have b₁ : ⇑χ₁ - 1 ∈ ContinuousTwistedCocycles χ₁ := Submodule.subset_span ⟨cχ.sub continuous_const, fun u v => by simp; ring⟩
  by_cases h : ∀ g : A, g • ε ∈ Submodule.span A E → g = 0
  · refine (n ?_).elim
    obtain ⟨Φ, Φ0, d0⟩ := y2_lin _ _ h
    replace Φ0 := fun r (m : r ∈ E) => Φ0 r (Submodule.subset_span m)
    choose B B1 B2 B3 using fun a b => h3 _ (Φ ε • z₂ a).2 _ (z₁ b).2 _ ((y2_L Φ _ _ a b α₀ β₀).symm.trans (Φ0 _ (.inl ⟨a, b, rfl⟩)))
    have B4 : ∀ a b y, Φ (L a b (α y) (β y)) = B a b y := fun a b y => by
      rw [hF y _ (Φ ε • z₂ a).2 _ (z₁ b).2 _ (B1 a b) (B2 a b), B3]
      exact y2_L Φ _ _ a b _ _
    let S : ContinuousTwistedCocycles χ₂ →ₗ[A] ContinuousTwistedCocycles χ₁ →ₗ[A] V → A := .mk₂ A (fun v c => ∑ a, ∑ b, (v.1 (x a) * c.1 (x b)) • B a b) (by simp [add_mul, add_smul, Finset.sum_add_distrib])
      (by simp [Finset.smul_sum, mul_smul]) (by simp [mul_add, add_smul, Finset.sum_add_distrib]) (by simp [Finset.smul_sum, smul_smul, mul_left_comm])
    have s : ∀ v c y, S v c y = ∑ a, ∑ b, v.1 (x a) * c.1 (x b) * B a b y := by simp [S]
    refine ⟨Φ ε * r₂ * r₁, S, mul_ne_zero (mul_ne_zero d0 n₂) n₁, fun v c => ⟨?_, fun s t => ?_, fun y m => ⟨fun e => ?_, fun k o v' c' e e' => ?_⟩⟩⟩
    · rw [funext (s v c)]
      fun_prop
    · rw [show Φ ε * r₂ * r₁ * v.1 s * χ₁ s * c.1 t = Φ ε * χ₁ s * (r₂ * v.1 s * (r₁ * c.1 t)) by ring, ← h₂ _ v.2, ← h₁ _ c.2, Finset.sum_mul_sum]
      simp only [*, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [show Φ ε * r₂ * r₁ * v.1 y = r₂ * v.1 y * (r₁ * Φ ε) by ring, ← h₂ _ v.2, s, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := Φ0 _ (.inr ⟨y, m, .inl ⟨a, rfl⟩⟩)
      simp only [map_sub, map_sum, map_smul, B4, smul_eq_mul] at this
      simp only [e, mul_assoc, ← Finset.mul_sum, Pi.sub_apply, Pi.one_apply]
      linear_combination v.1 (x a) * this
    · have := fun a b => Φ0 _ (.inr ⟨y, m, .inr ⟨k, o, a, b, rfl⟩⟩)
      simp only [map_sub, map_sum, map_smul, B4, smul_eq_mul, sub_eq_zero] at this
      refine mul_left_cancel₀ (mul_ne_zero n₂ n₁) ?_
      calc _ = ∑ i, ∑ j, r₂ * v.1 (k (x i)) * (r₁ * c.1 (k (x j))) * B i j y := by
            simp only [s, e, e', Finset.mul_sum, Function.comp_apply]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a, ∑ b, v.1 (x a) * c.1 (x b) * (r₂ * r₁ * B a b (k y)) := by
            simp only [← h₂ _ v.2, ← h₁ _ c.2, ← this, Finset.sum_mul_sum]
            simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
            exact Fintype.sum_equiv ⟨fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1), fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun q => by simp only [Equiv.coe_fn_mk]; ring
        _ = _ := by simp only [s, Finset.mul_sum, mul_left_comm]
  push Not at h
  obtain ⟨g, m, g0⟩ := h
  refine ⟨g, g0, fun R _ _ _ _ e χ ψ ce e₁ e₂ F F0 ⟨d, S, d0, hS⟩ => ?_⟩
  have t₁ : ∀ c ∈ ContinuousTwistedCocycles χ₁, e ∘ c ∈ ContinuousTwistedCocycles χ := fun c m => Submodule.subset_span ⟨ce.comp (continuous_and_cocycle_of_mem_Zc₂ m).1, fun u v => by simp [(continuous_and_cocycle_of_mem_Zc₂ m).2, e₁]⟩
  have t₂ : ∀ c ∈ ContinuousTwistedCocycles χ₂, e ∘ c ∈ ContinuousTwistedCocycles ψ := fun c m => Submodule.subset_span ⟨ce.comp (continuous_and_cocycle_of_mem_Zc₂ m).1, fun u v => by simp [(continuous_and_cocycle_of_mem_Zc₂ m).2, e₂]⟩
  let w₁ : I → ContinuousTwistedCocycles χ := fun a => ⟨_, t₁ _ (z₁ a).2⟩
  let w₂ : I → ContinuousTwistedCocycles ψ := fun a => ⟨_, t₂ _ (z₂ a).2⟩
  let u : Option (I × I × I) → R := fun q => q.elim d fun q => S (w₂ q.1) (w₁ q.2.1) (x q.2.2)
  let Φ : (Option (I × I × I) → A) →ₛₗ[e] R := ⟨⟨fun r => ∑ q, e (r q) * u q, by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_option]⟩, by simp [Finset.mul_sum, mul_assoc, -Fintype.sum_option]⟩
  have φ : ∀ q, Φ (Pi.single q 1) = u q := fun q => by simp [Φ, Pi.single_apply, apply_ite e, -Fintype.sum_option]
  have l : ∀ a b {y α β}, y2F x χ ψ e y α β → Φ (L a b α β) = S (w₂ a) (w₁ b) y := fun a b y α β f => by
    rw [f _ (d • w₂ a).2 _ (w₁ b).2 _ (hS _ _).1 (hS _ _).2.1]
    refine (y2_L Φ _ _ a b _ _).trans ?_
    simp only [φ]
    rfl
  have k₁ : ∀ c m, ∑ a, e (c (x a)) • w₁ a = e r₁ • ⟨_, t₁ c m⟩ := fun c m => Subtype.ext (funext fun y => by simpa [w₁] using congrArg e (h₁ c m y))
  have k₂ : ∀ c m, ∑ a, e (c (x a)) • w₂ a = e r₂ • ⟨_, t₂ c m⟩ := fun c m => Subtype.ext (funext fun y => by simpa [w₂] using congrArg e (h₂ c m y))
  have : Submodule.span A E ≤ LinearMap.ker Φ := Submodule.span_le.2 (by
    rintro _ (⟨a, b, rfl⟩ | ⟨y, m, ⟨a, rfl⟩ | ⟨k, o, a, b, rfl⟩⟩) <;> change Φ _ = 0
    · simpa [l a b F0, twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ (w₂ a).2).2] using (hS (w₂ a) (w₁ b)).2.1 1 1
    · have := congrArg (S (w₂ a) · y) (k₁ _ b₁)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [((hS _ _).2.2 y m).1 (funext fun y => by simp [e₁])] at this
      simp only [map_sub Φ, map_sum, map_smulₛₗ, l _ _ (F y), ε, φ, smul_eq_mul, map_mul]
      exact sub_eq_zero.2 (this.trans (by simp [u, w₂]; ring))
    · have := congrArg₂ (S · · y) (k₂ _ ((hN k o).2 _ (z₂ a).2)) (k₁ _ ((hN k o).1 _ (z₁ b).2))
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [((hS (w₂ a) (w₁ b)).2.2 y m).2 k o _ _ rfl rfl] at this
      simp only [map_sub Φ, map_sum, map_smulₛₗ, l _ _ (F _), smul_eq_mul, map_mul]
      rw [sub_eq_zero, Finset.sum_comm]
      simpa only [Finset.mul_sum, mul_assoc, mul_left_comm, Function.comp_apply] using this)
  have := this m
  rw [LinearMap.mem_ker, map_smulₛₗ, φ] at this
  exact (mul_eq_zero.1 this).resolve_right d0
end ProPGrothendieck.IR
