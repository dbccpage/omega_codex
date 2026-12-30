import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Rational

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Conjugates
open MvPolynomial Filter Topology Matrix MumfordTateTateForms.LG Family

section closure
variable {κ κ' K A : Type} [Field K] [CommRing A] [Algebra K A] {S T : Set (κ → K)} {V : κ → A}

def InClosure (S : Set (κ → K)) (V : κ → A) : Prop :=
  ∀ P : MvPolynomial κ K, (∀ v ∈ S, eval v P = 0) → aeval V P = 0

theorem InClosure.aeval_eq (h : InClosure S V) (P Q : MvPolynomial κ K)
    (e : ∀ v ∈ S, eval v P = eval v Q) : aeval V P = aeval V Q := by
  simpa only [map_sub, sub_eq_zero] using h (P - Q) (by simpa only [map_sub, sub_eq_zero])

theorem InClosure.image (h : InClosure S V) (Q : κ' → MvPolynomial κ K) {T : Set (κ' → K)}
    (hT : ∀ v ∈ S, (fun j => eval v (Q j)) ∈ T) : InClosure T fun j => aeval V (Q j) := fun P hP => by
  rw [← aeval_bind₁]
  exact h _ fun v hv => (aeval_bind₁ v Q P).trans (hP _ (hT v hv))

theorem InClosure.conjugate (h : InClosure S V) (σ : K ≃+* K) (f : A →+* A)
    (hf : ∀ c, f (algebraMap K A c) = algebraMap K A (σ c)) (hT : ∀ v ∈ S, (fun i => σ (v i)) ∈ T) :
    InClosure T fun i => f (V i) := fun P hP => by
  have e : aeval (fun i => f (V i)) P = f (aeval V (P.map (σ.symm : K →+* K))) ∧
      ∀ v : κ → K, eval (fun i => σ (v i)) P = σ (eval v (P.map (σ.symm : K →+* K))) := by
    clear hP
    induction P using MvPolynomial.induction_on <;> simp [-eval_map, *]
  rw [e.1, h _ fun v hv => σ.map_eq_zero_iff.1 (e.2 v ▸ hP _ (hT v hv)), map_zero]

theorem InClosure.divide (h : InClosure S V) (D : MvPolynomial κ K) {w : A} (hw : aeval V D * w = 1)
    (hT : ∀ v ∈ S, eval v D ≠ 0 → (fun i => v i / eval v D) ∈ T) :
    InClosure T fun i => V i * w := fun P hP => by
  obtain ⟨N, Q, hV, hv⟩ : ∃ (N : ℕ) (Q : MvPolynomial κ K),
      aeval V Q = aeval V D ^ N * aeval (fun i => V i * w) P ∧
        ∀ v, eval v D ≠ 0 → eval v Q = eval v D ^ N * eval (fun i => v i / eval v D) P := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨0, C c, by simp⟩
    | add P P' hP hP' =>
      obtain ⟨N, Q, hV, hv⟩ := hP
      obtain ⟨N', Q', hV', hv'⟩ := hP'
      refine ⟨N + N', Q * D ^ N' + Q' * D ^ N, ?_, fun v h0 => ?_⟩
      · simp only [map_add, map_mul, map_pow, hV, hV']
        ring
      · simp only [map_add, map_mul, map_pow, hv v h0, hv' v h0]
        ring
    | mul_X P i hP =>
      obtain ⟨N, Q, hV, hv⟩ := hP
      refine ⟨N + 1, Q * X i, ?_, fun v h0 => ?_⟩
      · simp only [map_mul, aeval_X, hV]
        linear_combination -(aeval V D ^ N * aeval (fun i => V i * w) P * V i) * hw
      · simp only [map_mul, eval_X, hv v h0, pow_succ]
        field_simp
  have hu : IsUnit (aeval V D) := .of_mul_eq_one _ hw
  rw [← (hu.pow N).mul_right_eq_zero, ← hV, ← hu.mul_right_eq_zero, ← map_mul]
  refine h _ fun v hS => ?_
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun h0 => by rw [hv v h0, hP _ (hT v hS h0), mul_zero]

end closure

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ ≃+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y y' : Fin n → ℂ} {Z : LevelRing.Lin n g}

def torsionVector (N : ℕ) (m : Fin (g + g) → ℤ) : Fin (g + g) → ℂ := MumfordTateTateForms.rc fun i => 8 * m i / N

@[simp] theorem torsionVector_zero (N : ℕ) : torsionVector (g := g) N 0 = 0 := by
  ext
  simp [torsionVector, MumfordTateTateForms.rc]

theorem mulVec_torsionVector (φ : Mx g ℤ) (N : ℕ) (m : Fin (g + g) → ℤ) :
    φ.map (Int.cast : ℤ → ℂ) *ᵥ torsionVector N m = torsionVector N (φ *ᵥ m) := by
  ext
  simp [torsionVector, MumfordTateTateForms.rc, mulVec, dotProduct, Finset.mul_sum, Finset.sum_div, mul_div_assoc,
    mul_left_comm]

variable (p) in
theorem exists_tendsto_torsionVector (x : Fin (g + g) → ℝ) : ∃ m : ℕ → Fin (g + g) → ℤ,
    Tendsto (fun a => torsionVector (p ^ a) (m a)) atTop (𝓝 (MumfordTateTateForms.rc x)) := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨fun a i => ⌊x i * p ^ a / 8⌋, tendsto_pi_nhds.2 fun i => Tendsto.ofReal ?_⟩
  convert ((tendsto_bdd_div_atTop_nhds_zero (f := fun a : ℕ => Int.fract (x i * p ^ a / 8))
    (.of_forall fun _ => Int.fract_nonneg _) (.of_forall fun _ => (Int.fract_lt_one _).le)
    (tendsto_pow_atTop_atTop_of_one_lt hp)).const_mul 8).const_sub (x i) using 2
  · simp only [Int.fract, Nat.cast_pow]
    field_simp
    ring
  · simp

theorem inClosure_torsion {F U} (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z)
    (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U) :
    InClosure {v | ∃ a m, form Φ r y none (Φ.P y *ᵥ torsionVector (p ^ a) m) ≠ 0 ∧
      v = fun i => ι (ratio Φ r y i (Φ.P y *ᵥ torsionVector (p ^ a) m))} U := fun P hP => by
  obtain ⟨P, rfl⟩ := map_surjective (ι : ℂ →+* ℂ_[p]) ι.surjective P
  refine ((G.hasExpansion_eval (M.hasExpansion_ratio G) P).unique (G.hasExpansion_const 0)
    (G.eventually_form_ne_zero.mono fun u hu => ?_)).trans (by simp)
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨x, rfl⟩ := Rational.exists_mulVec_eq hΦ G.integral.mem u
  obtain ⟨m, hm⟩ := exists_tendsto_torsionVector p x
  replace hm := (((continuous_const (y := Φ.P y)).matrix_mulVec continuous_id).tendsto _).comp hm
  have hf := (G.analyticAt_form none _).continuousAt.tendsto.comp hm
  refine tendsto_nhds_unique_of_eventuallyEq ((P.continuous_eval.tendsto _).comp (tendsto_pi_nhds.2
    fun i => ((G.analyticAt_theta i _).continuousAt.tendsto.comp hm).div hf hu)) tendsto_const_nhds
    ((hf.eventually_ne hu).mono fun a ha => ι.map_eq_zero_iff.1 ?_)
  exact (map_eval (ι : ℂ →+* ℂ_[p]) _ P).trans (hP _ ⟨a, m a, ha, rfl⟩)

theorem exists_conjugate_torsion {τ : ℂ ≃+* ℂ} {γ : Mx g ℤ_[p]} (hZ : LevelRing.Std Φ Z 0) (hy : y ∈ Φ.T)
    (hy' : y' ∈ Φ.T) (hγ : IsTateMatrix τ (Z y) (Z y') γ) (a : ℕ) (m m' : Fin (g + g) → ℤ)
    (h : (fun i => (m' i : ZMod (p ^ a))) =
      γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (p ^ a))) :
    ∃ c, ∀ i, τ (Φ.θ i y (Φ.P y *ᵥ torsionVector (p ^ a) m)) =
      c * Φ.θ i y' (Φ.P y' *ᵥ torsionVector (p ^ a) m') := by
  obtain ⟨β, hβ⟩ := Rational.exists_theta_eq_coord hZ
  obtain ⟨c, hc⟩ := hγ a m m' h
  obtain ⟨ν, -, e⟩ := hβ y hy fun i => 8 * m i / (p ^ a : ℕ)
  obtain ⟨ν', hν', e'⟩ := hβ y' hy' fun i => 8 * m' i / (p ^ a : ℕ)
  refine ⟨τ ν * c / ν', fun i => ?_⟩
  rw [torsionVector, torsionVector, e, e', map_mul, ← mul_assoc, div_mul_cancel₀ _ hν', mul_assoc]
  exact congrArg _ (congrFun hc (β i))

end MainClauses.AnabelianReciprocity.ProP.Comparison.Conjugates
