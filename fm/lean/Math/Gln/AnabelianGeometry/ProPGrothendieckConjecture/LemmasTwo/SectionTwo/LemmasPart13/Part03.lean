import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function IntermediateField ProPGrothendieck.CurveTowers
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {K Ω C F : Type} [Field K] [Field Ω] [Algebra K Ω] [Field C] [Field F] [Algebra C F] {ι : Ω →+* C} {u : F} {γ δ : RingAut F} {s t : Ω ≃ₐ[K] Ω}
theorem isLiftFixingParameter_mul (a : isLiftFixingParameter ι u γ s) (b : isLiftFixingParameter ι u δ t) : isLiftFixingParameter ι u (γ * δ) (s * t) := by
  obtain ⟨a0, g, a1, a2⟩ := a
  obtain ⟨b0, h, b1, b2⟩ := b
  exact ⟨(congrArg γ b0).trans a0, g * h, fun c => (congrArg γ (b1 c)).trans (a1 _), fun y => (a2 _).trans (congrArg g (b2 y))⟩
theorem isLiftFixingParameter_inv (a : isLiftFixingParameter ι u γ s) : isLiftFixingParameter ι u γ⁻¹ s⁻¹ := by
  obtain ⟨a0, g, a1, a2⟩ := a
  exact ⟨γ.symm_apply_eq.2 a0.symm, g⁻¹, fun c => γ.symm_apply_eq.2 ((a1 _).trans (congrArg _ (g.apply_symm_apply c))).symm, fun y => g.eq_symm_apply.2 ((a2 _).symm.trans (congrArg ι (s.apply_symm_apply y)))⟩
theorem isLiftFixingParameter_pow (a : isLiftFixingParameter ι u γ s) (n : ℕ) : isLiftFixingParameter ι u (γ ^ n) (s ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨rfl, 1, fun _ => rfl, fun _ => rfl⟩
  | succ n i => rw [pow_succ, pow_succ]; exact isLiftFixingParameter_mul i a
end
section
variable {D : Type} [Group D] [TopologicalSpace D] [Pf D] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 D) {φ : D →* ℂ_[p]} {g g' : D → ℂ_[p]}
theorem mem_of_isClosed_of_c_zero_c_one_mem (H : Subgroup D) (c : IsClosed (H : Set D)) (a : T.c 0 (ofAdd 1) ∈ H) (b : T.c 1 (ofAdd 1) ∈ H) (d : D) : d ∈ H := by
  refine c.closure_subset_iff.2 ((Subgroup.closure_le H).2 ?_) (T.dense d)
  rintro _ ((⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
  · exact i.elim0
  · exact i.elim0
  have o : T.c 0 (ofAdd 1) * (T.c 1 (ofAdd 1) * T.c 2 (ofAdd 1)) = 1 := by simpa [CuspidalExtension.rel, List.ofFn_succ] using T.one
  fin_cases i
  exacts [a, b, (H.mul_mem_cancel_left b).1 ((H.mul_mem_cancel_left a).1 (o ▸ H.one_mem))]
theorem cocycle_eq_zero_of_generators {w : D → ℂ_[p]} (c : Continuous w) (m : ∀ x y, w (x * y) = w x + φ x * w y) (a : w (T.c 0 (ofAdd 1)) = 0) (b : w (T.c 1 (ofAdd 1)) = 0) (d : D) : w d = 0 := by
  have z : w 1 = 0 := by simpa using m 1 1
  refine mem_of_isClosed_of_c_zero_c_one_mem T ⟨⟨⟨{y | w y = 0}, fun {x y} (s : w x = 0) (t : w y = 0) => show w _ = 0 by rw [m, s, t]; simp⟩, z⟩, fun {x} (s : w x = 0) => ?_⟩ (isClosed_eq c continuous_const) a b d
  have := m x⁻¹ x
  rw [inv_mul_cancel, z, s] at this
  simpa using this.symm
variable (c : Continuous φ) (c0 : φ (T.c 0 (ofAdd 1)) ≠ 1) (m : g ∈ ContinuousTwistedCocycles φ) {d₀ : D} (d1 : φ d₀ = 1) (d2 : g d₀ ≠ 0)
include c c0 m d1 d2
theorem crossedHom_proportional_on_ker (m' : g' ∈ ContinuousTwistedCocycles φ) : ∃ μ, ∀ d, φ d = 1 → g' d = μ * g d := by
  obtain ⟨g1, g2⟩ := continuous_and_cocycle_of_mem_Zc₂ m
  obtain ⟨h1, h2⟩ := continuous_and_cocycle_of_mem_Zc₂ m'
  have z := fun w => cocycle_eq_zero_of_generators T (φ := φ) (w := w)
  generalize T.c 0 (ofAdd 1) = a at *
  generalize T.c 1 (ofAdd 1) = b at *
  have a0 := sub_ne_zero.2 c0
  have x0 : (φ a - 1) * g b - g a * (φ b - 1) ≠ 0 := fun o => by
    have := z (fun d => (φ a - 1) * g d - g a * (φ d - 1)) (by fun_prop) (fun x y => by rw [g2, map_mul]; ring) (by ring) o d₀
    simp [d1, a0, d2] at this
  refine ⟨((φ a - 1) * g' b - g' a * (φ b - 1)) / ((φ a - 1) * g b - g a * (φ b - 1)), fun d o => ?_⟩
  have := z (fun d => ((φ a - 1) * g' b - g' a * (φ b - 1)) * ((φ a - 1) * g d - g a * (φ d - 1)) - ((φ a - 1) * g b - g a * (φ b - 1)) * ((φ a - 1) * g' d - g' a * (φ d - 1))) (by fun_prop)
    (fun x y => by rw [g2, h2, map_mul]; ring) (by ring) (by ring) d
  rw [div_mul_eq_mul_div, eq_div_iff x0]
  refine mul_left_cancel₀ a0 ?_
  simp only [o] at this
  linear_combination -this
omit c0 m d1 d2 in
theorem character_aut_eq_of_generators {α : MulAut D} (ca : Continuous α) (k : ∀ i, φ (α (T.c i (ofAdd 1))) = φ (T.c i (ofAdd 1))) (d : D) : φ (α d) = φ d :=
  mem_of_isClosed_of_c_zero_c_one_mem T ((φ.comp α.toMonoidHom).eqLocus φ) (isClosed_eq (c.comp ca) c) (k 0) (k 1) d
theorem exists_ne_zero_scale_on_ker_of_aut {α : MulAut D} (ca : Continuous α) (k : ∀ d, φ (α d) = φ d) : ∃ μ ≠ 0, ∀ d, φ d = 1 → g (α d) = μ * g d := by
  obtain ⟨μ, h⟩ := crossedHom_proportional_on_ker T c c0 m d1 d2 (g' := g ∘ α) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp ca, fun x y => by simp [(continuous_and_cocycle_of_mem_Zc₂ m).2, k]⟩)
  obtain ⟨d, rfl⟩ := α.surjective d₀
  exact ⟨μ, fun o => d2 ((h d (k d ▸ d1)).trans (by rw [o, zero_mul])), h⟩
end
section
variable {D F : Type} [Group D] [Field F] [Algebra (Qb p) F] {u : F} (r : Ge (Qb p)⟮u⟯ →* D) (φ : D →* ℂ_[p]) (g : D → ℂ_[p])
def scalesOnKernel (γ : RingAut F) (μ : ℂ_[p]) : Prop := ActsByRelation r γ fun d d' => φ d = 1 → g d' = μ * g d
def ringAutScalarCondition (γ : RingAut F) (μ : ℂ_[p]) : Prop := ActsByRelation r γ fun d d' => φ d' = φ d ∧ (φ d = 1 → g d' = μ * g d)
variable {r φ g} {γ δ : RingAut F} {x y : ℂ_[p]}
theorem scalesOnKernel_of_kabS (a : ringAutScalarCondition r φ g γ x) : scalesOnKernel r φ g γ x := fun s => (a s).imp fun _ o => ⟨o.1, o.2.2⟩
theorem scalesOnKernel_mul (a : scalesOnKernel r φ g γ x) (b : ringAutScalarCondition r φ g δ y) : scalesOnKernel r φ g (γ * δ) (x * y) := fun s => by
  obtain ⟨v, v1, v2, v3⟩ := b s
  obtain ⟨w, w1, w2⟩ := a v
  exact ⟨w, fun z => (w1 _).trans (congrArg γ (v1 z)), fun o => by rw [w2 (v2.trans o), v3 o, mul_assoc]⟩
theorem scalesOnKernel_pow (a : ringAutScalarCondition r φ g γ x) (n : ℕ) : scalesOnKernel r φ g (γ ^ n) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact fun s => ⟨s, fun _ => rfl, fun _ => (one_mul _).symm⟩
  | succ n i => rw [pow_succ, pow_succ]; exact scalesOnKernel_mul i a
theorem scalesOnKernel_unique {s} (d1 : φ (r s) = 1) (d2 : g (r s) ≠ 0) (a : scalesOnKernel r φ g γ x) (b : scalesOnKernel r φ g γ y) : x = y := by
  obtain ⟨v, v1, v2⟩ := a s
  obtain ⟨w, w1, w2⟩ := b s
  obtain rfl := k1_x v1 w1
  exact mul_right_cancel₀ d2 ((v2 d1).symm.trans (w2 d1))
end
variable {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι}
  {F : Type} [Field F] [Algebra (Qb p) F] {u : F} {r : Ge (Qb p)⟮u⟯ →* Y.D}
theorem exists_mulAut_isConj_cy_of_lift [IsAlgClosed Ω] (fd : IsTripodField Y u r) {γ s} (R : isLiftFixingParameter ι u γ s) : ∃ α : MulAut Y.D, Continuous α ∧ (∀ k, IsConj (Y.T.c k (ofAdd (cy p K Ω s : ℤ_[p]))) (α (Y.c k))) ∧ ActsByRelation r γ fun d d' => d' = α d := by
  obtain ⟨a, σ, b, c⟩ := R
  obtain ⟨κ, ⟨-, x⟩, kp, ch⟩ := fd.2.2.2 γ σ a b
  have : CharZero Ω := ι.charZero
  have e : κ.1.2.1 = cy p K Ω s := ch.trans (CurvesBelowTowersStatements.chi_eq p ι s.toRingEquiv σ c)
  refine ⟨κ.1.1, κ.2.1, fun k => ?_, fun t => (exists_galois_conj_adjoin γ σ b (by rintro _ rfl; exact a) t).imp fun v o => ⟨o, x t v o⟩⟩
  let A : AbsoluteGenusZero.Cusp₂ Y.T := ⟨fun t => Y.T.c k (ofAdd t), k, 1, by simp⟩
  obtain ⟨y, -, hy⟩ := kp.2 A
  have := κ.2.2.2 A 1
  rw [hy, mul_one, e] at this
  exact isConj_iff.2 ⟨y, this.symm⟩
theorem ei_pow_of_mem_characterStabilizer {O : Subgroup P} {ψ : O →* ℂ_[p]} {f e ν} (m : e ∈ characterStabilizer₅ X ψ) (a : IsEigenclass₂ X ψ f e ν) (k : ℕ) : IsEigenclass₂ X ψ f (e ^ k) (ν ^ k) := by
  induction k with
  | zero => exact fun x y c _ => by rw [show y = x from Subtype.ext (by simpa using (conj_relation_iff_eq_action X).1 c), pow_zero, one_mul]
  | succ k i =>
    intro x y c o
    obtain ⟨z, hz⟩ := k2_post m ⟨x, o⟩
    rw [i z y (by rw [conj_relation_iff_eq_action] at *; rw [c, hz, pow_succ, map_mul]; rfl) z.2, a x z hz o, pow_succ, mul_assoc]
end ProPGrothendieck.MotivicMarkedExtensions.G
