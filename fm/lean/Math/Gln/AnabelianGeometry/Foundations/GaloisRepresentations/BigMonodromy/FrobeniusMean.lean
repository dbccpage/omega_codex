import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.ComplexRoots
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LieTheory.LarsenAlternative.MatrixCoefficients
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Moments
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.FrobeniusMeanData
open ComplexPowerSumRoots
variable {E : Type} [Field E] {G : Type} [Group G]
structure FrobeniusMeanData₂ (E G : Type) [Field E] [Group G] where
  io : E →+* ℂ
  Al : Subalgebra E (G → E)
  N : Subgroup G
  F : G
  Fr : Set G
  av : ℕ → (G → ℂ) →ₗ[ℂ] ℂ
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def FrobeniusMeanData₂.Good (T : FrobeniusMeanData₂ E G) (Φ : G →* Matrix ι ι E) : Prop := (∀ a b, (fun g => Φ g a b) ∈ T.Al) ∧ ∀ g ∈ T.Fr, ComplexPowerSumRoots.HasUnitCircleRoots T.io (Φ g)
def SubgroupIntertwiners (N : Subgroup G) (Φ : G → Matrix ι ι E) (Ψ : G → Matrix κ κ E) : Submodule E (Matrix κ ι E) where
  carrier := {X | ∀ h ∈ N, Ψ h * X = X * Φ h}
  zero_mem' := by simp
  add_mem' := fun ha hb h hh => by rw [Matrix.mul_add, Matrix.add_mul, ha h hh, hb h hh]
  smul_mem' := fun c X ha h hh => by rw [Matrix.mul_smul, Matrix.smul_mul, ha h hh]
def FrobeniusMeanData₂.ch (T : FrobeniusMeanData₂ E G) (Φ : G →* Matrix ι ι E) : G → ℂ := fun g => T.io (Φ g).trace
def FrobeniusMeanData₂.MeanEqIntertwinerTrace (T : FrobeniusMeanData₂ E G) : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Φ : G →* Matrix ι ι E) (Ψ : G →* Matrix κ κ E),
  T.Good Φ → T.Good Ψ → ∃ A : Multiset E, A.card = Module.finrank E (SubgroupIntertwiners T.N Φ Ψ) ∧ (∀ a ∈ A, ‖T.io a‖ = 1) ∧
    (∀ μ, μ ∈ A ↔ ∃ X ∈ SubgroupIntertwiners T.N Φ Ψ, X ≠ 0 ∧ Ψ T.F * X = μ • (X * Φ T.F)) ∧
    Tendsto (fun n => T.av n (T.ch Ψ * star (T.ch Φ)) - psm (A.map T.io) n) atTop (𝓝 0)

theorem mul_mul_apply_mem_symmetricFunctionAlgebra (Al : Subalgebra E (G → E)) {Φ : G → Matrix ι ι E} (h : ∀ a b, (fun g => Φ g a b) ∈ Al) {μ ν : Type} (P : Matrix μ ι E) (Q : Matrix ι ν E) (a b) :
    (fun g => (P * Φ g * Q) a b) ∈ Al := by
  have : (fun g => (P * Φ g * Q) a b) = ∑ y, ∑ x, (P a x * Q y b) • fun g => Φ g x y := by
    ext g; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact sum_mem fun _ _ => sum_mem fun _ _ => Al.smul_mem (h _ _) _

theorem split (W : Submodule E (ι → E)) : ∃ (a b : ℕ) (P : Matrix ι (Fin a) E) (P' : Matrix (Fin a) ι E) (Q : Matrix ι (Fin b) E) (Q' : Matrix (Fin b) ι E),
    P' * P = 1 ∧ Q' * Q = 1 ∧ P * P' + Q * Q' = 1 ∧ (∀ v, v ∈ W ↔ Q' *ᵥ v = 0) ∧ ∀ x, P *ᵥ x ∈ W := by
  obtain ⟨W', hc⟩ := W.exists_isCompl
  let e := (Module.finBasis E W).equivFun
  let e' := (Module.finBasis E W').equivFun
  refine ⟨_, _, LinearMap.toMatrix' (W.subtype ∘ₗ e.symm.toLinearMap), LinearMap.toMatrix' (e.toLinearMap ∘ₗ W.projectionOnto W' hc),
    LinearMap.toMatrix' (W'.subtype ∘ₗ e'.symm.toLinearMap), LinearMap.toMatrix' (e'.toLinearMap ∘ₗ W'.projectionOnto W hc.symm), ?_, ?_, ?_, fun v => ?_, fun x => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1; exact LinearMap.ext fun x => by simp
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1; exact LinearMap.ext fun x => by simp
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_add, ← LinearMap.toMatrix'_id]; congr 1
    exact LinearMap.ext fun x => by simpa using Submodule.projection_add_projection_eq_self hc x
  · rw [LinearMap.toMatrix'_mulVec]; simp
  · rw [LinearMap.toMatrix'_mulVec]; simp

def cor (Φ : G →* Matrix ι ι E) (P : Matrix ι κ E) (P' : Matrix κ ι E) (h1 : P' * P = 1) (h2 : ∀ g g', P' * Φ g * (P * P') * Φ g' * P = P' * Φ g * Φ g' * P) : G →* Matrix κ κ E where
  toFun g := P' * Φ g * P
  map_one' := by simp [h1]
  map_mul' g g' := by rw [map_mul, ← Matrix.mul_assoc, ← h2]; simp only [Matrix.mul_assoc]

theorem compl [IsAlgClosed E] (T : FrobeniusMeanData₂ E G) (hM : T.MeanEqIntertwinerTrace) (Φ : G →* Matrix ι ι E) (hΦ : T.Good Φ) (W : Submodule E (ι → E)) (hW : ∀ g, ∀ v ∈ W, Φ g *ᵥ v ∈ W) :
    ∃ W', IsCompl W W' ∧ ∀ g ∈ T.N, ∀ v ∈ W', Φ g *ᵥ v ∈ W' := by
  obtain ⟨a, b, P, P', Q, Q', h1, h2, h3, h4, h5⟩ := split W
  have h0 : ∀ g, Q' * Φ g * P = 0 := fun g => by
    apply Matrix.mulVec_injective; ext1 x
    rw [← mulVec_mulVec, ← mulVec_mulVec, (h4 _).1 (hW g _ (h5 x))]; simp
  have hP : ∀ g, Φ g * P = P * (P' * Φ g * P) := fun g => by
    conv_lhs => rw [← Matrix.one_mul (Φ g * P), ← h3, Matrix.add_mul, Matrix.mul_assoc Q, ← Matrix.mul_assoc Q', h0]
    simp [Matrix.mul_assoc]
  have hQ : ∀ g, Q' * Φ g = Q' * Φ g * (Q * Q') := fun g => by
    conv_lhs => rw [← Matrix.mul_one (Q' * Φ g), ← h3, Matrix.mul_add, ← Matrix.mul_assoc _ P, h0]
    simp
  let Φ₁ := cor Φ P P' h1 fun g g' => by
    conv_rhs => rw [Matrix.mul_assoc, hP]
    simp only [Matrix.mul_assoc]
  let Φ₂ := cor Φ Q Q' h2 fun g g' => by rw [← hQ]
  have ht : ∀ g, (Φ g).trace = (Φ₁ g).trace + (Φ₂ g).trace := fun g => by
    show _ = (P' * Φ g * P).trace + (Q' * Φ g * Q).trace
    rw [trace_mul_cycle, trace_mul_cycle Q', ← trace_add, ← Matrix.add_mul, h3, Matrix.one_mul]
  have g1 : T.Good Φ₁ := ⟨mul_mul_apply_mem_symmetricFunctionAlgebra _ hΦ.1 _ _, fun g hg => (unitEigenvalues_of_trace_eq_add Φ Φ₁ Φ₂ ht (hΦ.2 g hg)).1⟩
  have g2 : T.Good Φ₂ := ⟨mul_mul_apply_mem_symmetricFunctionAlgebra _ hΦ.1 _ _, fun g hg => (unitEigenvalues_of_trace_eq_add Φ Φ₁ Φ₂ ht (hΦ.2 g hg)).2⟩
  obtain ⟨A, a1, a2, -, a3⟩ := hM _ _ Φ Φ₁ hΦ g1
  obtain ⟨B, b1, b2, -, b3⟩ := hM _ _ Φ₁ Φ₁ g1 g1
  obtain ⟨C, c1, c2, -, c3⟩ := hM _ _ Φ₂ Φ₁ g2 g1
  have hc : T.ch Φ = T.ch Φ₁ + T.ch Φ₂ := by ext g; simp [FrobeniusMeanData₂.ch, ht]
  have e := eq_of (A.map T.io) ((B + C).map T.io) (by simpa using fun a ha => (a2 a ha).ge)
    (by simpa [or_imp, forall_and] using ⟨fun a ha => (b2 a ha).ge, fun a ha => (c2 a ha).ge⟩) (by
      have := (b3.add c3).sub a3
      rw [add_zero, sub_zero] at this
      refine this.congr fun n => ?_
      simp only [hc, star_add, mul_add, map_add, psm, Multiset.map_add, Multiset.sum_add]; ring)
  have e' := congrArg Multiset.card e
  rw [Multiset.card_map, Multiset.card_map, Multiset.card_add, a1, b1, c1] at e'
  let r : SubgroupIntertwiners T.N Φ Φ₁ →ₗ[E] SubgroupIntertwiners T.N Φ₁ Φ₁ :=
    { toFun := fun X => ⟨X.1 * P, fun h hh => by rw [← Matrix.mul_assoc, X.2 h hh, Matrix.mul_assoc, hP, ← Matrix.mul_assoc]; rfl⟩
      map_add' := fun X Y => Subtype.ext (Matrix.add_mul _ _ _)
      map_smul' := fun c X => Subtype.ext (Matrix.smul_mul _ _ _) }
  have hk : ∀ X : LinearMap.ker r, X.1.1 = X.1.1 * (Q * Q') := fun X => by
    conv_lhs => rw [← Matrix.mul_one X.1.1, ← h3, Matrix.mul_add, ← Matrix.mul_assoc, show X.1.1 * P = 0 from congrArg Subtype.val X.2]
    simp
  let s : LinearMap.ker r →ₗ[E] SubgroupIntertwiners T.N Φ₂ Φ₁ :=
    { toFun := fun X => ⟨X.1.1 * Q, fun h hh => by
        rw [← Matrix.mul_assoc, X.1.2 h hh]
        conv_lhs => rw [hk X]
        show _ = _ * (Q' * Φ h * Q)
        simp only [Matrix.mul_assoc]⟩
      map_add' := fun X Y => Subtype.ext (Matrix.add_mul _ _ _)
      map_smul' := fun c X => Subtype.ext (Matrix.smul_mul _ _ _) }
  have l1 := LinearMap.finrank_le_finrank_of_injective (f := s) ((injective_iff_map_eq_zero s).2 fun X hX => Subtype.ext (Subtype.ext (by
    rw [hk X, ← Matrix.mul_assoc, show X.1.1 * Q = 0 from congrArg Subtype.val hX]; simp)))
  have l2 := r.finrank_range_add_finrank_ker
  have l3 : LinearMap.range r = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  obtain ⟨X, hX⟩ := LinearMap.range_eq_top.1 l3 ⟨1, fun h _ => by simp⟩
  have hX' : X.1 * P = 1 := congrArg Subtype.val hX
  refine ⟨LinearMap.ker X.1.mulVecLin, ⟨Submodule.disjoint_def.2 fun v hv hv' => ?_, codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩, fun g hg v hv => ?_⟩
  · have e1 : v = P *ᵥ (P' *ᵥ v) := by
      conv_lhs => rw [← one_mulVec v, ← h3, add_mulVec, ← mulVec_mulVec _ Q, (h4 v).1 hv]
      simp
    have e2 : X.1 *ᵥ v = 0 := hv'
    rw [e1, mulVec_mulVec, hX', one_mulVec] at e2
    rw [e1, e2, mulVec_zero]
  · rw [← add_sub_cancel (P *ᵥ (X.1 *ᵥ v)) v]
    refine Submodule.add_mem_sup (h5 _) ?_
    show X.1 *ᵥ _ = 0
    rw [mulVec_sub, mulVec_mulVec _ _ P, hX', one_mulVec, sub_self]
  · show X.1 *ᵥ _ = 0
    rw [mulVec_mulVec, ← X.2 g hg, ← mulVec_mulVec, show X.1 *ᵥ v = 0 from hv, mulVec_zero]

theorem isSemisimpleRing_adjoin_of_invariant_compl (S : Set (Matrix ι ι E)) (h : ∀ W : Submodule E (ι → E), (∀ g ∈ S, ∀ v ∈ W, g *ᵥ v ∈ W) → ∃ W', IsCompl W W' ∧ ∀ g ∈ S, ∀ v ∈ W', g *ᵥ v ∈ W') :
    IsSemisimpleRing (Algebra.adjoin E S) := by
  let B := Algebra.adjoin E S
  have hsm : ∀ (b : B) (v : ι → E), b • v = b.1 *ᵥ v := fun _ _ => rfl
  have : IsSemisimpleModule B (ι → E) := by
    rw [isSemisimpleModule_iff]
    refine ⟨fun W => ?_⟩
    obtain ⟨W', hc, hW'⟩ := h (W.restrictScalars E) fun g hg v hv => W.smul_mem (⟨g, Algebra.subset_adjoin hg⟩ : B) hv
    let W'' : Submodule B (ι → E) :=
      { toAddSubmonoid := W'.toAddSubmonoid
        smul_mem' := fun ⟨b, hb⟩ v => by
          simp only [hsm]
          revert v
          induction hb using Algebra.adjoin_induction with
          | mem x hx => exact fun v hv => hW' x hx v hv
          | algebraMap r => intro v hv; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W'.smul_mem r hv
          | add x y _ _ hx hy => intro v hv; rw [add_mulVec]; exact W'.add_mem (hx v hv) (hy v hv)
          | mul x y _ _ hx hy => intro v hv; rw [← mulVec_mulVec]; exact hx _ (hy v hv) }
    exact ⟨W'', (Submodule.isCompl_restrictScalars_iff E).1 hc⟩
  have : IsArtinianRing B := IsArtinianRing.of_finite E B
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  have := Module.mem_annihilator.1 (IsSemisimpleModule.jacobson_le_annihilator B (ι → E) hx)
  exact Subtype.ext (Matrix.mulVec_injective (funext fun v => (this v).trans (zero_mulVec v).symm))

theorem ss [IsAlgClosed E] [CharZero E] (hS : CompactMatrixGroups.SemisimpleOfExactInvariants) (T : FrobeniusMeanData₂ E G) [T.N.Normal] (hM : T.MeanEqIntertwinerTrace) (Φ : G →* Matrix ι ι E) (hΦ : T.Good Φ) :
    IsSemisimpleRing (Algebra.adjoin E (Φ '' T.N)) := by
  refine isSemisimpleRing_adjoin_of_invariant_compl _ fun W hW => ?_
  obtain ⟨W', h1, h2⟩ := hS E G T.N (ι → E) ((Matrix.toLinAlgEquiv' (n := ι) (R := E)).toMonoidHom.comp Φ) (compl T hM Φ hΦ) W
    fun g hg => hW _ ⟨g, hg, rfl⟩
  exact ⟨W', h1, Set.forall_mem_image.2 h2⟩

theorem tr_wd {n k : ℕ} {d : Fin n → ℕ} (Φ : (o : Fin n) → G →* Matrix (Fin (d o)) (Fin (d o)) E) (w : Fin k → Fin n) (g : G) :
    (LarsenMatrixCoefficients.wd Φ w g).trace = ∏ s, (Φ (w s) g).trace := by
  simp only [trace, diag, Finset.prod_univ_sum]; rfl
theorem good_wd [IsAlgClosed E] (T : FrobeniusMeanData₂ E G) {n k : ℕ} {d : Fin n → ℕ} (Φ : (o : Fin n) → G →* Matrix (Fin (d o)) (Fin (d o)) E) (h : ∀ o, T.Good (Φ o)) (w : Fin k → Fin n) :
    T.Good (LarsenMatrixCoefficients.wd Φ w) := by
  refine ⟨fun u v => ?_, fun g hg => unitEigenvalues_of_trace_pow_bounded _ (∏ s, (Fintype.card (Fin (d (w s))) : ℝ)) fun m hm => ?_⟩
  · have : (fun g => LarsenMatrixCoefficients.wd Φ w g u v) = ∏ s, fun g => Φ (w s) g (u s) (v s) := by ext g; rw [Finset.prod_apply]; rfl
    rw [this]; exact prod_mem fun s _ => (h _).1 _ _
  · simp only [tr_wd, map_prod, norm_prod]
    exact ⟨Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => by rw [map_pow]; exact norm_trace_pow_le_card ((h _).2 g hg) hm,
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => by rw [map_pow]; exact norm_trace_pow_le_card (unitEigenvalues_inv _ ((h _).2 g hg)) hm⟩
theorem dim_of (T : FrobeniusMeanData₂ E G) (hM : T.MeanEqIntertwinerTrace) (Φ : G →* Matrix ι ι E) (hΦ : T.Good Φ) (c m : ℕ) (hc : 1 ≤ c)
    (h : Tendsto (fun n => T.av (c * n) (T.ch Φ * star (T.ch Φ))) atTop (𝓝 m)) : Module.finrank E (SubgroupIntertwiners T.N Φ Φ) = m := by
  obtain ⟨A, a1, a2, -, a3⟩ := hM _ _ Φ Φ hΦ hΦ
  have e := eq_of ((A.map T.io).map (· ^ c)) (Multiset.replicate m 1) (by simpa using fun a ha => by simp [a2 a ha])
    (fun a ha => by simp [Multiset.eq_of_mem_replicate ha]) (by
      have := (h.sub (a3.comp (tendsto_id.const_mul_atTop' hc))).sub_const (m : ℂ)
      rw [sub_zero, sub_self] at this
      refine this.congr fun n => ?_
      simp [psm, pow_mul])
  simpa [a1] using congrArg Multiset.card e
end PadicSections.G.FunctionFieldLanglands.FrobeniusMeanData
