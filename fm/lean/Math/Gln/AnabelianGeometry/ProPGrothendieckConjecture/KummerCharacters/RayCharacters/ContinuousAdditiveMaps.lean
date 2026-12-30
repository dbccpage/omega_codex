import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open ProPGrothendieck.MeasureValuedCocycles Module Filter Topology
section
variable (K : Type) [NontriviallyNormedField K] {X : Type} [Group X] [TopologicalSpace X] [Pf X] (S : Set X)
def contAdditiveVanishingOn : Submodule K C(X, K) where
  carrier := {v | (∀ g h, v (g * h) = v g + v h) ∧ ∀ x ∈ S, v x = 0}
  add_mem' := fun {a b} ha hb => ⟨fun g h => by simp only [ContinuousMap.add_apply, ha.1, hb.1]; ring, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := fun c a ha => ⟨fun g h => by simp only [ContinuousMap.smul_apply, ha.1, smul_add], fun x hx => by simp [ha.2 x hx]⟩

omit [Pf X] in
theorem isClosed_contAdditiveVanishingOn : IsClosed (contAdditiveVanishingOn K S : Set C(X, K)) := by
  have : (contAdditiveVanishingOn K S : Set C(X, K)) = (⋂ g, ⋂ h, {v | v (g * h) = v g + v h}) ∩ ⋂ x ∈ S, {v | v x = 0} := by
    ext v; simp [contAdditiveVanishingOn]
  rw [this]
  refine (isClosed_iInter fun g => isClosed_iInter fun h => isClosed_eq ?_ ?_).inter (isClosed_biInter fun x _ => isClosed_eq ?_ continuous_const) <;> fun_prop

variable {S} (t : X →ₜ* X) (ht : ∀ x ∈ S, t x ∈ S)
def contAdditivePrecomp : contAdditiveVanishingOn K S →L[K] contAdditiveVanishingOn K S :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨v.1.comp ⟨t, t.continuous⟩, fun g h => by simp [v.2.1], fun x hx => v.2.2 _ (ht x hx)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun v => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => v.1.norm_coe_le_norm (t x)

theorem contAdditivePrecomp_apply (v : contAdditiveVanishingOn K S) (x : X) : (contAdditivePrecomp K t ht v).1 x = v.1 (t x) := rfl

theorem norm_contAdditivePrecomp_le (v : contAdditiveVanishingOn K S) : ‖contAdditivePrecomp K t ht v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => v.1.norm_coe_le_norm (t x)

theorem contAdditivePrecomp_iterate_apply (n : ℕ) (v : contAdditiveVanishingOn K S) (x : X) : ((contAdditivePrecomp K t ht)^[n] v).1 x = v.1 (t^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', contAdditivePrecomp_apply, ih, Function.iterate_succ_apply]

theorem exists_norm_contAdditivePrecomp_iterate_sub_le (p : ℕ) (hU : ∀ U : OpenNormalSubgroup X, ∃ k, ∀ x, ∃ y, t^[p ^ k] x * (y * x * y⁻¹)⁻¹ ∈ U) (v : contAdditiveVanishingOn K S) (ε : ℝ) (he : ε > 0) :
    ∃ k, ‖(contAdditivePrecomp K t ht)^[p ^ k] v - v‖ ≤ ε := by
  have h1 : v.1 1 = 0 := by simpa using v.2.1 1 1
  have hi : ∀ g, v.1 g⁻¹ = - v.1 g := fun g => by
    have := v.2.1 g⁻¹ g
    rw [inv_mul_cancel, h1] at this
    linear_combination -this
  obtain ⟨U, hU'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {x | ‖v.1 x‖ < ε})
    (isOpen_lt (by fun_prop) continuous_const) (by simpa [h1] using he)
  obtain ⟨k, hk⟩ := hU U
  refine ⟨k, (ContinuousMap.norm_le _ he.le).2 fun x => ?_⟩
  obtain ⟨y, hy⟩ := hk x
  have h2 : ‖v.1 (t^[p ^ k] x * (y * x * y⁻¹)⁻¹)‖ < ε := hU' hy
  rw [v.2.1, hi, v.2.1, v.2.1, hi] at h2
  have h3 : ((contAdditivePrecomp K t ht)^[p ^ k] v - v).1 x = v.1 (t^[p ^ k] x) + -(v.1 y + v.1 x + -v.1 y) := by
    rw [← contAdditivePrecomp_iterate_apply K t ht]
    simp [sub_eq_add_neg]
  rw [← h3] at h2
  exact h2.le

def contAdditiveEval {n : ℕ} (y : Fin n → X) : contAdditiveVanishingOn K S →L[K] (Fin n → K) :=
  ContinuousLinearMap.pi fun j => (ContinuousMap.evalCLM K (y j)).comp (contAdditiveVanishingOn K S).subtypeL
end

theorem aeval_eigenvalue_sub_eq_zero (K L : Type) [NontriviallyNormedField K] [CompleteSpace K] [NormedField L] [NormedAlgebra K L] {X : Type} [Group X] [TopologicalSpace X] [Pf X] {S : Set X}
    (P : contAdditiveVanishingOn K S →L[K] contAdditiveVanishingOn K S) (t : X → X) (e₀ : K) (hP : ∀ v x, (P v).1 x = v.1 (t x) - e₀ * v.1 x) (q : Polynomial K)
    (hq : ∀ W : Submodule K (contAdditiveVanishingOn K S), FiniteDimensional K W → (∀ v ∈ W, P v ∈ W) → ∀ v ∈ W, Polynomial.aeval P q v = 0)
    (e : L) (f : X → L) (hc : Continuous f) (ha : ∀ g h, f (g * h) = f g + f h) (M : Submodule K L) [FiniteDimensional K M] (hM : ∀ g, f g ∈ M)
    (h0 : f ≠ 0) (hS : ∀ x ∈ S, f x = 0) (he : ∀ x, f (t x) = e * f x) : Polynomial.aeval (e - algebraMap K L e₀) q = 0 := by
  let Ψ : Dual K M →ₗ[K] contAdditiveVanishingOn K S :=
    { toFun := fun l => ⟨⟨fun x => l ⟨f x, hM x⟩, l.continuous_of_finiteDimensional.comp (hc.subtype_mk _)⟩,
        fun g h => by
          show l _ = l _ + l _
          rw [← map_add]
          congr 1
          exact Subtype.ext (ha g h),
        fun x hx => by
          show l _ = 0
          rw [← map_zero l]
          congr 1
          exact Subtype.ext (hS x hx)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ : Dual K L →ₗ[K] contAdditiveVanishingOn K S := Ψ ∘ₗ M.subtype.dualMap
  have hΦ : ∀ l x, (Φ l).1 x = l (f x) := fun _ _ => rfl
  set a := e - algebraMap K L e₀
  have h1 : ∀ l, P (Φ l) = Φ (l ∘ₗ LinearMap.mulLeft K a) := fun l => by
    ext x
    rw [hP, hΦ, hΦ, hΦ, he]
    simp [a, sub_mul, ← Algebra.smul_def]
  have h2 : ∀ (n : ℕ) l x, ((P ^ n) (Φ l)).1 x = l (a ^ n * f x) := fun n => by
    induction n with
    | zero => intro l x; simp [hΦ]
    | succ n ih =>
      intro l x
      rw [pow_succ, mul_apply_eq_comp, h1, ih, pow_succ', mul_assoc]
      rfl
  have h3 : ∀ (r : Polynomial K) l x, (Polynomial.aeval P r (Φ l)).1 x = l (Polynomial.aeval a r * f x) := fun r l x => by
    induction r using Polynomial.induction_on' with
    | add r s hr hs => simp [hr, hs, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, ← h2]
      rfl
  have hf : FiniteDimensional K (LinearMap.range Φ) := Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ Ψ)
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (mul_eq_zero.1 ((forall_dual_apply_eq_zero_iff K _).1 fun l => ?_)).resolve_right hx
  rw [← h3, hq _ hf (by rintro _ ⟨l, rfl⟩; exact ⟨_, (h1 l).symm⟩) _ ⟨l, rfl⟩]
  rfl

theorem finite_eigenvalues_precomp (hA : LocallyFinitePartFiniteDim) (hB : FinitePointsBoundAlmostInvariant) (hC : IC) (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K] [ProperSpace K] [IsUltrametricDist K] [NormedAlgebra K ℂ_[p]]
    [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K ℂ_[p]] [FiniteDimensional ℚ_[p] K] (X : Type) [Group X] [TopologicalSpace X] [Pf X] (t : X →ₜ* X) (S : Set X)
    (ht : ∀ x ∈ S, t x ∈ S) (hU : ∀ U : OpenNormalSubgroup X, ∃ k, ∀ x, ∃ y, t^[p ^ k] x * (y * x * y⁻¹)⁻¹ ∈ U)
    (hF : {φ : X →ₜ* Multiplicative (ZMod p) | (∀ x, φ (t x) = φ x) ∧ ∀ x ∈ S, φ x = 1}.Finite) (E : Set ℂ_[p])
    (hE : E = {e | ∃ f : X → ℂ_[p], IsFiniteRankAdditiveMap ⊤ f ∧ f ≠ 0 ∧ (∀ x ∈ S, f x = 0) ∧ ∀ x, f (t x) = e * f x}) (e₀ : K) (h0 : algebraMap K ℂ_[p] e₀ ∉ E)
    (h1 : ‖algebraMap K ℂ_[p] e₀ - 1‖ < 1) : E.Finite := by
  have : CompleteSpace (contAdditiveVanishingOn K S) := (isClosed_contAdditiveVanishingOn K S).completeSpace_coe
  have hn : ∀ z : K, ‖algebraMap K ℂ_[p] z‖ = ‖z‖ := norm_algebraMap' _
  let P := contAdditivePrecomp K t ht - e₀ • (1 : contAdditiveVanishingOn K S →L[K] contAdditiveVanishingOn K S)
  have hP : ∀ v x, (P v).1 x = v.1 (t x) - e₀ * v.1 x := fun _ _ => rfl
  obtain ⟨n, y, hy⟩ := hB p X t S hF
  have hc : ∀ v : contAdditiveVanishingOn K S, Continuous fun x => algebraMap K ℂ_[p] (v.1 x) := fun v => (continuous_algebraMap K _).comp v.1.continuous
  obtain ⟨q, hq0, hq⟩ := hA K (contAdditiveVanishingOn K S) P n (contAdditiveEval K y) (fun v => by
      have hp : 0 ≤ max ‖P v‖ ‖contAdditiveEval K y v‖ := le_max_of_le_left (norm_nonneg _)
      refine (ContinuousMap.norm_le _ hp).2 fun x => ?_
      rw [← hn]
      refine hy _ _ _ hp h1 (hc v) (fun g h => by rw [v.2.1, map_add]) (fun x hx => by rw [v.2.2 x hx, map_zero]) (fun x => ?_) (fun j => ?_) x
      · rw [← map_mul, ← map_sub, hn, ← hP]
        exact le_max_of_le_left ((P v).1.norm_coe_le_norm x)
      · rw [hn]
        exact le_max_of_le_right (norm_le_pi_norm (contAdditiveEval K y v) j))
    ((injective_iff_map_eq_zero P).2 fun v hv => by
      by_contra hne
      refine h0 (hE ▸ ⟨fun x => algebraMap K ℂ_[p] (v.1 x), ⟨by simp, (hc v).continuousOn, fun g _ h _ => by simp only [v.2.1, map_add],
        LinearMap.range (IsScalarTower.toAlgHom ℚ_[p] K ℂ_[p]).toLinearMap, inferInstance, fun g _ => ⟨_, rfl⟩⟩, fun h => hne ?_,
        fun x hx => by simp only [v.2.2 x hx, map_zero], fun x => ?_⟩)
      · ext x
        simpa using congrFun h x
      · have := hP v x
        rw [hv] at this
        rw [← map_mul, ← sub_eq_zero.1 this.symm])
    (fun v => hC K (contAdditiveVanishingOn K S) (contAdditivePrecomp K t ht) p e₀ Fact.out (by
        rw [← hn, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
        exact Padic.norm_p_lt_one)
      (by rwa [← hn, map_sub, map_one]) (norm_contAdditivePrecomp_le K t ht) v (exists_norm_contAdditivePrecomp_iterate_sub_le K t ht p hU v))
  refine Set.Finite.subset ((q.rootSet_finite ℂ_[p]).preimage (f := fun e => e - algebraMap K ℂ_[p] e₀) (sub_left_injective.injOn)) ?_
  rw [hE]
  rintro e ⟨f, ⟨-, hc, ha, M, hM, hm⟩, hf, hS, he⟩
  have : FiniteDimensional K (Submodule.span K (M : Set ℂ_[p])) := by
    obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.1 hM
    rw [Submodule.span_span_of_tower]
    exact FiniteDimensional.span_finset K s
  exact Polynomial.mem_rootSet.2 ⟨hq0, aeval_eigenvalue_sub_eq_zero K ℂ_[p] P t e₀ hP q hq e f (by simpa [continuousOn_univ] using hc) (fun g h => ha g trivial h trivial)
    (Submodule.span K M) (fun g => Submodule.subset_span (hm g trivial)) hf hS he⟩

theorem IW_of_IA_IB_IC : LocallyFinitePartFiniteDim → FinitePointsBoundAlmostInvariant → IC → CompactModuleFiniteEigenvalues := by
  intro hA hB hC p _ X _ _ _ t S ht hU hF E hE ⟨e, h0, h1, h2⟩
  let K := IntermediateField.adjoin ℚ_[p] {e}
  have : FiniteDimensional ℚ_[p] K := IntermediateField.adjoin.finiteDimensional h2.isIntegral
  let : NormedAlgebra ℚ_[p] K := { norm_smul_le := fun r x => norm_smul_le r (x : ℂ_[p]) }
  let : NontriviallyNormedField K :=
    { non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[p])
        exact ⟨algebraMap _ K x, by rwa [norm_algebraMap']⟩ }
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  let : NormedAlgebra K ℂ_[p] := { norm_smul_le := fun r x => (norm_mul (r : ℂ_[p]) x).le }
  exact finite_eigenvalues_precomp hA hB hC p K X t S (fun x hx => ht ▸ ⟨x, hx, rfl⟩) hU hF E hE ⟨e, IntermediateField.mem_adjoin_simple_self _ e⟩ h0 h1
end ProPGrothendieck.KummerCharacters₂.E
