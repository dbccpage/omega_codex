import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.RationalPointsOfLattice
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.UnitDescent
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TestFunctionPair
noncomputable section
open Classical Matrix Polynomial Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {Om : Type} [Field Om] {γ : GL (Fin k) K} {δ c : G X k}

theorem exists_ellipticElementLatticeData (ka : Type) [Field ka] [Finite ka] [Algebra ka K] (hF : B.IsFunField ka K) (hk : 1 ≤ k) (hγ : Irreducible γ.val.charpoly) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra ka E) (_ : IsScalarTower ka K E) (_ : FiniteDimensional K E)
      (ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K) (e : Eˣ), Algebra.adjoin K {e.1} = ⊤ ∧
      ∀ x : P ka K, ∃ g₀ v₀, EllipticElementLatticeData x γ ρ e (integralClosure x.1 E).toSubring g₀ v₀ := by
  have : Fact (Irreducible γ.val.charpoly) := ⟨hγ⟩
  obtain ⟨E, _, _, _, _, _, ρ, e, he, ha⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra ka E) (_ : IsScalarTower ka K E)
      (_ : FiniteDimensional K E) (ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K) (e : E), ρ e = γ.val ∧ Algebra.adjoin K {e} = ⊤ :=
    ⟨AdjoinRoot γ.val.charpoly, inferInstance, inferInstance, inferInstance, inferInstance, (AdjoinRoot.powerBasis hγ.ne_zero).finite,
      Ideal.Quotient.liftₐ _ (aeval γ.val) fun a h => by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 h
        rw [map_mul, aeval_self_charpoly, zero_mul], AdjoinRoot.root _, aeval_X _, AdjoinRoot.adjoinRoot_eq_top⟩
  let i₀ : Fin k := ⟨0, hk⟩
  have : Nonempty (Fin k) := ⟨i₀⟩
  have e0 : e ≠ 0 := fun h => γ.ne_zero (by rw [← he, h, map_zero])
  obtain ⟨Q, hQ⟩ := (isUnit_cyclic_matrix_of_irreducible_charpoly _ hγ i₀).exists_right_inv
  refine ⟨E, _, _, _, ‹_›, ‹_›, ρ, .mk0 e e0, ha, fun x => ?_⟩
  have := finite_integralClosure_place₂ E hF x
  let ε : E →ₗ[K] Fin k → K := (Matrix.mulVecBilin K K).flip (Pi.single i₀ 1) ∘ₗ ρ.toLinearMap
  have hε : Surjective ε := fun v => ⟨∑ j : Fin k, (Q *ᵥ v) j • e ^ j.1, by
    conv_rhs => rw [← one_mulVec v, ← hQ, ← mulVec_mulVec]
    simp only [map_sum, map_smul]
    ext i
    simp [ε, he, mulVec, dotProduct, mul_comm]⟩
  have hin : Injective ε := (injective_iff_map_eq_zero _).2 fun y hy => by_contra fun h => by
    have : ρ y⁻¹ *ᵥ (ρ y *ᵥ Pi.single i₀ 1) = ρ y⁻¹ *ᵥ 0 := congrArg _ hy
    rw [mulVec_mulVec, ← map_mul, inv_mul_cancel₀ h, map_one] at this
    simpa using congrFun this i₀
  let L := LinearMap.range (ε.restrictScalars x.1 ∘ₗ (integralClosure x.1 E).val.toLinearMap)
  obtain ⟨g₀, hg⟩ := exists_eq_columnLattice_of_fg_of_span_eq_top hF L (Module.Finite.iff_fg.1 inferInstance) (eq_top_iff.2 fun v _ => by
    obtain ⟨y, rfl⟩ := hε v
    obtain ⟨m, hm⟩ := (IsIntegral.of_finite K y).exists_multiple_integral_of_isLocalization (nonZeroDivisors x.1)
    refine (Submodule.smul_mem_iff _ (fun h => nonZeroDivisors.ne_zero m.2 (Subtype.ext h) : m.1.1 ≠ 0)).1 ?_
    rw [← map_smul]
    exact Submodule.subset_span ⟨⟨_, hm⟩, rfl⟩)
  refine ⟨g₀, Pi.single i₀ 1, he, fun y hy => ⟨∑ j : Fin k, (Q * y) j i₀ • e ^ j.1, ?_⟩, hε, fun y => ?_⟩
  · simp only [map_sum, map_smul, map_pow, he]; exact (eq_sum_smul_pow_of_commute_cyclic _ _ _ _ hQ hy).symm
  · rw [← hg]
    exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨z, h⟩ => (hin h : z.1 = y) ▸ z.2⟩

variable {E : Type} [Field E] [Algebra K E] {ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K} {e : Eˣ}

theorem mem_iff_conj_mem_integralMatricesOverPlace {R g₀ v₀} (D : EllipticElementLatticeData x γ ρ e R g₀ v₀) (hV : liesOverPlace₄ X x V) (y : E) :
    y ∈ R ↔ (io X g₀)⁻¹.val * MatrixBaseChangeHom X (ρ y) * (io X g₀).val ∈ IntegralMatricesOverPlace X x k := by
  by_cases h : y = 0
  · simp [h]
  refine (D.int (.mk0 y h)).trans ⟨fun a W hW => ?_, fun a => (isIntegralAtPlace_io_iff hV).1 ?_⟩
  · have := (isIntegralAtPlace_io_iff hW).2 a
    rwa [map_mul, map_mul, map_inv] at this
  · rw [map_mul, map_mul, map_inv]; exact a V hV

variable [Algebra ka E] [IsScalarTower ka K E]

theorem commutant_eq_range_tensorProduct (hT : MatrixToTensorAlgebra) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hP : IsEllipticNormPair X γ δ) (he : ρ e = γ.val) (ha : Algebra.adjoin K {e.1} = ⊤) :
    ∃ (s : X.kb ≃ₐ[ka] X.kb) (μ : X.kb ⊗[ka] E →+* Matrix (Fin k) (Fin k) X.L), Subgroup.zpowers s = ⊤ ∧ Injective μ ∧
      (∀ a y, μ (a ⊗ₜ y) = a • MatrixBaseChangeHom X (ρ y)) ∧ (∀ u, μ (tt s u) = MatrixTwistHom X (μ u)) ∧
      (∀ g : G X k, Commute (io X γ) g ↔ ∃ u, μ u = g.val) ∧
      ∀ u (g : G X k), μ u = g.val → μ (nm (tt s) (Module.finrank ka X.kb) u) = (TwistedNorm₃ X g).val := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨s, δ₀, Ψ, σ, h1, h2, -, -, -, h3, h4⟩ := hT ka K X ℚ k hX hk γ δ hP E e (ρ.toRingHom.injective (by
    show ρ _ = ρ _
    rw [← aeval_algHom_apply, he, map_zero]; exact aeval_self_charpoly _)) ha
  have a1 : ∀ (a : X.kb) y v, Ψ ((a • MatrixBaseChangeHom X (ρ y)) *ᵥ v) = a ⊗ₜ y * Ψ v := fun a y v => by
    suffices ∀ v, Ψ (MatrixBaseChangeHom X (ρ y) *ᵥ v) = 1 ⊗ₜ y * Ψ v by rw [smul_mulVec, map_smul, this, ← smul_mul_assoc, smul_tmul', smul_eq_mul, mul_one]
    have hy : y ∈ Algebra.adjoin K {e.1} := ha ▸ trivial
    induction hy using Algebra.adjoin_induction with
    | mem y h => obtain rfl := h; intro v; rw [← (h4 v).2.1, h2, he]; rfl
    | algebraMap a =>
      intro v
      rw [← (h4 v).1, AlgHom.commutes]
      congr 1; ext i
      simp [algebraMap_eq_diagonal, mulVec_diagonal]
    | add a b _ _ h h' => intro v; simp only [map_add, add_mulVec, h, h', tmul_add, add_mul]
    | mul a b _ _ h h' => intro v; simp only [map_mul, ← mulVec_mulVec, h, h', ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have a2 : ∀ u, ∃ M : Matrix (Fin k) (Fin k) X.L, ∀ v, Ψ (M *ᵥ v) = u * Ψ v := fun u => by
    induction u with
    | zero => exact ⟨0, by simp⟩
    | tmul a y => exact ⟨_, a1 a y⟩
    | add a b h h' => exact ⟨h.choose + h'.choose, fun v => by rw [add_mulVec, map_add, h.choose_spec, h'.choose_spec, add_mul]⟩
  choose m hm using a2
  have a3 : ∀ u M, (∀ v, Ψ (M *ᵥ v) = u * Ψ v) → m u = M := fun u M h =>
    Matrix.toLin'.injective (LinearMap.ext fun v => Ψ.injective ((hm u v).trans (h v).symm))
  let μ : X.kb ⊗[ka] E →+* Matrix (Fin k) (Fin k) X.L :=
    { toFun := m
      map_one' := a3 _ _ (by simp)
      map_zero' := a3 _ _ (by simp)
      map_mul' := fun a b => a3 _ _ fun v => by rw [← mulVec_mulVec, hm, hm, mul_assoc]
      map_add' := fun a b => a3 _ _ fun v => by rw [add_mulVec, map_add, hm, hm, add_mul] }
  have a4 : ∀ u, μ (tt s u) = MatrixTwistHom X (μ u) := fun u => a3 _ _ fun v => by
    obtain ⟨w, rfl⟩ := X.θ.surjective.comp_left v
    have : MatrixTwistHom X (μ u) *ᵥ (X.θ ∘ w) = X.θ ∘ (m u *ᵥ w) := funext fun i => (RingHom.map_mulVec (X.θ : X.L →+* X.L) _ _ i).symm
    beta_reduce
    rw [this, (h4 _).2.2.2, (h4 _).2.2.2, hm, map_mul]
  refine ⟨s, μ, h1, fun a b h => ?_, fun a y => a3 _ _ (a1 a y), a4, fun g => ⟨fun h => (h3 g h).imp fun u h => a3 _ _ h.2, fun ⟨u, h⟩ => ?_⟩,
    fun u g h => ?_⟩
  · simpa using (hm a (Ψ.symm 1)).symm.trans ((congrArg (fun M => Ψ (M *ᵥ Ψ.symm 1)) h).trans (hm b _))
  · have := (Commute.all (1 ⊗ₜ e.1) u).map μ
    rw [h, show μ _ = _ from a3 _ _ (a1 1 e), one_smul, he] at this
    exact Commute.units_of_val this
  · rw [map_nm_of_semiconj μ a4, h, hX.2.2.2.1]
    exact (map_nm_of_semiconj (Units.coeHom (Matrix (Fin k) (Fin k) X.L)) (t := tg X) (t' := MatrixTwistHom X) (fun _ => rfl) _ g).symm
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
