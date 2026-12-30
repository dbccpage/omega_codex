import Gln.AbelianVarieties.UniformBounds.Markings.Matrices
import Gln.AbelianVarieties.ThetaFunctions.PrincipalTorus.ModelLemmas
import Gln.AbelianVarieties.ThetaFunctions.PrincipalTorus.EighthPower
import Gln.AbelianVarieties.ThetaFunctions.PrincipalTorus.TorsionField
import Gln.ZilberPink.Shimura.SiegelSpace.UnimodularLatticeEmbedding

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.MarkingMatrices
open Matrix ThetaAlgebraization AnalyticThetaSeries.K ConjugateThetaModels Five ThetaGeometricPoints ThetaUniformization ThetaUniformization.UniformizationLemmas Module
open SiegelZilberPink (SymplecticIndex)
variable {K M : Fld} {A : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g l h : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {α : Type} [Fintype α] [DecidableEq α] {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
  {v : (Fin g → ℂ) →+ Cx A e} {t : (α → ℚ) →+ ThetaGeometricPoints.Geo A}

variable (P j v t) in
structure IsPeriodBasisCompatible : Prop where
  lin : P * j.map Complex.ofReal = Complex.I • P
  inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ)
  ker : ∀ z, v z = 0 → ∃ m : α → ℤ, z = P *ᵥ fun i => (m i : ℂ)
  tor : ∀ q, AdditiveValuedPoints.map A e rfl (t q) = v (P *ᵥ fun i => (q i : ℂ))
  exp : ∀ U (s : Fin g → _) (u : _ →+ Cx A e), IsExp (U := U) s u → ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z)
  card : Fintype.card α = g + g

omit [DecidableEq α] in
theorem exT (b : QuotientThetaModel A X π) (y : IsPeriodBasisCompatible P j v t) : ∃ (T : RationalVectorPair (Fin g) ≃ₗ[ℚ] (α → ℚ)) (N : Matrix _ _ ℂ),
    ∀ a, π a = t (T a) ∧ (P *ᵥ fun i => (T a i : ℂ)) = N *ᵥ per X.Ω (re a) := by
  obtain ⟨j', tr, hπ⟩ := b.an
  obtain ⟨U, s, u, N, x, -, hj⟩ := tr.exp
  obtain ⟨T₀, h₀⟩ := y.exp U s u x
  have w : ∀ a, v ((T₀ * N) *ᵥ per X.Ω (re a)) = AdditiveValuedPoints.map A e rfl (π a) := fun a => by
    rw [hπ, hj, h₀, mulVec_mulVec]
  have key : ∀ a, ∃ q : α → ℚ, (P *ᵥ fun i => (q i : ℂ)) = (T₀ * N) *ᵥ per X.Ω (re a) := fun a => by
    obtain ⟨d, d0, hd⟩ := WAll.exists_den a
    obtain ⟨m, m0, hm⟩ := b.ker.2
    obtain ⟨z, hz⟩ := y.ker ((m * d) • (T₀ * N) *ᵥ per X.Ω (re a)) (by
      rw [map_nsmul, w, ← map_nsmul, ← map_nsmul, mul_smul, hm _ hd, map_zero])
    have n : ((m * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero m0 d0)
    refine ⟨fun i => z i / (m * d : ℕ), smul_right_injective _ n ?_⟩
    beta_reduce
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hz, ← mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, mul_div_cancel₀ _ n]
  choose T hT using key
  have add : ∀ a a', T (a + a') = T a + T a' := fun a a' => by
    have : (fun i => (T (a + a') i : ℝ)) = fun i => ((T a + T a') i : ℝ) := y.inj (by
      simp only [Complex.ofReal_ratCast, Pi.add_apply, Rat.cast_add, Complex.ofReal_add]
      rw [hT, ← Pi.add_def, mulVec_add, hT, hT, ← mulVec_add]
      congr 1
      ext i
      simp [per, re, AnalyticThetaSeries.K.cx, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    exact funext fun i => Rat.cast_injective (congrFun this i)
  let T' := (AddMonoidHom.mk' T add).toRatLinearMap
  have p : ∀ a, π a = t (T' a) := fun a => ptMap_injective A e rfl (by rw [← w, y.tor]; exact congrArg v (hT a).symm)
  refine ⟨T'.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun a o => ?_) (by simp [y.card]), _,
    fun a => ⟨p a, hT a⟩⟩
  obtain ⟨a, rfl⟩ := co.surjective a
  rw [co.map_eq_zero_iff]
  ext i
  by_contra n
  have : (2 * a i)⁻¹ • co a ∈ ThetaAlgebraization.IntegralVectors₂ _ := b.ker.1 (by rw [AddMonoidHom.mem_ker, p, map_smul, o, smul_zero, map_zero])
  rw [← map_smul, mem_lattice_iff_exists_int] at this
  obtain ⟨m, hm⟩ := this
  exact half n _ (congrFun hm i)

theorem core [NumberField K] [NumberField M] (zh : CoherentResidueProperties) {W : SiegelZilberPink.Pt h} {φ : Fin 8 → RationalVectorPair (Fin h) →ₗ[ℚ] RationalVectorPair (Fin g)}
    (z : PrincipalTorusUnderPower X π W φ l) {k : SiegelZilberPink.MumfordTateComplexityBound.Fld} (L : Sys (AbelianUniformBounds.FixingAutomorphisms k) α) (y : IsPeriodBasisCompatible P L.j v t) (hh : h = 4 * Fintype.card α)
    (γ : AbelianUniformBounds.FixingAutomorphisms k → Gal K) (hγ : ∀ σ x, e ((γ σ).1 x) = σ.1 (e x)) (lf : ∀ σ, IsIdentityModEight ε π φ (γ σ))
    (law : ∀ σ (N : ℕ+) (m m' : α → ℤ), γ σ • t (fun i => m i / N) = t (fun i => m' i / N) →
      rd N (L.ρ σ) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)) : IsMarkedOver k L := by
  obtain ⟨T, N₀, hT⟩ := exT z.bg y
  obtain ⟨c, θ, md, lw⟩ := z.law
  let ψ (i : Fin 8) := LinearMap.toMatrix' (T.toLinearMap ∘ₗ φ i ∘ₗ co.toLinearMap)
  obtain ⟨D, D0, zD⟩ := ShimuraZilberPink.PS.exists_isIntegralMatrix_nat_smul (of fun (p : Fin 8 × α) k => ψ p.1 p.2 k)
  obtain ⟨B, hB⟩ := zD.ex
  have D' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D0.ne'
  obtain ⟨f, hf⟩ : ∃ f : Fin 8 → Matrix α (SymplecticIndex h) ℤ, ∀ i x, zc ℚ (f i) *ᵥ x = T (φ i (co ((D : ℚ) • x))) :=
    ⟨fun i => of fun a k => B (i, a) k, fun i x => by
      have : zc ℚ (of fun a k => B (i, a) k) = (D : ℚ) • ψ i := by ext a k; exact congrFun (congrFun hB (i, a)) k
      rw [this, smul_mulVec, ← mulVec_smul, LinearMap.toMatrix'_mulVec]; rfl⟩
  clear hB zD
  obtain ⟨S, hS⟩ : ∃ S : Matrix (SymplecticIndex g) α ℚ, ∀ i x, co ((S * zc ℚ (f i)) *ᵥ x) = φ i (co x) :=
    ⟨LinearMap.toMatrix' ((D : ℚ)⁻¹ • (co.symm.toLinearMap ∘ₗ T.symm.toLinearMap)), fun i x => by
      rw [← mulVec_mulVec, hf, LinearMap.toMatrix'_mulVec]
      simp [smul_smul, D']⟩
  refine ⟨h, W, Sᵀ * J (Fin g) ℚ * S, f, hh, z.sg, ?_, ?_, fun i => ?_, fun σ => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · exact gram fun x x' => by simpa only [← symplecticForm_eq_neg_dotProduct, hS] using z.iso.sum (co x) (co x')
  · obtain ⟨N, hN⟩ := z.iso.lin i
    exact lin z.sg y.lin y.inj (N := N₀ * N) (D := D) fun x => by rw [hf, (hT _).2, hN, per_co, mulVec_mulVec _ N₀]
  choose! U hU using lw _ (lf σ)
  obtain ⟨u, mk, hu⟩ := mark md (hγ σ) U (fun N n => (hU N n).1) fun N N' n d a m => z.low _ fun i => by
    rw [map_sub, map_sub, ← (hU N (ne_zero_of_dvd_ne_zero n d)).2 a m, ← (hU N' n).2 a (CharacterLemmas.up d m), sub_self]
  obtain ⟨V, hV⟩ := lift zh mk
  refine ⟨V, ⟨u, mk, hV⟩, fun i => link hV fun N x => law σ N _ _ ?_⟩
  have := (hU N N.2.ne').2 _ (nsmul_div_mem_lattice_of_dvd dvd_rfl N.2.ne' (D • x)) i
  have s : ∀ x : SymplecticIndex h → ℤ, π (φ i (co fun k => ((D • x) k : ℚ) / (N : ℕ))) = t fun k => (f i *ᵥ x) k / N := fun x => by
    have : (fun k => ((D • x) k : ℚ) / (N : ℕ)) = (D : ℚ) • fun k => (x k : ℚ) / (N : ℕ) := by
      ext k; simp [mul_div_assoc]
    rw [(hT _).1, this, ← hf, ← cast_vec]
  rw [← hu N N.2.ne', ← cast_vec, mulVec_smul] at this
  exact ((congrArg (γ σ • ·) (s x)).symm.trans this).trans (s _)

theorem field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : ThetaGeometricPoints.dim A = g) : ∃ k : SiegelZilberPink.MumfordTateComplexityBound.Fld, FiniteDimensional ℚ k ∧
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * 16 * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
      ∀ γ : Gal K, (∀ x, e x ∈ k → γ.1 x = x) → ThetaUniformization.UniformizationLemmas.FixesLevelEight A ε γ := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, deg₁, -⟩ := ThetaHeight.exists_rootField (K := K) (by norm_num) one
  have h8 : 8 ≠ 0 := by norm_num
  have fin := FiniteSetStabilizer.finite_tor ThetaAlgebraization.mult A h8
  obtain ⟨K₂, _, le₂, deg₂, fix₂⟩ := ThetaHeight.exists_torsionField
    ((DistribMulAction.toAddMonoidEnd (Gal K) (ThetaGeometricPoints.Geo A)).comp (Five.res le₁)) fin (d ▸ (ThetaAlgebraization.mult _ A _ h8).2.le)
    ((FiniteSetStabilizer.open_fix fin).imp fun S k γ => k (Five.res le₁ γ))
  have q := (K₂.equivMap e.toRatAlgHom).toLinearEquiv
  refine ⟨K₂.map e.toRatAlgHom, q.finiteDimensional, ?_, fun x => ⟨x, le₂ (le₁ x.2), rfl⟩, fun γ f => ?_⟩
  · rw [← q.finrank_eq, mul_assoc, mul_comm 16]
    exact deg₂.trans (Nat.mul_le_mul_left _ deg₁)
  have f' : ∀ x ∈ K₂, γ.1 x = x := fun x m => f x ⟨x, m, rfl⟩
  exact ⟨(fix₂ ⟨γ.1, fun x m => f' x (le₂ m)⟩).1 f', f' _ (le₂ hζ)⟩

end AbelianUniformBounds.P.MarkingMatrices
