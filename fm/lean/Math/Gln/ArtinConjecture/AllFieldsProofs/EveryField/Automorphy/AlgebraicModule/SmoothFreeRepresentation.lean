import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.Statements
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.LocalModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
open Filter Topology

namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble.L ArtinSoluble.L.Loc

namespace AlgebraicTensorRepresentation

section rows
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {L : PField p} [FiniteDimensional ℚ_[p] L] {R : Type} [CommRing R]
  (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R)

omit [NeZero N] in
theorem map_integralEmbedding_one (σ : Emb p L) : (1 : GL (Fin N) L).val.map (integralEmbedding σ) = 1 := by
  refine Matrix.map_injective Subtype.val_injective (Matrix.ext fun a b => ?_)
  simp only [Matrix.map_apply]
  rw [coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 (one_mem _) a b), Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [NeZero N] in
theorem map_integralEmbedding_mul (σ : Emb p L) {x y : GL (Fin N) L} (hx : x ∈ intg L N) (hy : y ∈ intg L N) :
    (x * y).val.map (integralEmbedding σ) = x.val.map (integralEmbedding σ) * y.val.map (integralEmbedding σ) := by
  refine Matrix.map_injective (f := (NormalClosureIntegers L).subtype) Subtype.val_injective ?_
  simp only [Matrix.map_mul]
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Subring.subtype_apply]
  rw [coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 (mul_mem hx hy) a b), Units.val_mul, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_mul, coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 hx a c), coe_integralEmbedding σ (mem_integral_iff_norm_le_one.1 hy c b)]

omit [NeZero N] in
theorem tensor_one : (Matrix.of fun u v : ∀ σ, (𝒲 σ).d => ∏ σ, (𝒲 σ).ρ ((1 : GL (Fin N) L).val.map (integralEmbedding σ)) (u σ) (v σ)) = 1 := by
  ext u v
  simp only [map_integralEmbedding_one, map_one, Matrix.of_apply, Matrix.one_apply, Finset.prod_boole, funext_iff, Finset.mem_univ, true_implies]

theorem act : IsAct (intg L N) fun g => (LocalMonoidModule.rows' 𝒲 k j).A g := by
  refine IsAct.eps k j (A := fun g : GL (Fin N) L => Matrix.vecMulLinear
    (Matrix.of fun u v : ∀ σ, (𝒲 σ).d => j (∏ σ, (𝒲 σ).ρ (g.val.map (integralEmbedding σ)) (u σ) (v σ)))) ?_
  refine ⟨iwahori_le_monoid.trans mon_le, fun _ => map_add _, fun v => ?_, fun x a y b v => ?_⟩
  · rw [show (Matrix.of fun u v : ∀ σ, (𝒲 σ).d => j (∏ σ, (𝒲 σ).ρ ((1 : GL (Fin N) L).val.map (integralEmbedding σ)) (u σ) (v σ))) = 1 from
      (congrArg (fun M => M.map j) (tensor_one 𝒲)).trans (Matrix.map_one _ (map_zero j) (map_one j))]
    exact Matrix.vecMul_one v
  · simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    refine congrArg _ (Matrix.ext fun u w => ?_)
    simp only [Matrix.of_apply, Matrix.mul_apply, map_integralEmbedding_mul _ a b, map_mul, Fintype.prod_sum, Finset.prod_mul_distrib, map_sum]

theorem near (nil : IsNilpotent (p : R)) : ∀ᶠ g in 𝓝 1, (LocalMonoidModule.rows' 𝒲 k j).A g = 1 := by
  have entry (σ : Emb p L) (a b) := LocalMonoidModule.near_eq j nil (f := fun g : GL (Fin N) L => integralEmbedding σ (g a b))
    (σ.toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_val.matrix_elem a b))
    fun g m => coe_integralEmbedding σ ((mem_iwahori_iff₆.1 m).1.1 a b)
  simp only [← eventually_all] at entry
  filter_upwards [LocalMonoidModule.near_eps (N := N) k j nil, entry] with g a b
  have hρ (σ) : ((𝒲 σ).ρ (g.val.map (integralEmbedding σ))).map j = 1 := by
    rw [Weight.map_ρ, show (g.val.map (integralEmbedding σ)).map j = ((1 : GL (Fin N) L).val.map (integralEmbedding σ)).map j from Matrix.ext (b σ),
      map_integralEmbedding_one, Matrix.map_one _ (map_zero j) (map_one j), map_one]
  change j _ • Matrix.vecMulLinear (Matrix.of fun u v : ∀ σ, (𝒲 σ).d => j (∏ σ, (𝒲 σ).ρ (g.val.map (integralEmbedding σ)) (u σ) (v σ))) = 1
  rw [a, one_smul, show (Matrix.of fun u v : ∀ σ, (𝒲 σ).d => j (∏ σ, (𝒲 σ).ρ (g.val.map (integralEmbedding σ)) (u σ) (v σ))) = 1 by
    ext u v
    refine ((map_prod j _ _).trans (Finset.prod_congr rfl fun σ _ => congrFun₂ (hρ σ) (u σ) (v σ))).trans ?_
    simp [Matrix.one_apply, Finset.prod_boole, funext_iff]]
  exact LinearMap.ext fun x => Matrix.vecMul_one x

end rows

theorem not_isUnit {p : ℕ} [Fact p.Prime] {E : PField p} (B : ArtinAllFields.EF.EveryFieldAutomorphy.Dom E) (b : B.Pt) : ¬ IsUnit (p : B) := fun h => by
  obtain ⟨c, hc⟩ := h.exists_left_inv
  have e := congrArg norm (congrArg b.f hc)
  rw [map_mul, map_natCast, map_one, norm_mul, norm_one] at e
  exact (mul_lt_one_of_nonneg_of_lt_one_right (b.le c) (norm_nonneg _)
    ((Pow.norm_p p (PadicAlgCl p)).trans_lt (Pow.inv_p_lt p))).ne e

theorem nilpotent_st {p : ℕ} [Fact p.Prime] {E : PField p} (B : ArtinAllFields.EF.EveryFieldAutomorphy.Dom E) (b : B.Pt) (j : ℕ) : IsNilpotent (p : Sh.TruncatedStageRing B j) :=
  ⟨j + 1, by
    have h : ((p : B) ^ (j + 1)) ∈ IsLocalRing.maximalIdeal B ^ (j + 1) := Ideal.pow_mem_pow (not_isUnit B b) _
    have e := Ideal.Quotient.eq_zero_iff_mem.2 h
    rw [map_pow, map_natCast] at e
    exact e⟩

end AlgebraicTensorRepresentation

theorem algebraicModuleTensorRep_holds : AlgebraicModuleTensorRep := by
  intro p _ D 𝔫 V S δ ρ L _ 𝒱' j
  let jj := fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (L.j u)
  let 𝒲 := fun (u : V.ι) (σ : Emb p (V.𝒦 u)) => if side σ = V.s u then V.𝒱 else 𝒱'
  have good : V.Good (V.alg' 𝒱' jj) :=
    ⟨fun u => have h := AlgebraicTensorRepresentation.act (𝒲 u) (V.k u) (jj u)
      ⟨iwahori_le_monoid, h.add, h.one, fun x a y b => h.mul x (mon_le a) y (mon_le b)⟩,
     fun u => basis_lev.mem_iff.1 (AlgebraicTensorRepresentation.near (𝒲 u) (V.k u) (jj u) (AlgebraicTensorRepresentation.nilpotent_st L.B L.b j))⟩
  refine ⟨good.isSm_rep, ?_⟩
  have (u : V.ι) : Module.Free (Sh.TruncatedStageRing L.B j) (V.alg' 𝒱' jj u).M :=
    inferInstanceAs (Module.Free (Sh.TruncatedStageRing L.B j) ((∀ σ, (𝒲 u σ).d) → Sh.TruncatedStageRing L.B j))
  exact Module.Free.of_basis (Basis.piTensorProduct fun u => Module.Free.chooseBasis (Sh.TruncatedStageRing L.B j) (V.alg' 𝒱' jj u).M)

end ArtinAllFieldsProofs.EfAuto.AlgebraicModule

end
