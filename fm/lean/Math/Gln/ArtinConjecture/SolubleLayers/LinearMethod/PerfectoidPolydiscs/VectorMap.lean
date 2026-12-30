import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FractionPolarPart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Symbol
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Capelli
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable (F : Model 𝔈 K) {N : ℕ} (𝒱 : Weight N) (w : Emb p K → ℤ) {φ ψ : AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))}
namespace VectorMap₂
theorem vec_eq (u v) : vec F 𝒱 w φ u v = val (tensorMatrixCoeff F 𝒱 u v) (denom F 𝒱 w) φ := rfl
variable {w} in
theorem off (hw : ∀ σ, 1 ≤ high 𝒱 + w σ) : Off (spec _) (InvertibleLocus F N) (denom F 𝒱 w) := fun x => and_congr_right' (by
  have n (σ) : (w σ + high 𝒱).toNat ≠ 0 := by have := hw σ; omega
  simp only [denom, map_prod, map_pow, Finset.prod_ne_zero_iff, pow_ne_zero_iff (n _), Finset.mem_univ, true_imp_iff])
theorem isProper (g h : GL (Fin N) K) : IsProper (twoSidedMulPullback F g h) (InvertibleLocus F N) (InvertibleLocus F N) := ⟨mapsTo_invertibleLocus g h, fun V s c => by
  refine (congrArg IsCompact (Set.Subset.antisymm ?_ ?_)).mp (c.image (Pt.continuous_comap (twoSidedMulPullback F g⁻¹ h⁻¹)))
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨mapsTo_invertibleLocus _ _ (s hx), by simpa [Pt.comap_comap, actY_comp, actY_one]⟩
  · exact fun x hx => ⟨_, hx.2, by simp [Pt.comap_comap, actY_comp, actY_one]⟩⟩
theorem cEmb_ne (σ : Emb p K) (u : Kˣ) : cEmb σ u ≠ 0 := (map_ne_zero (embIn ℂ_[p] σ)).2 u.ne_zero
theorem det_mul (σ : Emb p K) (g h : GL (Fin N) K) : (LocalModelProperties.at' σ g).det * (LocalModelProperties.at' σ h).det = cEmb σ (g.det * h.det : Kˣ) := by
  rw [LocalModelProperties.det_at, LocalModelProperties.det_at, ← map_mul]; rfl
def co (A : Matrix (Fin N) (Fin N) ℂ_[p]) : Matrix 𝒱.d 𝒱.d ℂ_[p] := .of fun u v => MvPolynomial.eval (fun i => A i.1 i.2) (coPoly p 𝒱 u v)
theorem co_mul (g h : GL (Fin N) ℂ_[p]) (A) :
    𝒱.ρ h.1 * co 𝒱 (g.1 * A * h.1) * 𝒱.ρ g.1 = (g.1.det * h.1.det) ^ Finset.univ.sup 𝒱.hw • co 𝒱 A := by
  have c : Continuous (co (p := p) 𝒱) := continuous_matrix fun u v =>
    (MvPolynomial.continuous_eval _).comp (continuous_pi fun i : Fin N × Fin N => continuous_id.matrix_elem i.1 i.2)
  have d : DenseRange fun g : GL (Fin N) ℂ_[p] => g.1 := fun A =>
    mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℂ_[p])) (f := fun t => algebraMap _ _ t - -A)
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      (((-A).finite_spectrum.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite _)).mono fun _ => spectrum.notMem_iff.1)
  have e (g : GL (Fin N) ℂ_[p]) : co 𝒱 g.1 = g.1.det ^ Finset.univ.sup 𝒱.hw • 𝒱.ρ g⁻¹.1 := by
    ext u v; rw [co, Matrix.of_apply, eval_coPoly]; exact mul_comm _ _
  generalize co (p := p) 𝒱 = S at c e
  refine d.induction_on A (isClosed_eq ?_ ?_) fun a => ?_
  · exact ((c.comp ((continuous_const_mul g.1).mul_const h.1)).const_mul (𝒱.ρ h.1)).mul_const (𝒱.ρ g.1)
  · exact c.const_smul ((g.1.det * h.1.det) ^ Finset.univ.sup 𝒱.hw)
  simp only [← Units.val_mul, e, Matrix.mul_smul, Matrix.smul_mul, ← map_mul, smul_smul, show h * (g * a * h)⁻¹ * g = a⁻¹ by group]
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, mul_pow]
theorem sum_smul_twoSidedMulPullback_tensorMatrixCoeff (g h : GL (Fin N) K) (u v) :
    ∑ i : _ × _, (𝒱.tens (fun σ => 𝒱.ρ (LocalModelProperties.at' σ h)) u i.1 * 𝒱.tens (fun σ => 𝒱.ρ (LocalModelProperties.at' σ g)) i.2 v) • twoSidedMulPullback F g h (tensorMatrixCoeff F 𝒱 i.1 i.2) =
      (∏ σ : Emb p K, cEmb σ (g.det * h.det : Kˣ) ^ Finset.univ.sup 𝒱.hw) • tensorMatrixCoeff F 𝒱 u v := by
  ext x
  generalize Hol.ev (MatrixDisc F N) x = e
  have S (e : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] ℂ_[p]) (u v) : e (tensorMatrixCoeff F 𝒱 u v) = 𝒱.tens (fun σ => co 𝒱 ((lY F N σ).map e)) u v := by
    simp only [tensorMatrixCoeff, map_prod, MvPolynomial.comp_aeval_apply]; rfl
  have l (σ) : (lY F N σ).map (e.comp (twoSidedMulPullback F g h)) = LocalModelProperties.at' σ g * (lY F N σ).map e * LocalModelProperties.at' σ h := by
    rw [AlgHom.coe_comp, ← Matrix.map_map, map_actY_lY]
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Function.comp_apply, RingHom.comp_apply, AlgHom.commutes]; rfl
  have m (A B C : 𝒱.End K ℂ_[p]) : ∑ i : _ × _, A u i.1 * C i.2 v * B i.1 i.2 = (A * B * C) u v := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_right_comm]
  simp only [map_sum, map_smul, ← AlgHom.comp_apply, S, l, smul_eq_mul]
  rw [m, ← map_mul, ← map_mul]
  refine (Finset.prod_congr rfl fun σ _ => ?_).trans Finset.prod_mul_distrib
  rw [← det_mul]
  exact congrFun₂ (co_mul 𝒱 (.mkOfDetNeZero _ (LocalModelProperties.det_at_ne σ g)) (.mkOfDetNeZero _ (LocalModelProperties.det_at_ne σ h)) ((lY F N σ).map e)) (u σ) (v σ)
end VectorMap₂
theorem twoSidedMulPullback_tensorMatrixCoeff_mem_span (g h : GL (Fin N) K) (u v) : twoSidedMulPullback F g h (tensorMatrixCoeff F 𝒱 u v) ∈ Submodule.span ℂ_[p] (Set.range (Function.uncurry (tensorMatrixCoeff F 𝒱))) := by
  obtain ⟨c, e⟩ : ∃ c, ∏ σ : Emb p K, cEmb σ (g⁻¹.det * h⁻¹.det : Kˣ) ^ Finset.univ.sup 𝒱.hw = c := ⟨_, rfl⟩
  rw [← Submodule.smul_mem_iff _ (show c ≠ 0 from e ▸ Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (VectorMap₂.cEmb_ne _ _)),
    ← map_smul, ← e, ← VectorMap₂.sum_smul_twoSidedMulPullback_tensorMatrixCoeff, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, ← AlgHom.comp_apply, actY_comp, inv_mul_cancel, mul_inv_cancel, actY_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable {F}
theorem hasPolar_vec (hw : ∀ σ, 1 ≤ high 𝒱 + w σ) (h : deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) φ) : ∀ᶠ ε in 𝓝[>] 0, ∀ u v, ∀ r > 0,
    HasPolar (MatrixDisc F N) r (AlexanderSpanierDeRhamCochain.var (tensorMatrixCoeff F 𝒱 u v) * AlexanderSpanierDeRhamCochain.inv ε (denom F 𝒱 w) * φ) (vec F 𝒱 w φ u v) := 
  ((VectorMap₂.off F 𝒱 hw).val_mem h).mono fun _ k u v => by rw [VectorMap₂.fn_fr, VectorMap₂.vec_eq]; exact VectorMap₂.mem_graph.1 (k _)

theorem vec_add (hw : ∀ σ, 1 ≤ high 𝒱 + w σ) (h : deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) φ) (h' : deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) ψ) :
    vec F 𝒱 w (φ + ψ) = vec F 𝒱 w φ + vec F 𝒱 w ψ := by
  funext u v; simp only [Pi.add_apply, VectorMap₂.vec_eq, (VectorMap₂.off F 𝒱 hw).val_add h h']

theorem vec_smul (hw : ∀ σ, 1 ≤ high 𝒱 + w σ) (h : deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) φ) (c : ℂ_[p]) : vec F 𝒱 w (c • φ) = c • vec F 𝒱 w φ := by
  funext u v; simp only [Pi.smul_apply, VectorMap₂.vec_eq, (VectorMap₂.off F 𝒱 hw).val_smul h]

theorem vec_exact (hw : ∀ σ, 1 ≤ high 𝒱 + w σ) (h : deRhamComplex.Exact (InvertibleLocus F N) (dimY F N) φ) : vec F 𝒱 w φ = 0 := by
  funext u v; simp only [Pi.zero_apply, VectorMap₂.vec_eq, (VectorMap₂.off F 𝒱 hw).val_exact h]

theorem vec_act (hφ : deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) φ) {χ : Kˣ →ₜ* ℂ_[p]ˣ} (hχ : AllPos (high 𝒱) χ) (g h : GL (Fin N) K) (u v) :
    ∑ u', ∑ v', (𝒱.loc χ h u u' * 𝒱.loc χ g v' v) • F.pull g h (vec F 𝒱 (integerWeights χ) φ u' v') =
      (sm χ (g.det * h.det) : ℂ_[p]) • vec F 𝒱 (integerWeights χ) (AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F g h) φ) u v := by
  have o := VectorMap₂.off F 𝒱 hχ.2
  have e : twoSidedMulPullback F g h (denom F 𝒱 (integerWeights χ)) = (∏ σ : Emb p K, cEmb σ (g.det * h.det : Kˣ) ^ (integerWeights χ σ + high 𝒱).toNat) • denom F 𝒱 (integerWeights χ) := by
    simp only [denom, map_prod, map_pow, actY_det_eq_smul, smul_pow, Finset.prod_smul]
  have o' : VectorMap₂.Off (spec _) (InvertibleLocus F N) (twoSidedMulPullback F g h (denom F 𝒱 (integerWeights χ))) := fun x => by
    rw [o x, e, x.smul, mul_ne_zero_iff_left (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (VectorMap₂.cEmb_ne _ _)))]
  have hφ' := hφ.map (VectorMap₂.isProper F g h)
  have pull (s) : F.pull g h (VectorMap₂.val s (denom F 𝒱 (integerWeights χ)) φ) = VectorMap₂.val (twoSidedMulPullback F g h s) (twoSidedMulPullback F g h (denom F 𝒱 (integerWeights χ))) (AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F g h) φ) :=
    .symm <| VectorMap₂.val_eq <| (o.low hφ.1).mono fun ε l => by
      rw [o.val_low hφ l, Model.pull, Curve.pull, ← polar_map (𝔈.isAdic_lin (F.isUnit_mulMat g h)) (o.closed hφ l s)]
      simp only [← VectorMap₂.fn_fr, map_mul, AlexanderSpanierDeRhamCochain.map_var, AlexanderSpanierDeRhamCochain.map_inv, twoSidedMulPullback]
  simp only [VectorMap₂.vec_eq, pull]
  rw [← Fintype.sum_prod_type']
  refine o'.val_rel hφ' o ?_
  simp only [LocalModelProperties.loc_eq, Matrix.smul_apply, smul_mul_smul_comm, smul_assoc, ← Finset.smul_sum, VectorMap₂.sum_smul_twoSidedMulPullback_tensorMatrixCoeff, e]
  rw [smul_smul, smul_mul_assoc, mul_comm (tensorMatrixCoeff F 𝒱 u v), mul_mul_mul_comm, mul_assoc, ← Units.val_mul, ← map_mul, mul_comm h.det, mul_comm (Units.val _),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_congr rfl]
  intro σ _
  rw [← mul_zpow, mul_comm (LocalModelProperties.at' σ h).det, VectorMap₂.det_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (VectorMap₂.cEmb_ne _ _), Int.toNat_of_nonneg (by linarith [hχ.2 σ]), high, add_assoc]

end ArtinSoluble.L.BerkovichSpaces
