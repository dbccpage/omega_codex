import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Transpose
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section adj
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) [Z.μ.IsMulRightInvariant]

omit [Z.μ.IsMulRightInvariant] in
theorem int_mul {f f' : RamanujanSelberg.G k r → ℂ} (hf : MemLp f 2 (Z.μ.restrict Z.D)) (hf' : MemLp f' 2 (Z.μ.restrict Z.D)) :
    Integrable (fun x => f x * star (f' x)) (Z.μ.restrict Z.D) := hf.integrable_mul hf'.star

theorem hecke_adj {Sg : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k))
    {f f' : RamanujanSelberg.G k r → ℂ} (hf : Z.L2 Sg f) (hf' : Z.L2 Sg f') :
    ∫ x in Z.D, RamanujanSelberg.hecke v g f x * star (f' x) ∂Z.μ = ∫ x in Z.D, f x * star (RamanujanSelberg.hecke v g⁻¹ f' x) ∂Z.μ := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) g
  obtain ⟨J', hJ'⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) g⁻¹
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ hJ'
  have kf := hf.2.2.1 v hv
  have kf' := hf'.2.2.1 v hv
  have e1 : ∀ x, RamanujanSelberg.hecke v g f x = ∑ c ∈ J, f (x * RamanujanSelberg.finitePlaceEmbedding v c) := fun x =>
    ArtinGaloisProofs.a12_satake.hecke_J kf (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) hJ x
  have e2 : ∀ x, RamanujanSelberg.hecke v g⁻¹ f' x = ∑ b ∈ J', f' (x * RamanujanSelberg.finitePlaceEmbedding v b) := fun x =>
    ArtinGaloisProofs.a12_satake.hecke_J kf' (one_mem _) (one_mem _) (show g⁻¹ = 1 * g⁻¹ * 1 by group) hJ' x
  set Φ : GL (Fin r) (v.adicCompletion k) → ℂ := fun y => ∫ x in Z.D, f x * star (f' (x * RamanujanSelberg.finitePlaceEmbedding v y)) ∂Z.μ
  have Φr : ∀ y, ∀ kk ∈ RamanujanSelberg.KO v r, Φ (y * kk) = Φ y := fun y kk hk => by
    simp only [Φ, map_mul, ← mul_assoc, kf' kk hk]
  have Φl : ∀ y, ∀ kk ∈ RamanujanSelberg.KO v r, Φ (kk * y) = Φ y := fun y kk hk => by
    have := integral_fundamentalDomain_mul_right Z (F := fun x => f (x * RamanujanSelberg.finitePlaceEmbedding v kk⁻¹) * star (f' (x * RamanujanSelberg.finitePlaceEmbedding v y)))
      (fun a x => by simp only [mul_assoc, hf.2.1, hf'.2.1]) (RamanujanSelberg.finitePlaceEmbedding v kk)
    simp only [Φ]
    rw [show (fun x => f x * star (f' (x * RamanujanSelberg.finitePlaceEmbedding v (kk * y)))) =
      fun x => f (x * RamanujanSelberg.finitePlaceEmbedding v kk * RamanujanSelberg.finitePlaceEmbedding v kk⁻¹) * star (f' (x * RamanujanSelberg.finitePlaceEmbedding v kk * RamanujanSelberg.finitePlaceEmbedding v y)) from funext fun x => by
        rw [mul_assoc x, ← map_mul, mul_inv_cancel, map_one, mul_one, mul_assoc, ← map_mul]]
    rw [this]
    simp only [kf _ (inv_mem hk)]
  have Φc : ∀ y, (∃ u ∈ RamanujanSelberg.KO v r, ∃ w ∈ RamanujanSelberg.KO v r, y = u * g⁻¹ * w) → Φ y = Φ g⁻¹ := by
    rintro y ⟨u, hu, w, hw, rfl⟩
    rw [Φr _ _ hw, Φl _ _ hu]
  have L : ∫ x in Z.D, RamanujanSelberg.hecke v g f x * star (f' x) ∂Z.μ = ∑ c ∈ J, Φ c⁻¹ := by
    simp_rw [e1, Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ => int_mul Z (memLp_fundamentalDomain_mul_right Z hf.1 hf.2.1 hf.2.2.2 _) hf'.2.2.2]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := integral_fundamentalDomain_mul_right Z (F := fun x => f x * star (f' (x * RamanujanSelberg.finitePlaceEmbedding v c⁻¹))) (fun a x => by simp only [mul_assoc, hf.2.1, hf'.2.1])
      (RamanujanSelberg.finitePlaceEmbedding v c)
    show _ = ∫ x in Z.D, f x * star (f' (x * RamanujanSelberg.finitePlaceEmbedding v c⁻¹)) ∂Z.μ
    rw [← this]
    congr 1; funext x
    rw [mul_assoc x, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have R : ∫ x in Z.D, f x * star (RamanujanSelberg.hecke v g⁻¹ f' x) ∂Z.μ = ∑ b ∈ J', Φ b := by
    simp_rw [e2, star_sum, Finset.mul_sum]
    rw [integral_finsetSum _ fun b _ => int_mul Z hf.2.2.2 (memLp_fundamentalDomain_mul_right Z hf'.1 hf'.2.1 hf'.2.2.2 _)]
  rw [L, R, Finset.sum_congr rfl fun c hc => Φc c⁻¹ (by
      obtain ⟨u, hu, w, hw, e⟩ := hJ.1 c hc
      exact ⟨w⁻¹, inv_mem hw, u⁻¹, inv_mem hu, by rw [e]; group⟩),
    Finset.sum_congr rfl fun b hb => Φc b (hJ'.1 b hb), Finset.sum_const, Finset.sum_const, card_inv v hJ hJ']

end adj

section hadj
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))

theorem inner_toSphericalHilbert (f f' : SphericalL2Submodule₂ Z Sg) :
    ⟪toH Z Sg f, toH Z Sg f'⟫_ℂ = ∫ x in Z.D, star (f.1 x) * f'.1 x ∂Z.μ := by
  rw [Submodule.coe_inner, coe_toSphericalHilbert, coe_toSphericalHilbert, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp f.2.2.2.2, MemLp.coeFn_toLp f'.2.2.2.2] with x h1 h2
  show ⟪(MemLp.toLp f.1 f.2.2.2.2 : L2D Z) x, (MemLp.toLp f'.1 f'.2.2.2.2 : L2D Z) x⟫_ℂ = _
  rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl

variable [Z.μ.IsMulRightInvariant]

theorem Top_adj {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) :
    Top Z Sg hv g = ContinuousLinearMap.adjoint (Top Z Sg hv g⁻¹) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  refine (denseRange_toSphericalHilbert Z Sg).induction_on₂ (p := fun x y => ⟪Top Z Sg hv g x, y⟫_ℂ = ⟪x, Top Z Sg hv g⁻¹ y⟫_ℂ)
    (isClosed_eq (Continuous.inner ((Top Z Sg hv g).continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner continuous_fst ((Top Z Sg hv g⁻¹).continuous.comp continuous_snd))) (fun f f' => ?_) x y
  rw [Top_eq, Top_eq, inner_toSphericalHilbert, inner_toSphericalHilbert, val_sphericalHeckeMap, val_sphericalHeckeMap]
  have := hecke_adj Z hv g f.2 f'.2
  have e1 : ∫ x in Z.D, star (RamanujanSelberg.hecke v g f.1 x) * f'.1 x ∂Z.μ =
      star (∫ x in Z.D, RamanujanSelberg.hecke v g f.1 x * star (f'.1 x) ∂Z.μ) := by
    rw [← int_star]; congr 1; funext x; rw [star_mul', star_star, mul_comm]
  have e2 : ∫ x in Z.D, star (f.1 x) * RamanujanSelberg.hecke v g⁻¹ f'.1 x ∂Z.μ =
      star (∫ x in Z.D, f.1 x * star (RamanujanSelberg.hecke v g⁻¹ f'.1 x) ∂Z.μ) := by
    rw [← int_star]; congr 1; funext x; rw [star_mul', star_star, mul_comm]
  rw [e1, e2, this]

theorem Top_star {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) :
    star (Top Z Sg hv g) = Top Z Sg hv g⁻¹ := by
  have := Top_adj Z Sg hv g⁻¹
  rw [inv_inv] at this
  rw [ContinuousLinearMap.star_eq_adjoint]; exact this.symm

theorem Top_commute {v v' : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (hv' : v' ∉ Sg) (g : GL (Fin r) (v.adicCompletion k))
    (g' : GL (Fin r) (v'.adicCompletion k)) : Commute (Top Z Sg hv g) (Top Z Sg hv' g') := by
  refine Top_comm Z Sg hv hv' g g' fun f => ?_
  have hf : Z.L2 Sg f.1 := f.2
  by_cases h : v = v'
  · subst h; exact hecke_comm_same v g g' (hf.2.2.1 v hv)
  · exact hecke_comm_diff h g g' f.1

end hadj
end ArtinGaloisProofs.HeckeSpectralMeasurePair
