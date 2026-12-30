import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationComparison
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.FiniteCoverings
section
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix Complex CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped Real
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace Pres
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Un
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {x : GUa F}
  {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)}
  {jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
theorem infinitePlaceEmbedding_nsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanEmbeddingVector₂ (n • y) = (n : ℝ) • archimedeanEmbeddingVector₂ y := by
  rw [Nat.cast_smul_eq_nsmul]; exact map_nsmul UnIff.archimedeanEmbeddingAddHom n y
theorem j_nat (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : jR (archimedeanEmbeddingVector₂ (n • y)) = n • jR (archimedeanEmbeddingVector₂ y) := by
  rw [infinitePlaceEmbedding_nsmul, map_smul, Nat.cast_smul_eq_nsmul]
theorem latSq (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e)
    (eta : ∀ y, p.μ.η (twistedRationalEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector₂ y))) {s : ℝ} (hs : s = 1 ∨ s = -1) {E}
    (rf : UnitarySimilitudeShimura.RForm Γ E) {q₀ : ℚ} {u : RatModInt ≃+ RatModInt}
    (hu : ∀ y y', c.D.ψ (twistedRationalEmbedding c x y) (twistedRationalEmbedding c x y') = u (((q₀ * trS c y y' : ℚ) : ℚ) : RatModInt))
    {ζ : Multiplicative RatModInt →* ℂˣ} (hζ : Function.Injective ζ)
    (hz : ∀ (a a' : c.D.V) (z z' : Fin c.D.g → ℂ), p.μ.η a = pt h z → p.μ.η a' = pt h z' →
      ∀ n : ℕ, 0 < n → n • z ∈ Γ → n • z' ∈ Γ →
      (ζ (Multiplicative.ofAdd (c.D.ψ (n • a) a')) : ℂ) = Complex.exp (2 * Real.pi * I * (s * (n * E z z') : ℝ)))
    {a b : UnitaryLift.EvenUnitaryIndex 2 → F} (ha : jR (archimedeanEmbeddingVector₂ a) ∈ Γ) (hb : jR (archimedeanEmbeddingVector₂ b) ∈ Γ) :
    E (jR (archimedeanEmbeddingVector₂ a)) (jR (archimedeanEmbeddingVector₂ b)) ^ 2 = ((q₀ * trS c a b : ℚ) : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := rf.1.int _ ha _ hb
  rw [hN]
  refine int_sq hs fun m hm => ?_
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have ja : ∀ t : UnitaryLift.EvenUnitaryIndex 2 → F, m • jR (archimedeanEmbeddingVector₂ ((m : ℚ)⁻¹ • t)) = jR (archimedeanEmbeddingVector₂ t) := fun t => by
    rw [← j_nat, div_nat hm]
  have w := hz _ _ _ _ (eta ((m : ℚ)⁻¹ • a)) (eta ((m : ℚ)⁻¹ • b)) m hm (by rwa [ja]) (by rwa [ja])
  have e1 : c.D.ψ (m • twistedRationalEmbedding c x ((m : ℚ)⁻¹ • a)) (twistedRationalEmbedding c x ((m : ℚ)⁻¹ • b)) =
      u (((q₀ * trS c a b / m : ℚ) : ℚ) : RatModInt) := by
    rw [← presentationEmbedding_nsmul, div_nat hm, hu]
    have := traceForm_smul_smul (c := c) 1 (m : ℚ)⁻¹ a b
    rw [one_smul] at this
    rw [this]; congr 2; field_simp
  have e2 : (m : ℝ) * E (jR (archimedeanEmbeddingVector₂ ((m : ℚ)⁻¹ • a))) (jR (archimedeanEmbeddingVector₂ ((m : ℚ)⁻¹ • b))) = (N : ℝ) / m := by
    have e0 : ∀ A B : Fin c.D.g → ℂ, E (m • A) (m • B) = (m : ℝ) * m * E A B := fun A B => by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul]; ring
    rw [← ja a, ← ja b, e0] at hN
    rw [eq_div_iff hmR, ← hN]; ring
  rw [e1, e2] at w
  have eq1 : ∀ r : RatModInt, (ζ (Multiplicative.ofAdd (u r)) : ℂ) = 1 ↔ r = 0 := fun r => by
    rw [Units.val_eq_one, ← map_one ζ, hζ.eq_iff, ofAdd_eq_one, u.map_eq_zero_iff]
  rw [← eq1, w]
theorem formEq (hZ' : UniformisedCompactification.IsNeg Z) (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e)
    (hJ : ∀ v, jR (fun w => FrameComplexStructure₄ Z w *ᵥ v w) = -(I • jR v))
    (mem : ∀ y, jR (archimedeanEmbeddingVector₂ y) ∈ Γ ↔ twistedRationalEmbedding c x y ∈ c.D.Λ)
    (eta : ∀ y, p.μ.η (twistedRationalEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector₂ y))) {s : ℝ} (hs : s = 1 ∨ s = -1) {E}
    (rf : UnitarySimilitudeShimura.RForm Γ E) (pe : UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E) :
    ∃ q₀ : ℚ, 0 < q₀ ∧ ∀ y y', E (jR (archimedeanEmbeddingVector₂ y)) (jR (archimedeanEmbeddingVector₂ y')) = ((q₀ * trS c y y' : ℚ) : ℝ) := by
  obtain ⟨ζ, hζ, hz⟩ := UniformisationExists₃.exists_weil_pairing_eq_exp_riemannForm c p h pe
  obtain ⟨q₀, u, hq, hu⟩ := UnIff.form_split c x
  obtain ⟨B, hB⟩ : ∃ B : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] ℝ,
    ∀ a b, B a b = E (jR a) (jR b) := ⟨E.compl₁₂ jR.toLinearMap jR.toLinearMap, fun _ _ => rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] ℝ,
    ∀ a b, T a b = q₀ * UnIff.archimedeanRiemannForm c a b := ⟨(q₀ : ℝ) • UnIff.archimedeanRiemannForm c, fun _ _ => rfl⟩
  have hT : ∀ y y', T (archimedeanEmbeddingVector₂ y) (archimedeanEmbeddingVector₂ y') = ((q₀ * trS c y y' : ℚ) : ℝ) := fun y y' => by
    rw [hT', ← traceForm_cast_real]; push_cast; ring
  have sq : ∀ a b : UnitaryLift.EvenUnitaryIndex 2 → F, B (archimedeanEmbeddingVector₂ a) (archimedeanEmbeddingVector₂ b) ^ 2 = T (archimedeanEmbeddingVector₂ a) (archimedeanEmbeddingVector₂ b) ^ 2 := fun a b => by
    obtain ⟨n, hn, ha⟩ := UnIff.torsion_exists_nsmul_mem_adelicPointLattice c x a
    obtain ⟨n', hn', hb⟩ := UnIff.torsion_exists_nsmul_mem_adelicPointLattice c x b
    have := latSq h eta hs rf (u := u) hu hζ hz ((mem _).2 ha) ((mem _).2 hb)
    rw [← hT, ← hB, infinitePlaceEmbedding_nsmul, infinitePlaceEmbedding_nsmul] at this
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_pow] at this
    have h0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')
    have h1 : (n' : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hn'.ne')
    exact mul_left_cancel₀ h0 (mul_left_cancel₀ h1 this)
  have fin : B = T := by
    refine (sq_emb B T sq).resolve_right fun e1 => ?_
    have hY : (fun _ _ => 1 : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≠ 0 := by
      obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
      intro h0
      exact one_ne_zero (congrFun (congrFun h0 w) (Sum.inl 0))
    have pos := UnIff.archimedeanRiemannForm_pos hZ' c hY
    have pos2 := rf.2 _ ((map_ne_zero_iff _ jR.injective).2 hY)
    have e3 : I • jR (fun _ _ => 1) = jR (-(UnIff.frameComplexStructure Z (fun _ _ => 1))) := by
      rw [map_neg]; exact (neg_eq_iff_eq_neg.2 (hJ _)).symm
    rw [e3, ← hB, e1, LinearMap.neg_apply, LinearMap.neg_apply, hT'] at pos2
    have : (0 : ℝ) < q₀ := by exact_mod_cast hq
    have := mul_pos this pos
    linarith
  exact ⟨q₀, hq, fun y y' => by rw [← hB, fin, hT]⟩
end Pres
namespace Pres
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.PeriodMap₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC}
  {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {θ : Hom p.X o.X} {x : GUa F} {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)}
  {jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)} {d : o.X.Lie} {ex : d.V →+ o.X.P ℂ}
  {K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] d.V}
theorem presentationEmbedding_smul (x : GUa F) (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex 2 → F) :
    twistedRationalEmbedding c x (((c.eO b : 𝓞 F) : F) • y) = b • twistedRationalEmbedding c x y := by
  apply c.eV.injective
  rw [c.eV_lin]
  simp only [twistedRationalEmbedding, AddEquiv.apply_symm_apply, UnIff.rationalToAdelicVector_smul, mulVec_smul]
theorem weilField (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e) (mem : ∀ y, jR (archimedeanEmbeddingVector₂ y) ∈ Γ ↔ twistedRationalEmbedding c x y ∈ c.D.Λ)
    (hη : ∀ y, p.μ.η (twistedRationalEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector₂ y))) {s : ℝ} {t₀ : ℚ} (ht₀ : (t₀ : ℝ) = s) {E}
    (pe : UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E) {q₀ : ℚ}
    (hEq : ∀ y y', E (jR (archimedeanEmbeddingVector₂ y)) (jR (archimedeanEmbeddingVector₂ y')) = ((q₀ * trS c y y' : ℚ) : ℝ))
    (h3 : LocallyIsomorphicOnBase p.X (pb (Hom.m θ) o.u.pol) (tp p.L i.t))
    (hK : ∀ y, ex (K (archimedeanEmbeddingVector₂ y)) = Hom.app θ _ (p.μ.η (twistedRationalEmbedding c x y))) (m : ℕ) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) (hm : 0 < m)
    (hy : m • twistedRationalEmbedding c x y ∈ c.D.Λ) (hy' : m • twistedRationalEmbedding c x y' ∈ c.D.Λ) :
    UnitaryShimuraModels.Lvc.W o.X o.u.pol m (ex (K (archimedeanEmbeddingVector₂ y))) (ex (K (archimedeanEmbeddingVector₂ y')))
      (Complex.exp (2 * π * I * ((m * (t₀ * i.t * q₀ * trS c y y') : ℚ) : ℂ))) := by
  have ht : 0 < i.t := by have := i.ht; omega
  have mm : ∀ {y : UnitaryLift.EvenUnitaryIndex 2 → F}, m • twistedRationalEmbedding c x y ∈ c.D.Λ → jR (archimedeanEmbeddingVector₂ (m • y)) ∈ Γ := fun {y} e0 =>
    (mem _).2 (by rw [presentationEmbedding_nsmul]; exact e0)
  have W0 := weilPairing_tensorPower₂ h p.inv pe hm ht (mm hy) (mm hy')
  have e1 : ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, pt h ((m : ℂ)⁻¹ • jR (archimedeanEmbeddingVector₂ (m • y))) = p.μ.η (twistedRationalEmbedding c x y) := fun y => by
    rw [j_nat, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul, hη]
  rw [e1, e1] at W0
  have tor : ∀ {y : UnitaryLift.EvenUnitaryIndex 2 → F}, m • twistedRationalEmbedding c x y ∈ c.D.Λ → m • p.μ.η (twistedRationalEmbedding c x y) = 0 := fun e0 => by
    rw [← map_nsmul]; exact (p.μ.ker _).2 e0
  have W1 := W_tr θ (invertible_tensorPower p.inv _) o.u.pol_isInvertible h3 hm (tor hy) (tor hy') W0
  have e2 : s * (i.t * E (jR (archimedeanEmbeddingVector₂ (m • y))) (jR (archimedeanEmbeddingVector₂ (m • y')))) / m =
      ((m * (t₀ * i.t * q₀ * trS c y y') : ℚ) : ℝ) := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have a1 : ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, m • y = (m : ℚ) • y := fun y => (Nat.cast_smul_eq_nsmul ℚ m y).symm
    rw [hEq, a1, a1, traceForm_smul_smul, ← ht₀]
    push_cast
    field_simp
  rw [e2, Complex.ofReal_ratCast] at W1
  rw [hK, hK]
  exact W1
set_option maxHeartbeats 1000000 in
theorem bijective_differential_and_exp_eq {dp : p.X.Lie} {ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)} {Dt : dp.V →ₗ[ℂ] d.V} (h1 : IsIso (Hom.m θ))
    (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e) (l : IsLieDifferentialOfUniformization dp Γ e ℓ) (hD : Lie.IsDifferentialOf dp d θ Dt) (hE : IsExp o.X d ex) :
    Function.Bijective Dt ∧ ∀ v, ex (Dt v) = Hom.app θ _ (pt h (ℓ v)) := by
  have hexp : IsExp p.X dp ((pt h).comp ℓ.toLinearMap.toAddMonoidHom) := ⟨Γ, e, ℓ, h, l, fun v => pt_val h _⟩
  have hT : ∀ v, ex (Dt v) = Hom.app θ _ (pt h (ℓ v)) := exp_app hexp hE hD
  have hinj : Function.Injective Dt := (injective_iff_map_eq_zero Dt).2 fun v hv => exp_zero hexp fun n hn =>
    app_inj θ h1 (by
      have := hT ((n : ℂ)⁻¹ • v)
      rw [map_smul, hv, smul_zero, map_zero] at this
      exact this.symm)
  refine ⟨⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩, hT⟩
  obtain ⟨_, _, ℓ', _⟩ := hE
  rw [ℓ.finrank_eq, ℓ'.finrank_eq]
end Pres
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.PeriodMap₃ in
set_option maxHeartbeats 1000000 in
theorem presJ_of (un0 : DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) (ent : MiddleDegreeVanishing.SG.Entry) : UniformisationPresentation := by
  obtain ⟨s, hs, un1, -⟩ := un
  obtain ⟨t₀, ht₀, ht₁⟩ : ∃ t : ℚ, (t : ℝ) = s ∧ t ≠ 0 := by
    rcases hs with rfl | rfl
    · exact ⟨1, by simp, one_ne_zero⟩
    · exact ⟨-1, by simp, by simp⟩
  refine ⟨t₀, ht₁, ?_⟩
  intro F _ _ _ c i p o θ Z x Γ e jR dp ℓ d Dt ex hZ hv h hJ mem all heta l hD hE
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  obtain ⟨⟨hinj, hsurj⟩, hT⟩ := Pres.bijective_differential_and_exp_eq h1 h l hD hE
  have hη : ∀ y, p.μ.η (twistedRationalEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector₂ y)) := fun y => Subtype.ext ((heta y).trans (pt_val h _).symm)
  obtain ⟨K, hKd⟩ : ∃ K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] d.V, ∀ u, K u = Dt (ℓ.symm (jR u)) :=
    ⟨(Dt.restrictScalars ℝ) ∘ₗ (ℓ.symm.toLinearMap.restrictScalars ℝ) ∘ₗ jR.toLinearMap, fun _ => rfl⟩
  have hK : ∀ y, ex (K (archimedeanEmbeddingVector₂ y)) = Hom.app θ _ (p.μ.η (twistedRationalEmbedding c x y)) := fun y => by
    rw [hKd, hT, hη, ℓ.apply_symm_apply]
  have hker : ∀ y, ex (K (archimedeanEmbeddingVector₂ y)) = 0 ↔ twistedRationalEmbedding c x y ∈ c.D.Λ := fun y => by
    rw [hK]
    exact ⟨fun e0 => (p.μ.ker _).1 (app_inj θ h1 e0), fun e0 => by rw [(p.μ.ker _).2 e0, map_zero]⟩
  have hpt : ∀ {y} {v : c.D.V}, twistedRationalEmbedding c x y - v ∈ c.D.Λ → p.μ.η (twistedRationalEmbedding c x y) = p.μ.η v := fun {y v} e0 =>
    sub_eq_zero.1 (by rw [← map_sub]; exact (p.μ.ker _).2 e0)
  have sp : spm (algebraMap ℂ ℂ) = 𝟙 (Sp ℂ) := id_comp_id_eq_specMap_algebraMap.symm.trans (Category.id_comp _)
  obtain ⟨E, rf, pe⟩ := UniformisationExists₃.exists_riemannForm₂ c p h un0 hs un1 ent
  obtain ⟨q₀, hq, hEq⟩ := Pres.formEq hZ h hJ mem hη hs rf pe
  have ht : 0 < i.t := by have := i.ht; omega
  refine ⟨K, t₀ * i.t * q₀, ?_, ⟨hE, ⟨fun a b e0 => ?_, fun v => ?_⟩, hker, fun v hv => ?_, fun b y => ?_, fun j y e0 => ?_,
    fun s y e0 => ?_, fun m y y' hm hy hy' => ?_⟩, hKd⟩
  · rw [show t₀ * i.t * q₀ * t₀ = t₀ * t₀ * (i.t * q₀) by ring]
    exact mul_pos (mul_self_pos.2 ht₁) (mul_pos (by exact_mod_cast ht) hq)
  · rw [hKd, hKd] at e0
    exact jR.injective (ℓ.symm.injective (hinj e0))
  · obtain ⟨w, rfl⟩ := hsurj v
    exact ⟨jR.symm (ℓ w), by rw [hKd]; simp⟩
  · obtain ⟨w, rfl⟩ := hsurj v
    rw [hT] at hv
    obtain ⟨y, hy⟩ := all _ ((pt_zero h).1 (app_inj θ h1 hv))
    exact ⟨y, by rw [hKd, hy, ℓ.symm_apply_apply]⟩
  · show ex (K (archimedeanEmbeddingVector₂ (((c.eO b : 𝓞 F) : F) • y))) = _
    rw [hK, hK, Pres.presentationEmbedding_smul, p.μ.lin, orderActionOnPoints, orderActionOnPoints, ← Hom.comp_app, ← Hom.comp_app, h2 b]
  · rw [hK, Hom.app_val, hpt e0, h4 j, sp, Category.id_comp]
  · rw [hK, Hom.app_val, hpt e0, h5 s, sp, Category.id_comp]
  · exact Pres.weilField h mem hη ht₀ pe hEq h3 hK m y y' hm hy hy'
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS in
theorem presOf_of (un0 : DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) (ent : MiddleDegreeVanishing.SG.Entry) : PresOf := by
  obtain ⟨s, hs, H⟩ := presJ_of un0 un ent
  refine ⟨s, hs, ?_⟩
  intro F _ _ _ c i p o Z x d ex hZ hU hv hE
  obtain ⟨Γ, e, jR, h, hJ, mem, all, heta⟩ := hU
  obtain ⟨θ, hθ⟩ := hv
  obtain ⟨dp, -, -, -⟩ := p.kott
  obtain ⟨ℓ, l⟩ := un0.1 _ p.X dp Γ e h
  obtain ⟨Dt, hD, -⟩ := lieD_holds ℂ _ _ p.X o.X dp d θ
  obtain ⟨K, q, h0, hP, hK⟩ := H F c i p o θ Z x Γ e jR dp ℓ d Dt ex hZ hθ h hJ mem all heta l hD hE
  refine ⟨K, q, h0, hP, fun u => ?_⟩
  rw [hK, hK, hJ, map_neg, map_neg, map_smul, map_smul]
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem presJ : UniformisationPresentation := presJ_of UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un SG.Done.entry
theorem presOf : PresOf := presOf_of UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un SG.Done.entry
end MiddleDegreeVanishing
end
end
