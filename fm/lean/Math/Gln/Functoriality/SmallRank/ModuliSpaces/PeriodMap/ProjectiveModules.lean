import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
section
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃.PeriodNormalisation

theorem _root_.UnitaryShimuraModels.PeriodMap₃.projective_free_after_localisation : FreeLoc := by
  intro T _ V _ _ _ _ g σ hg
  let P : Ideal T := RingHom.ker σ
  have : P.IsPrime := RingHom.ker_isPrime σ
  let 𝔭 : PrimeSpectrum T := ⟨P, inferInstance⟩
  have : Module.FinitePresentation T V := Module.finitePresentation_of_projective T V
  let f₀ := LocalizedModule.mkLinearMap P.primeCompl V
  have hfree : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl V) :=
    Module.freeLocus_eq_univ (R := T) (M := V) ▸ (Set.mem_univ 𝔭 : 𝔭 ∈ Set.univ) |> Module.mem_freeLocus.1
  have hfin : Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl V) :=
    Module.Finite.of_isLocalizedModule P.primeCompl (Rₚ := Localization.AtPrime P) f₀
  have hrk : Module.finrank (Localization.AtPrime P) (LocalizedModule P.primeCompl V) = g := hg 𝔭
  let b₀ : Module.Basis (Fin g) (Localization.AtPrime P) (LocalizedModule P.primeCompl V) :=
    Module.finBasisOfFinrankEq _ _ hrk
  obtain ⟨r, hr, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    P.primeCompl f₀ (Localization.AtPrime P) b₀
  refine ⟨r, fun h => hr (RingHom.mem_ker.2 h), ⟨b'.map ?_⟩⟩
  exact (LocalizedModule.isBaseChange (Submonoid.powers r) V).equiv.symm ≪≫ₗ LinearEquiv.refl _ _
end UnitaryShimuraModels.PeriodMap₃.PeriodNormalisation
end
end
section
open Metric
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃.PeriodNormalisation

theorem _root_.UnitaryShimuraModels.PeriodMap₃.shrink_holds : Shrink := by
  intro T _ _ n σ₀ c₀ r hr hle
  refine ⟨⟨r, hr, c₀.σ, c₀.ctr, fun s => (c₀.hol s).mono (ball_subset_ball hle),
    c₀.inj.mono (ball_subset_ball hle), ?_, ?_⟩, rfl, rfl⟩
  · obtain ⟨t, ht⟩ := c₀.crd
    exact ⟨t, fun z hz i => ht z (ball_subset_ball hle hz) i⟩
  · intro r' hr'
    obtain ⟨S, ε, hε, h⟩ := c₀.nhd (min r r') (lt_min hr hr')
    refine ⟨S, ε, hε, fun σ' hσ' => ?_⟩
    obtain ⟨z, hz, e⟩ := h σ' hσ'
    exact ⟨z, ball_subset_ball (min_le_right _ _) hz, e⟩

section
variable {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Algebra T T']
  [IsScalarTower ℂ T T'] (f : T) [IsLocalization.Away f T']

def extA (τ : T →ₐ[ℂ] ℂ) (h : τ f ≠ 0) : T' →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := τ) (S := T') (by
    rintro ⟨_, k, rfl⟩
    exact by simpa using isUnit_iff_ne_zero.2 (pow_ne_zero k h))

theorem localisationExtension_algebraMap (τ : T →ₐ[ℂ] ℂ) (h : τ f ≠ 0) (t : T) : extA (T' := T') f τ h (algebraMap T T' t) = τ t := by
  simp [extA]

theorem localisationExtension_unique (τ : T →ₐ[ℂ] ℂ) (h : τ f ≠ 0) (τ' : T' →ₐ[ℂ] ℂ)
    (e : ∀ t, τ' (algebraMap T T' t) = τ t) : extA (T' := T') f τ h = τ' := by
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun t => ?_)
  simp [localisationExtension_algebraMap, e]

theorem localisationExtension_eq_div (s' : T') : ∃ (a : T) (k : ℕ), ∀ (τ : T →ₐ[ℂ] ℂ) (h : τ f ≠ 0),
    extA (T' := T') f τ h s' = τ a * (τ f ^ k)⁻¹ := by
  obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj (S := T') f s'
  refine ⟨a, k, fun τ h => ?_⟩
  have h1 := congrArg (extA (T' := T') f τ h) hk
  rw [map_mul, map_pow, localisationExtension_algebraMap, localisationExtension_algebraMap] at h1
  rw [← h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k h), mul_one]

end

theorem _root_.UnitaryShimuraModels.PeriodMap₃.chart_localisation_holds : ChartLoc := by
  intro T T' _ _ _ _ _ _ f _ n σ₀ σ₀' hσ c c'
  have hf0 : σ₀ f ≠ 0 := by
    rw [← hσ f]
    exact ((IsLocalization.Away.algebraMap_isUnit f).map σ₀').ne_zero
  have hcf : ContinuousAt (fun z => c.σ z f) 0 :=
    ((c.hol f).differentiableAt (ball_mem_nhds _ c.pos)).continuousAt
  have hc0 : c.σ 0 f ≠ 0 := by rw [c.ctr]; exact hf0
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hcf.eventually_ne hc0)
  set r₀ := min c.r ρ with hr₀
  have hr₀p : 0 < r₀ := lt_min c.pos hρ
  have hne : ∀ z ∈ ball (0 : Fin n → ℂ) r₀, c.σ z f ≠ 0 := fun z hz =>
    hb z (ball_subset_ball (min_le_right _ _) hz)
  have hsub : ball (0 : Fin n → ℂ) r₀ ⊆ ball 0 c.r := ball_subset_ball (min_le_left _ _)
  have h00 : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r₀ := mem_ball_self hr₀p
  let E : (Fin n → ℂ) → (T' →ₐ[ℂ] ℂ) := fun z =>
    if h : c.σ z f ≠ 0 then extA f (c.σ z) h else σ₀'
  have hE : ∀ z (h : z ∈ ball (0 : Fin n → ℂ) r₀) t, E z (algebraMap T T' t) = c.σ z t := fun z h t => by
    simp only [E, dif_pos (hne z h)]
    exact localisationExtension_algebraMap _ _ _ _
  have hE0 : E 0 = σ₀' := by
    simp only [E, dif_pos hc0]
    exact localisationExtension_unique _ _ _ _ fun t => by rw [hσ, c.ctr]
  have hEd : ∀ s', DifferentiableOn ℂ (fun z => E z s') (ball 0 r₀) := fun s' => by
    obtain ⟨a, k, h⟩ := localisationExtension_eq_div (T' := T') f s'
    refine ((((c.hol a).mono hsub).mul ((((c.hol f).mono hsub).pow k).inv fun z hz =>
      pow_ne_zero k (hne z hz)))).congr fun z hz => ?_
    simp only [E, dif_pos (hne z hz)]
    simpa using h (c.σ z) (hne z hz)
  obtain ⟨S, ε, hε, hS⟩ := c'.nhd c'.r c'.pos
  have hEv : ∀ᶠ z in nhds (0 : Fin n → ℂ), ∀ s ∈ S, ‖E z s - σ₀' s‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro s _
    have hc : ContinuousAt (fun z => E z s) 0 :=
      ((hEd s).differentiableAt (ball_mem_nhds _ hr₀p)).continuousAt
    have : Filter.Tendsto (fun z => E z s) (nhds 0) (nhds (σ₀' s)) := by
      have := hc.tendsto
      rwa [hE0] at this
    have h2 := (Metric.tendsto_nhds.1 this) ε hε
    simpa [dist_eq_norm] using h2
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.1 hEv
  set r₁ := min r₀ ρ₂ with hr₁
  have hr₁p : 0 < r₁ := lt_min hr₀p hρ₂
  have hsub₁ : ball (0 : Fin n → ℂ) r₁ ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  obtain ⟨c₁, e₁, e₂⟩ := shrink_holds T n σ₀ c r₁ hr₁p ((min_le_left _ _).trans (min_le_left _ _))
  have hw : ∀ z ∈ ball (0 : Fin n → ℂ) r₁, ∃ w ∈ ball (0 : Fin n → ℂ) c'.r, c'.σ w = E z := fun z hz => by
    obtain ⟨w, hw, e⟩ := hS (E z) (hb₂ z (ball_subset_ball (min_le_right _ _) hz))
    exact ⟨w, ball_subset_ball (min_le_left _ _) hw, e⟩
  choose! w hwb hwe using hw
  obtain ⟨t', ht'⟩ := c'.crd
  refine ⟨c₁, w, ?_, ?_⟩
  · rw [e₁]
    refine differentiableOn_pi.2 fun i => ?_
    refine (((hEd (t' i)).mono hsub₁).sub_const (σ₀' (t' i))).congr fun z hz => ?_
    have := ht' (w z) (hwb z hz) i
    rw [hwe z hz] at this
    rw [this]
    ring
  · intro z hz
    rw [e₁] at hz
    refine ⟨hwb z hz, fun t => ?_⟩
    rw [hwe z hz, hE z (hsub₁ hz), e₂]
end UnitaryShimuraModels.PeriodMap₃.PeriodNormalisation
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting}
def embeddingAddHom₂ (x : FiniteAdelicUnitGroupData c) : c.B →+ c.D.V where
  toFun := emb c x
  map_zero' := by simp [emb, TensorProduct.tmul_zero]
  map_add' y y' := by simp [emb, TensorProduct.tmul_add, mul_add]
theorem embeddingAddHom_apply₂ (x : FiniteAdelicUnitGroupData c) (y : c.B) : embeddingAddHom₂ x y = emb c x y := rfl
theorem eV_emb (x : FiniteAdelicUnitGroupData c) (y : c.B) : c.b.eV (emb c x y) = (x⁻¹).val * (1 ⊗ₜ[c.k] y) := by
  simp [emb]
theorem smul_emb {x x' : FiniteAdelicUnitGroupData c} {γ : c.Bˣ} {δ₀ : c.D.G}
    (h : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x' * (c.b.eG δ₀).1) (y : c.B) : δ₀ • emb c x y = emb c x' (γ * y) := by
  apply c.b.eV.injective
  rw [c.b.groupEquiv_smul, eV_emb, eV_emb]
  have h1 : ((c.b.eG δ₀).1 : FiniteAdelicUnitGroupData c) * x⁻¹ = x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]
  have h2 := congrArg Units.val h1
  rw [Units.val_mul, Units.val_mul] at h2
  rw [← mul_assoc, h2, mul_assoc]
  congr 1
  show (1 ⊗ₜ[c.k] (γ : c.B)) * (1 ⊗ₜ[c.k] y) = _
  simp
variable (c) in
abbrev rB (t : ℚ) : c.B := algebraMap c.k c.B (t : c.k)
theorem rationalTrace_map_add (y y' : c.B) : trQ c.k (y + y') = trQ c.k y + trQ c.k y' := by
  have h : LinearMap.mulLeft c.k (y + y') = LinearMap.mulLeft c.k y + LinearMap.mulLeft c.k y' := by
    ext z; simp [add_mul]
  simp only [trQ]
  rw [h, map_add, map_add]
theorem rationalTrace_ratScalar_mul (t : ℚ) (y : c.B) : trQ c.k (rB c t * y) = t * trQ c.k y := by
  have h : LinearMap.mulLeft c.k (rB c t * y) = (t : c.k) • LinearMap.mulLeft c.k y := by
    ext z; simp [Algebra.smul_def]
  have h2 : ((t : c.k) * LinearMap.trace c.k c.B (LinearMap.mulLeft c.k y)) =
      t • LinearMap.trace c.k c.B (LinearMap.mulLeft c.k y) := by
    rw [Rat.smul_def]
  simp only [trQ]
  rw [h, map_smul, smul_eq_mul, h2, map_smul, smul_eq_mul]
theorem rationalTrace_map_one_ne_zero : trQ c.k (1 : c.B) ≠ 0 := by
  have h : LinearMap.mulLeft c.k (1 : c.B) = LinearMap.id := by ext z; simp
  have h2 : ((Module.finrank c.k c.B : ℕ) : c.k) = algebraMap ℚ c.k (Module.finrank c.k c.B : ℕ) := by simp
  simp only [trQ]
  rw [h, LinearMap.trace_id, h2, Algebra.trace_algebraMap]
  have h3 : 0 < Module.finrank c.k c.B := Module.finrank_pos
  have h4 : 0 < Module.finrank ℚ c.k := Module.finrank_pos
  simp; omega
theorem star_ratScalar₂ (t : ℚ) : star (rB c t) = rB c t := by
  have h : star (t : c.k) = (t : c.k) := map_ratCast (starRingEnd c.k) t
  rw [rB, Algebra.algebraMap_eq_smul_one, star_smul, star_one, h]
theorem frm_add_left (β y z y' : c.B) : frm c β (y + z) y' = frm c β y y' + frm c β z y' := by
  simp [frm, add_mul, mul_add, rationalTrace_map_add]
theorem frm_add_right (β y z y' : c.B) : frm c β y' (y + z) = frm c β y' y + frm c β y' z := by
  simp [frm, mul_add, rationalTrace_map_add]
theorem traceForm_ratScalar_mul_left₂ (β y y' : c.B) (t : ℚ) : frm c β (rB c t * y) y' = t * frm c β y y' := by
  have : algebraMap c.k c.B c.b.ξ * (star (rB c t * y) * β * y') =
      rB c t * (algebraMap c.k c.B c.b.ξ * (star y * β * y')) := by
    rw [star_mul, star_ratScalar₂, ← Algebra.commutes (t : c.k) (star y)]
    simp only [← mul_assoc]
    rw [← Algebra.commutes (t : c.k) (algebraMap c.k c.B c.b.ξ)]
  rw [frm, this, rationalTrace_ratScalar_mul, frm]
theorem traceForm_ratScalar_mul_right₂ (β y y' : c.B) (t : ℚ) : frm c β y (rB c t * y') = t * frm c β y y' := by
  have : algebraMap c.k c.B c.b.ξ * (star y * β * (rB c t * y')) =
      rB c t * (algebraMap c.k c.B c.b.ξ * (star y * β * y')) := by
    rw [← mul_assoc (star y * β), ← Algebra.commutes (t : c.k) (star y * β), mul_assoc _ _ y']
    simp only [← mul_assoc]
    congr 2
    rw [← map_mul, ← map_mul, mul_comm]
  rw [frm, this, rationalTrace_ratScalar_mul, frm]
theorem frm_scale (r : ℚ) (β' γ y y' : c.B) :
    frm c (algebraMap c.k c.B r * (star γ * β' * γ)) y y' = r * frm c β' (γ * y) (γ * y') := by
  have : algebraMap c.k c.B c.b.ξ * (star y * (algebraMap c.k c.B r * (star γ * β' * γ)) * y') =
      rB c r * (algebraMap c.k c.B c.b.ξ * (star (γ * y) * β' * (γ * y'))) := by
    rw [star_mul, ← mul_assoc (star y), ← Algebra.commutes (r : c.k) (star y)]
    simp only [← mul_assoc]
    rw [← map_mul, mul_comm c.b.ξ, map_mul]
  rw [frm, this, rationalTrace_ratScalar_mul, frm]
end UnitaryShimuraModels.PeriodMap₃
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
theorem nsmul_smul_comm₂ {c : UnitaryAlgebraSetting} (δ : c.D.G) (m : ℕ) (w : c.D.V) : m • δ • w = δ • m • w :=
  (map_nsmul (DistribSMul.toAddMonoidHom c.D.V δ) m w).symm
theorem presentationTransport_holds₂ : PresentationTransport := by
  intro c i O d ex β β' x x' J' q' γ r h P
  obtain ⟨hr, hβ, δ, hδ, hx⟩ := h
  rw [Br.K, Subgroup.mem_map] at hδ
  obtain ⟨δ₀, hK, rfl⟩ := hδ
  have hs : ∀ y, δ₀ • emb c x y = emb c x' (γ * y) := smul_emb hx
  have hL := hK.1
  have hbar : ∀ y, δ₀ • emb c x ((γ⁻¹ : c.Bˣ) * y) = emb c x' y := fun y => by
    rw [hs]; simp
  have hm : ∀ (m : ℕ) y, m • emb c x y ∈ c.D.Λ → m • emb c x' (γ * y) ∈ c.D.Λ := fun m y h => by
    rw [← hs, nsmul_smul_comm₂]; exact (hL _).2 h
  subst hβ
  refine { exp := P.exp, lat := ⟨?_, div_ne_zero P.lat.ne hr.ne', ?_⟩, inj := ?_, ker := ?_, onto := ?_, lin := ?_,
           P := ?_, Q := ?_, weil := ?_ }
  · intro w
    obtain ⟨y, hy⟩ := P.lat.dens (δ₀ • w)
    refine ⟨(γ⁻¹ : c.Bˣ) * y, ?_⟩
    rw [← hL, smul_sub, hbar]; exact hy
  · intro y y' h1 h2
    obtain ⟨n, hn⟩ := P.lat.int (γ * y) (γ * y') (by rw [← hs]; exact (hL _).2 h1) (by rw [← hs]; exact (hL _).2 h2)
    refine ⟨n, ?_⟩
    rw [frm_scale, ← hn]; field_simp
  · intro y y' h
    exact mul_left_cancel₀ (Units.ne_zero γ) (P.inj h)
  · intro y
    show ex (J' (γ * y)) = 0 ↔ _
    rw [P.ker, ← hs, hL]
  · intro v hv
    obtain ⟨y, rfl⟩ := P.onto v hv
    exact ⟨(γ⁻¹ : c.Bˣ) * y, by simp⟩
  · intro b y
    show ex (J' (γ * (y * _))) = orderActionOnPoints _ _ (ex (J' (γ * y)))
    rw [← mul_assoc]; exact P.lin b _
  · intro j y h
    refine P.P j (γ * y) ?_
    rw [← hs]
    have := c.D.Λ.add_mem ((hL _).2 h) (hK.2.1 j)
    rwa [smul_sub, sub_add_sub_cancel] at this
  · intro s y h
    refine P.Q s (γ * y) ?_
    rw [← hs]
    have := c.D.Λ.add_mem ((hL _).2 h) (hK.2.2 s)
    rwa [smul_sub, sub_add_sub_cancel] at this
  · intro m y y' hm0 h1 h2
    have := P.weil m (γ * y) (γ * y') hm0 (hm m y h1) (hm m y' h2)
    have heq : q' / r * frm c (algebraMap c.k c.B r * (star (γ : c.B) * β' * γ)) y y' =
        q' * frm c β' (γ * y) (γ * y') := by
      rw [frm_scale]; field_simp
    rw [heq]; exact this
end UnitaryShimuraModels.PeriodMap₃
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting}
theorem ring_core {R : Type} [Ring R] {X X' Xi dX dX' dXi G dG b b' n n' ρ : R}
    (h1 : ∀ y, n' * y = y * n') (h2 : ∀ y, ρ * y = y * ρ) (s : dX * b * X = n) (s' : dX' * b' * X' = n')
    (i1 : X' * Xi = 1) (i2 : dXi * dX' = 1) (w : b = ρ * (dG * b' * G)) :
    (n' * ρ) * ((dX * (dG * dXi)) * (Xi * G * X)) = n := by
  have e : n' * (dXi * Xi) = b' := by
    rw [← mul_assoc, h1, mul_assoc, ← s']
    calc dXi * (dX' * b' * X' * Xi) = (dXi * dX') * b' * (X' * Xi) := by simp only [mul_assoc]
      _ = b' := by rw [i1, i2, one_mul, mul_one]
  have e3 : ∀ T, n' * ((dX * dG) * T * (G * X)) = (dX * dG) * (n' * T) * (G * X) := fun T =>
    calc n' * ((dX * dG) * T * (G * X)) = (n' * (dX * dG)) * T * (G * X) := by simp only [mul_assoc]
      _ = ((dX * dG) * n') * T * (G * X) := by rw [h1]
      _ = _ := by simp only [mul_assoc]
  calc (n' * ρ) * ((dX * (dG * dXi)) * (Xi * G * X))
      = (ρ * n') * ((dX * dG) * (dXi * Xi) * (G * X)) := by rw [h2 n']; simp only [mul_assoc]
    _ = ρ * (n' * ((dX * dG) * (dXi * Xi) * (G * X))) := mul_assoc _ _ _
    _ = ρ * ((dX * dG) * b' * (G * X)) := by rw [e3, e]
    _ = (ρ * dX) * (dG * b' * G) * X := by simp only [mul_assoc]
    _ = dX * (ρ * (dG * b' * G)) * X := by rw [h2 dX]; simp only [mul_assoc]
    _ = n := by rw [← w, s]
def ratToRatAdele (c : UnitaryAlgebraSetting) : ℚ →+* UnitarySimilitudeShimura.RationalFiniteAdeles c.k :=
  ((algebraMap c.k (Ad c.k)).comp (algebraMap ℚ c.k)).codRestrict (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)
    (fun t => Subring.le_topologicalClosure _ ⟨t, rfl⟩)
theorem one_tmul_rat (r : ℚ) (w : c.B) :
    (1 : Ad c.k) ⊗ₜ[c.k] (algebraMap c.k c.B r * w) = (((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * (1 ⊗ₜ[c.k] w) := by
  have h : ((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) = ((r : c.k)) • (1 : Ad c.k) := by
    show algebraMap c.k (Ad c.k) (algebraMap ℚ c.k r) = _
    rw [Algebra.algebraMap_eq_smul_one]; simp
  rw [h, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← Algebra.smul_def, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
theorem sim_h {β β' : c.B} {x x' : FiniteAdelicUnitGroupData c} {ν ν' : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ} (γ : c.Bˣ) (r : ℚ) (hr : 0 < r)
    (hβ : β = algebraMap c.k c.B r * (star (γ : c.B) * β' * γ))
    (sx : UnitarySimilitudeShimura.Sim c.C β x ν) (sx' : UnitarySimilitudeShimura.Sim c.C β' x' ν') :
    ∃ v, UnitarySimilitudeShimura.Sim c.C (1 : c.B) (x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x) v := by
  set rU : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ := Units.map (ratToRatAdele c).toMonoidHom (Units.mk0 r hr.ne') with hrU
  set t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ := ν' * rU with ht
  refine ⟨t⁻¹ * ν, ?_⟩
  have i2 : dag c.B (adc c.C) (x'⁻¹).val * dag c.B (adc c.C) x'.val = 1 := by
    rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have hG : dag c.B (adc c.C) ((1 : Ad c.k) ⊗ₜ[c.k] (γ : c.B)) = 1 ⊗ₜ[c.k] star (γ : c.B) := by
    rw [dagger_tmul₂]; simp [adc]
  have w : (1 : Ad c.k) ⊗ₜ[c.k] β = (((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) *
      (dag c.B (adc c.C) (1 ⊗ₜ[c.k] (γ : c.B)) * (1 ⊗ₜ[c.k] β') * (1 ⊗ₜ[c.k] (γ : c.B))) := by
    rw [hG, hβ, one_tmul_rat]
    simp
  have key := ring_core (X := x.val) (Xi := (x'⁻¹).val) (G := (1 : Ad c.k) ⊗ₜ[c.k] (γ : c.B))
    (fun y => UnitarySimilitudeShimura.cen _ y) (fun y => UnitarySimilitudeShimura.cen _ y) sx sx' (Units.mul_inv x') i2 w
  have hH : (x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x : FiniteAdelicUnitGroupData c).val = (x'⁻¹).val * (1 ⊗ₜ[c.k] (γ : c.B)) * x.val := rfl
  have hrU' : (((rU : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) = ((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) := rfl
  have ht' : ((((t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) =
      (((ν' : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * (((ratToRatAdele c r : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← hrU', ← Subring.coe_mul, ← Units.val_mul]
  rw [← ht'] at key
  have hinv : (((((t⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ)) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) *
      ((((t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Subring.coe_mul, ← Units.val_mul]
    simp [Algebra.TensorProduct.one_def]
  unfold UnitarySimilitudeShimura.Sim
  rw [hH, ← Algebra.TensorProduct.one_def, mul_one, adjointInvolution_mul, adjointInvolution_mul]
  have e3 : ∀ E, ((((t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * E = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B) →
      E = (((t⁻¹ * ν : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B) := fun E hE =>
    calc E = ((((t⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) *
        (((((t : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles c.k) : Ad c.k) ⊗ₜ[c.k] (1 : c.B)) * E) := by rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [hE, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Subring.coe_mul, ← Units.val_mul]
  exact e3 _ key
theorem pres {x x' : FiniteAdelicUnitGroupData c} {β : c.B} {q : ℚ} (L : Lat c β x q) (δ : c.D.G) (f : c.B →+ c.B)
    (hs : ∀ y, δ • emb c x y = emb c x' (f y)) (hΛ : ∀ y, emb c x y ∈ c.D.Λ → emb c x' (f y) ∈ c.D.Λ) :
    ∀ w ∈ c.D.Λ, δ • w ∈ c.D.Λ := by
  intro w hw
  obtain ⟨n, hn, hG⟩ := c.D.G_commensurable δ
  obtain ⟨y, hy⟩ := L.dens ((n : ℚ)⁻¹ • w)
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : n • (n : ℚ)⁻¹ • w = w := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  set z := (n : ℚ)⁻¹ • w - emb c x y with hz
  have h2 : w = emb c x (n • y) + n • z := by
    rw [← embeddingAddHom_apply₂, map_nsmul, embeddingAddHom_apply₂, hz, smul_sub, h1]; abel
  have hzn : n • z ∈ c.D.Λ := nsmul_mem hy n
  have h3 : emb c x (n • y) ∈ c.D.Λ := by
    have := c.D.Λ.sub_mem hw hzn
    rwa [h2, add_sub_cancel_right] at this
  rw [h2, smul_add, hs, ← nsmul_smul_comm₂]
  exact c.D.Λ.add_mem (hΛ _ h3) (hG z hy)
theorem smul_sub_mem_lattice {x x' : FiniteAdelicUnitGroupData c} {δ : c.D.G} {e : c.D.V} {y y' : c.B} (f : c.B)
    (hs : δ • emb c x y = emb c x' f) (hP : emb c x' (f - y') ∈ c.D.Λ) (hL : ∀ w ∈ c.D.Λ, δ • w ∈ c.D.Λ)
    (h1 : e - emb c x y ∈ c.D.Λ) (h2 : e - emb c x' y' ∈ c.D.Λ) : δ • e - e ∈ c.D.Λ := by
  have := c.D.Λ.sub_mem (c.D.Λ.add_mem (hL _ h1) hP) h2
  have e1 : δ • (e - emb c x y) + emb c x' (f - y') - (e - emb c x' y') = δ • e - e := by
    rw [smul_sub, hs, ← embeddingAddHom_apply₂, ← embeddingAddHom_apply₂, ← embeddingAddHom_apply₂, map_sub]; abel
  rwa [e1] at this
theorem neg_mem' {a b : c.D.V} (h : a - b ∈ c.D.Λ) : b - a ∈ c.D.Λ := by
  rw [← neg_sub]; exact c.D.Λ.neg_mem h
theorem eq1_of {i : Lev c.D} {β β' : c.B} {x x' : FiniteAdelicUnitGroupData c} {ν ν' : (UnitarySimilitudeShimura.RationalFiniteAdeles c.k)ˣ} {q q' : ℚ}
    (γ : c.Bˣ) (r : ℚ) (hr : 0 < r) (hβ : β = algebraMap c.k c.B r * (star (γ : c.B) * β' * γ))
    (sx : UnitarySimilitudeShimura.Sim c.C β x ν) (sx' : UnitarySimilitudeShimura.Sim c.C β' x' ν') (L : Lat c β x q) (L' : Lat c β' x' q')
    (hΛ : ∀ y, emb c x y ∈ c.D.Λ ↔ emb c x' (γ * y) ∈ c.D.Λ)
    (hP : ∀ j y y', emb c x y - (i.n : ℚ)⁻¹ • c.D.e j ∈ c.D.Λ → emb c x' y' - (i.n : ℚ)⁻¹ • c.D.e j ∈ c.D.Λ →
      emb c x' (γ * y - y') ∈ c.D.Λ)
    (hQ : ∀ s y y', emb c x y - i.x s ∈ c.D.Λ → emb c x' y' - i.x s ∈ c.D.Λ →
      emb c x' (γ * y - y') ∈ c.D.Λ) : IsEquivalentThrough i β x β' x' γ r := by
  obtain ⟨v, hv⟩ := sim_h γ r hr hβ sx sx'
  let δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C := ⟨x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x, ⟨v, hv⟩⟩
  set δ₀ := c.b.eG.symm δ with hδ₀
  have hδ : c.b.eG δ₀ = δ := by simp [hδ₀]
  have hx : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x' * (c.b.eG δ₀).1 := by
    rw [hδ]; show _ = x' * (x'⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x); group
  have hs : ∀ y, δ₀ • emb c x y = emb c x' (γ * y) := smul_emb hx
  have hs' : ∀ y, δ₀⁻¹ • emb c x' y = emb c x ((γ⁻¹ : c.Bˣ) * y) := fun y => by
    rw [inv_smul_eq_iff, hs]; simp
  have hL := pres L δ₀ (AddMonoidHom.mulLeft (γ : c.B)) hs (fun y h => (hΛ y).1 h)
  have hL' := pres L' δ₀⁻¹ (AddMonoidHom.mulLeft ((γ⁻¹ : c.Bˣ) : c.B)) hs' (fun y h => (hΛ _).2 (by simpa using h))
  refine ⟨hr, hβ, δ, ?_, hx.trans (by rw [hδ])⟩
  rw [Br.K, Subgroup.mem_map]
  refine ⟨δ₀, ⟨fun y => ⟨fun h => ?_, hL y⟩, fun j => ?_, fun s => ?_⟩, hδ⟩
  · have := hL' _ h
    rwa [inv_smul_smul] at this
  · obtain ⟨y, hy⟩ := L.dens ((i.n : ℚ)⁻¹ • c.D.e j)
    obtain ⟨y', hy'⟩ := L'.dens ((i.n : ℚ)⁻¹ • c.D.e j)
    exact smul_sub_mem_lattice _ (hs y) (hP j y y' (neg_mem' hy) (neg_mem' hy')) hL hy hy'
  · obtain ⟨y, hy⟩ := L.dens (i.x s)
    obtain ⟨y', hy'⟩ := L'.dens (i.x s)
    exact smul_sub_mem_lattice _ (hs y) (hQ s y y' (neg_mem' hy) (neg_mem' hy')) hL hy hy'
end UnitaryShimuraModels.PeriodMap₃
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
theorem zero_of_div (t : ℝ) (h : ∀ n : ℕ, 0 < n → ∃ k : ℤ, t / n = k) : t = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (abs_nonneg t) hn
    exact_mod_cast this
  obtain ⟨k, hk⟩ := h n hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : |(k : ℝ)| < 1 := by
    rw [← hk, abs_div, abs_of_pos hnR, div_lt_one hnR]; exact hn
  have h2 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  rw [h2, Int.cast_zero, div_eq_zero_iff] at hk
  exact hk.resolve_right hnR.ne'
theorem ex_div {g : ℕ} {X : AbS ℂ g} {d : X.Lie} {ex : d.V →+ X.P ℂ} (h : IsExp X d ex) (v : d.V)
    (hv : ∀ n : ℕ, 0 < n → ex ((n : ℂ)⁻¹ • v) = 0) : v = 0 := by
  obtain ⟨Γ, e, ℓ, U, -, hℓ⟩ := h
  have hz : ∀ u, ex u = 0 → ℓ u ∈ Γ := fun u hu => by
    have h0 := hℓ 0
    have h1 := hℓ u
    rw [map_zero] at h0
    rw [hu, h0, map_zero] at h1
    have h2 := e.symm.injective (Subtype.ext h1)
    have h3 : ((ℓ u : Fin g → ℂ) : (Fin g → ℂ) ⧸ Γ.toAddSubgroup) = 0 := h2.symm
    exact (QuotientAddGroup.eq_zero_iff _).1 h3
  obtain ⟨b₀, hb⟩ := U.lat
  have hc : ∀ i, b₀.repr (ℓ v) i = 0 := fun i => by
    refine zero_of_div _ fun n hn => ?_
    have h1 := hz _ (hv n hn)
    rw [hb, Module.Basis.mem_span_iff_repr_mem] at h1
    obtain ⟨k, hk⟩ := h1 i
    refine ⟨k, ?_⟩
    have h2 : ℓ ((n : ℂ)⁻¹ • v) = ((n : ℝ)⁻¹) • ℓ v := by
      rw [map_smul]; ext j; simp
    rw [h2, map_smul] at hk
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
    rw [div_eq_inv_mul, ← hk]; simp
  have h0 : ℓ v = 0 := by
    apply b₀.repr.injective
    ext i; simpa using hc i
  simpa using h0
variable {c : UnitaryAlgebraSetting}
instance instCharZeroB (c : UnitaryAlgebraSetting) : CharZero c.B := charZero_of_injective_algebraMap (algebraMap c.k c.B).injective
theorem three_le (c : UnitaryAlgebraSetting) : 3 ≤ c.D.N := by
  obtain ⟨m, hm⟩ := c.odd
  have := c.one_lt
  omega
theorem pos_of_sign (τ τ' : c.Tri) (γ : c.Bˣ) (r : ℚ)
    (h : (τ.β : c.B) = algebraMap c.k c.B r * (star (γ : c.B) * τ'.β * γ)) : 0 < r := by
  set M := c.I.ψ (γ : c.B) with hM
  set H := c.I.ψ (τ.β : c.B) with hH
  set H' := c.I.ψ (τ'.β : c.B) with hH'
  have hMinv : c.I.ψ ((γ⁻¹ : c.Bˣ) : c.B) * M = 1 := by
    rw [hM, ← map_mul]; simp
  have hHeq : H = (r : ℂ) • (Mᴴ * H' * M) := by
    rw [hH, h, map_mul, map_mul, map_mul, c.I.arch.2, c.I.arch.1]
    ext a b
    simp [Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
    exact Or.inl rfl
  let A : Matrix (Fin 2) (Fin c.D.N) ℂ := ![star τ.v ᵥ* H, (star τ'.v ᵥ* H') ᵥ* M]
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    have := three_le c
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hA : A *ᵥ y = 0 := hy
  have e1 : star τ.v ⬝ᵥ (H *ᵥ y) = 0 := by
    have := congrFun hA 0
    rw [Matrix.dotProduct_mulVec]; simpa [A, Matrix.mulVec] using this
  have e2 : star τ'.v ⬝ᵥ (H' *ᵥ (M *ᵥ y)) = 0 := by
    have := congrFun hA 1
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]; simpa [A, Matrix.mulVec] using this
  have hMy : M *ᵥ y ≠ 0 := fun h0 => hy0 (by
    have : y = c.I.ψ ((γ⁻¹ : c.Bˣ) : c.B) *ᵥ (M *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
    rw [this, h0, Matrix.mulVec_zero])
  have a1 := τ.perp y hy0 e1
  have a2 := τ'.perp _ hMy e2
  have e3 : star y ⬝ᵥ (H *ᵥ y) = (r : ℂ) * (star (M *ᵥ y) ⬝ᵥ (H' *ᵥ (M *ᵥ y))) := by
    rw [hHeq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rw [← hH, ← hH'] at *
  rw [e3] at a1
  have e4 : ((r : ℂ) * (star (M *ᵥ y) ⬝ᵥ (H' *ᵥ (M *ᵥ y)))).re = (r : ℝ) * (star (M *ᵥ y) ⬝ᵥ (H' *ᵥ (M *ᵥ y))).re := by
    have : (r : ℂ) = ((r : ℝ) : ℂ) := by simp
    rw [this, Complex.re_ofReal_mul]
  rw [e4] at a1
  by_contra hr
  have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hr
  nlinarith
end UnitaryShimuraModels.PeriodMap₃
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting}
theorem ratScalar_natCast_mul₂ (n : ℕ) (y : c.B) : rB c (n : ℚ) * y = n • y := by simp [rB, nsmul_eq_mul]
theorem ratScalar_mul (s t : ℚ) : rB c s * rB c t = rB c (s * t) := by simp [rB, map_mul]
theorem ratScalar_one₂ : rB c 1 = 1 := by simp [rB]
theorem mul_ratScalar_mul_comm (t : ℚ) (y y' : c.B) : y * (rB c t * y') = rB c t * (y * y') := by
  rw [← mul_assoc, ← mul_assoc, Algebra.commutes]
theorem embedding_ratScalar_mul (n : ℕ) (x : FiniteAdelicUnitGroupData c) (y : c.B) : emb c x (rB c n * y) = n • emb c x y := by
  rw [ratScalar_natCast_mul₂, ← embeddingAddHom_apply₂, map_nsmul]; rfl
theorem J_div {V : Type} [AddCommGroup V] [Module ℂ V] (J : c.B →+ V) (n : ℕ) (hn : 0 < n) (y : c.B) :
    J (rB c (n : ℚ)⁻¹ * y) = (n : ℂ)⁻¹ • J y := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : n • J (rB c (n : ℚ)⁻¹ * y) = J y := by
    rw [← map_nsmul, ← ratScalar_natCast_mul₂, ← mul_assoc, ratScalar_mul, mul_inv_cancel₀ hn', ratScalar_one₂, one_mul]
  rw [← h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
section
variable {i : Lev c.D} {O : AbelianVarietyWithLevel₂ c i} {d : O.X.Lie} {ex : d.V →+ O.X.P ℂ} {β β' : c.B} {x x' : FiniteAdelicUnitGroupData c}
  {J J' : c.B →+ d.V} {q q' : ℚ}
theorem fac (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') (y : c.B) : ∃ y', J' y' = J y := by
  obtain ⟨n, hn, h⟩ := c.D.tors (emb c x y)
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ex (J (rB c n * y)) = 0 := (P.ker _).2 (by rwa [embedding_ratScalar_mul])
  obtain ⟨z, hz⟩ := P'.onto _ h1
  refine ⟨rB c (n : ℚ)⁻¹ * z, ?_⟩
  rw [J_div J' n hn, hz, ratScalar_natCast_mul₂, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
def presentationTransition₂ (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') : c.B →+ c.B where
  toFun y := (fac P P' y).choose
  map_zero' := P'.inj (by rw [(fac P P' 0).choose_spec, map_zero, map_zero])
  map_add' y y' := P'.inj (by
    rw [map_add J', (fac P P' y).choose_spec, (fac P P' y').choose_spec, (fac P P' (y + y')).choose_spec, map_add])
theorem apply_presentationTransition₂ (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') (y : c.B) :
    J' (presentationTransition₂ P P' y) = J y := (fac P P' y).choose_spec
theorem presentationTransition_mul_order₂ (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') (y : c.B) (o : c.D.O) :
    presentationTransition₂ P P' (y * (c.b.eO o).unop) = presentationTransition₂ P P' y * (c.b.eO o).unop := by
  apply sub_eq_zero.1
  apply P'.inj
  rw [map_zero]
  refine ex_div P'.exp _ fun n hn => ?_
  have hw : J' (rB c (n : ℚ)⁻¹ * presentationTransition₂ P P' y) = J (rB c (n : ℚ)⁻¹ * y) := by
    rw [J_div J' n hn, J_div J n hn, apply_presentationTransition₂]
  have h1 : J' (rB c (n : ℚ)⁻¹ * presentationTransition₂ P P' (y * (c.b.eO o).unop)) = J ((rB c (n : ℚ)⁻¹ * y) * (c.b.eO o).unop) := by
    rw [J_div J' n hn, mul_assoc, J_div J n hn, apply_presentationTransition₂]
  rw [← J_div J' n hn, mul_sub, map_sub, map_sub, h1, ← mul_assoc, P.lin, P'.lin, hw, sub_self]
theorem presentationTransition_mul_right₂ (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') (y b : c.B) :
    presentationTransition₂ P P' (y * b) = presentationTransition₂ P P' y * b := by
  obtain ⟨n, o, hn, hb⟩ := c.b.orderEmbedding_span b
  have h := presentationTransition_mul_order₂ P P' y o
  rw [← hb, mul_smul_comm, map_nsmul, mul_smul_comm, nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne') h
theorem exists_gamma (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') :
    ∃ γ : c.Bˣ, ∀ y, J' (γ * y) = J y := by
  have h1 : ∀ y, presentationTransition₂ P P' y = presentationTransition₂ P P' 1 * y := fun y => by simpa using presentationTransition_mul_right₂ P P' 1 y
  have h0 : presentationTransition₂ P P' 1 ≠ 0 := fun h => one_ne_zero (P.inj (by
    rw [map_zero, ← apply_presentationTransition₂ P P' 1, h, map_zero]))
  exact ⟨Units.mk0 _ h0, fun y => by rw [Units.val_mk0, ← h1, apply_presentationTransition₂]⟩
theorem weil_step (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') {γ : c.Bˣ}
    (hγ : ∀ y, J' (γ * y) = J y) (m : ℕ) (hm : 0 < m) (a b : c.B) (h1 : m • emb c x a ∈ c.D.Λ)
    (h2 : m • emb c x b ∈ c.D.Λ) :
    ∃ k : ℤ, (m : ℚ) * (q * frm c β a b) - m * (q' * frm c β' (γ * a) (γ * b)) = k := by
  have t : ∀ a, m • emb c x a ∈ c.D.Λ → m • emb c x' (γ * a) ∈ c.D.Λ ∧ m • ex (J a) = 0 := fun a h => by
    have h3 : ex (J (rB c m * a)) = 0 := (P.ker _).2 (by rwa [embedding_ratScalar_mul])
    refine ⟨?_, by rw [← map_nsmul, ← map_nsmul, ← ratScalar_natCast_mul₂, h3]⟩
    rw [← hγ, ← mul_assoc, ← Algebra.commutes, mul_assoc] at h3
    rw [← embedding_ratScalar_mul]
    exact (P'.ker _).1 h3
  have W1 := P.weil m a b hm h1 h2
  have W2 := P'.weil m (γ * a) (γ * b) hm (t a h1).1 (t b h2).1
  rw [hγ, hγ] at W2
  have e := (Lvc.W.existsUnique_weilPairing_value O.inv hm (t a h1).2 (t b h2).2).unique W1 W2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  refine ⟨k, ?_⟩
  have h2π : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hk' : (((m * (q * frm c β a b) : ℚ)) : ℂ) = ((m * (q' * frm c β' (γ * a) (γ * b)) : ℚ) : ℂ) + k := by
    apply mul_left_cancel₀ h2π
    rw [hk]; ring
  have hk2 : ((m * (q * frm c β a b) : ℚ)) = (m * (q' * frm c β' (γ * a) (γ * b)) : ℚ) + k := by
    exact_mod_cast hk'
  rw [hk2]; ring
end
end UnitaryShimuraModels.PeriodMap₃
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting}
theorem frm_eq {i : Lev c.D} {O : AbelianVarietyWithLevel₂ c i} {d : O.X.Lie} {ex : d.V →+ O.X.P ℂ} {β β' : c.B} {x x' : FiniteAdelicUnitGroupData c}
    {J J' : c.B →+ d.V} {q q' : ℚ} (P : Pr0 O d ex β x J q) (P' : Pr0 O d ex β' x' J' q') {γ : c.Bˣ}
    (hγ : ∀ y, J' (γ * y) = J y) (y y' : c.B) :
    q * frm c β y y' = q' * frm c β' (γ * y) (γ * y') := by
  obtain ⟨n₁, hn₁, h₁⟩ := c.D.tors (emb c x y)
  obtain ⟨n₂, hn₂, h₂⟩ := c.D.tors (emb c x y')
  set n := n₁ * n₂ with hnn
  have hn : 0 < n := Nat.mul_pos hn₁ hn₂
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have a1 : n • emb c x y ∈ c.D.Λ := by
    rw [hnn, mul_nsmul]; exact nsmul_mem h₁ _
  have a2 : n • emb c x y' ∈ c.D.Λ := by
    rw [hnn, mul_comm, mul_nsmul]; exact nsmul_mem h₂ _
  set D := q * frm c β y y' - q' * frm c β' (γ * y) (γ * y') with hD
  have hz := zero_of_div (((n : ℚ) ^ 2 * D : ℚ) : ℝ) (fun m hm => by
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hs : ∀ z : c.B, m • emb c x (rB c ((n : ℚ) / m) * z) = n • emb c x z := fun z => by
      rw [← embedding_ratScalar_mul, ← mul_assoc, ratScalar_mul, mul_div_cancel₀ _ hmq, embedding_ratScalar_mul]
    obtain ⟨k, hk⟩ := weil_step P P' hγ m hm (rB c ((n : ℚ) / m) * y) (rB c ((n : ℚ) / m) * y')
      (by rw [hs]; exact a1) (by rw [hs]; exact a2)
    rw [mul_ratScalar_mul_comm, mul_ratScalar_mul_comm, traceForm_ratScalar_mul_left₂, traceForm_ratScalar_mul_right₂, traceForm_ratScalar_mul_left₂, traceForm_ratScalar_mul_right₂] at hk
    refine ⟨k, ?_⟩
    have : (n : ℚ) ^ 2 * D / m = k := by
      rw [← hk, hD]; field_simp
    exact_mod_cast this)
  have hz' : (n : ℚ) ^ 2 * D = 0 := by exact_mod_cast hz
  have hD0 : D = 0 := (mul_eq_zero.1 hz').resolve_left (pow_ne_zero _ hnq)
  exact sub_eq_zero.1 hD0
theorem beta_eq {β β' : c.B} {q q' : ℚ} (hq : q ≠ 0) {γ : c.Bˣ}
    (h : ∀ y y', q * frm c β y y' = q' * frm c β' (γ * y) (γ * y')) :
    β = algebraMap c.k c.B ((q' / q : ℚ) : c.k) * (star (γ : c.B) * β' * γ) := by
  set w := star (γ : c.B) * β' * γ with hw
  set T := algebraMap c.k c.B c.b.ξ * (rB c q * β + rB c (-q') * w) with hT
  have hT0 : ∀ y', trQ c.k (T * y') = 0 := fun y' => by
    have e : T * y' = rB c q * (algebraMap c.k c.B c.b.ξ * (star (1 : c.B) * β * y')) +
        rB c (-q') * (algebraMap c.k c.B c.b.ξ * (star ((γ : c.B) * 1) * β' * (γ * y'))) := by
      rw [hT, hw, mul_add, add_mul, star_one, one_mul, mul_one, mul_ratScalar_mul_comm, mul_ratScalar_mul_comm]
      simp only [mul_assoc]
    have h1 := h 1 y'
    rw [e, rationalTrace_map_add, rationalTrace_ratScalar_mul, rationalTrace_ratScalar_mul]
    simp only [frm] at h1
    rw [h1]; ring
  have hT1 : T = 0 := by
    by_contra hne
    have := hT0 T⁻¹
    rw [mul_inv_cancel₀ hne] at this
    exact rationalTrace_map_one_ne_zero this
  have hξ : algebraMap c.k c.B c.b.ξ ≠ 0 := by
    simpa using c.b.ξ_ne
  have h2 := (mul_eq_zero.1 hT1).resolve_left hξ
  have hqq : rB c q⁻¹ * rB c q = 1 := by rw [ratScalar_mul, inv_mul_cancel₀ hq, ratScalar_one₂]
  have h3 : rB c q * β = rB c q' * w := by
    have : rB c (-q') = - rB c q' := by simp [rB]
    rw [this, neg_mul] at h2
    exact add_neg_eq_zero.1 h2
  calc β = rB c q⁻¹ * (rB c q * β) := by rw [← mul_assoc, hqq, one_mul]
    _ = rB c (q' / q) * w := by rw [h3, ← mul_assoc, ratScalar_mul, div_eq_inv_mul]
theorem comparison_holds₂ : Cmp := by
  intro c i O d ex τ₀ τ' J J' q q' κ' P Q
  obtain ⟨γ, hγ⟩ := exists_gamma P Q.toPr0
  have hβ := beta_eq P.lat.ne (frm_eq P Q.toPr0 hγ)
  have hr := pos_of_sign τ₀ τ' γ (q' / q) hβ
  obtain ⟨ν, s⟩ := τ₀.sim
  obtain ⟨ν', s'⟩ := τ'.sim
  refine ⟨γ, q' / q, eq1_of γ _ hr hβ s s' P.lat Q.lat (fun y => ?_) (fun j y y' h1 h2 => ?_) (fun j y y' h1 h2 => ?_), hγ⟩
  · rw [← P.ker, ← Q.ker, hγ]
  · refine (Q.ker _).1 ?_
    rw [map_sub, map_sub, hγ, sub_eq_zero]
    exact Subtype.ext ((P.P j y h1).trans (Q.P j y' h2).symm)
  · refine (Q.ker _).1 ?_
    rw [map_sub, map_sub, hγ, sub_eq_zero]
    exact Subtype.ext ((P.Q j y h1).trans (Q.Q j y' h2).symm)
end UnitaryShimuraModels.PeriodMap₃
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting}
theorem countable_k (c : UnitaryAlgebraSetting) : Countable c.k :=
  (Module.finBasis ℚ c.k).equivFun.injective.countable
theorem countable_B (c : UnitaryAlgebraSetting) : Countable c.B := by
  have := countable_k c
  exact (Module.finBasis c.k c.B).equivFun.injective.countable
instance instFiniteDimensionalRatB (c : UnitaryAlgebraSetting) : FiniteDimensional ℚ c.B := Module.Finite.trans c.k c.B
def preimageLattice (x : FiniteAdelicUnitGroupData c) : Submodule ℤ c.B :=
  AddSubgroup.toIntSubmodule ((c.D.Λ.toAddSubgroup).comap (embeddingAddHom₂ x))
theorem mem_preimageLattice {x : FiniteAdelicUnitGroupData c} {y : c.B} : y ∈ preimageLattice x ↔ emb c x y ∈ c.D.Λ := Iff.rfl
def traceFormLeftAddHom (β y : c.B) : c.B →+ ℚ where
  toFun b := frm c β b y
  map_zero' := by simp [frm, trQ]
  map_add' a b := frm_add_left β a b y
def traceFormRightAddHom (β b : c.B) : c.B →+ ℚ where
  toFun y := frm c β b y
  map_zero' := by simp [frm, trQ]
  map_add' y z := frm_add_right β y z b
theorem frm_nondeg {β y : c.B} (hβ : β ≠ 0) (hy : y ≠ 0) : ∃ b, frm c β b y ≠ 0 := by
  have hξ : algebraMap c.k c.B c.b.ξ ≠ 0 := by simpa using c.b.ξ_ne
  have hby : β * y ≠ 0 := mul_ne_zero hβ hy
  refine ⟨star ((algebraMap c.k c.B c.b.ξ)⁻¹ * (β * y)⁻¹), ?_⟩
  have : algebraMap c.k c.B c.b.ξ * (star (star ((algebraMap c.k c.B c.b.ξ)⁻¹ * (β * y)⁻¹)) * β * y) = 1 := by
    rw [star_star, mul_assoc _ β y, mul_assoc, inv_mul_cancel₀ hby, mul_one, mul_inv_cancel₀ hξ]
  rw [frm, this]
  exact rationalTrace_map_one_ne_zero
theorem lat_fg {β : c.B} {x : FiniteAdelicUnitGroupData c} {q : ℚ} (hβ : β ≠ 0) (L : Lat c β x q) : (preimageLattice x).FG := by
  have e := Module.finBasis ℚ c.B
  set n := Module.finrank ℚ c.B
  choose m hm hmΛ using fun i => c.D.tors (emb c x (e i))
  let b : Fin n → c.B := fun i => rB c (m i) * e i
  have hb : ∀ i, b i ∈ preimageLattice x := fun i => by
    rw [mem_preimageLattice, embedding_ratScalar_mul]; exact hmΛ i
  let g : c.B →+ (Fin n → ℚ) :=
    { toFun := fun y i => q * frm c β (b i) y
      map_zero' := by ext i; have := (traceFormRightAddHom β (b i)).map_zero; simp only [traceFormRightAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this; simp [this]
      map_add' := fun y z => by ext i; simp [frm_add_right, mul_add] }
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y h0 => by
    by_contra hy
    obtain ⟨b', hb'⟩ := frm_nondeg hβ hy
    have h1 : ∀ i, frm c β (e i) y = 0 := fun i => by
      have h2 := congrFun h0 i
      have h3 : q * frm c β (b i) y = 0 := h2
      rw [traceForm_ratScalar_mul_left₂] at h3
      have hmi : ((m i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (hm i).ne'
      exact ((mul_eq_zero.1 h3).resolve_left L.ne |> mul_eq_zero.1).resolve_left hmi
    have h4 : (traceFormLeftAddHom β y).toRatLinearMap = 0 := e.ext fun i => h1 i
    exact hb' (congrArg (fun f => f b') h4)
  let cst : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) := ((Int.castAddHom ℚ).toIntLinearMap).compLeft (Fin n)
  let Z := LinearMap.range cst
  have hZ : ∀ y ∈ preimageLattice x, g.toIntLinearMap y ∈ Z := fun y hy => by
    choose k hk using fun i => L.int (b i) y (hb i) hy
    exact ⟨k, funext fun i => (hk i).symm⟩
  let ρ : preimageLattice x →ₗ[ℤ] Z := (g.toIntLinearMap.domRestrict (preimageLattice x)).codRestrict Z fun y => hZ y.1 y.2
  have hρ : Function.Injective ρ := fun y z h => Subtype.ext (hg (congrArg Subtype.val h))
  have := Module.Finite.of_injective ρ hρ
  exact Module.Finite.iff_fg.1 this
theorem cnt_pt {x x' : FiniteAdelicUnitGroupData c} (hΛ : ∀ y, emb c x y ∈ c.D.Λ ↔ emb c x' y ∈ c.D.Λ) {e : c.D.V} {Y y y' : c.B}
    (a : e - emb c x Y ∈ c.D.Λ) (b : e - emb c x' Y ∈ c.D.Λ) (h1 : emb c x y - e ∈ c.D.Λ)
    (h2 : emb c x' y' - e ∈ c.D.Λ) : emb c x' (y - y') ∈ c.D.Λ := by
  have h3 : emb c x (y - Y) ∈ c.D.Λ := by
    have := c.D.Λ.add_mem h1 a
    rw [sub_add_sub_cancel] at this
    rw [← embeddingAddHom_apply₂, map_sub]; exact this
  have h4 := c.D.Λ.sub_mem (c.D.Λ.add_mem ((hΛ _).1 h3) (neg_mem' b)) h2
  have e1 : emb c x' (y - Y) + (emb c x' Y - e) - (emb c x' y' - e) = emb c x' (y - y') := by
    rw [← embeddingAddHom_apply₂, ← embeddingAddHom_apply₂, ← embeddingAddHom_apply₂, ← embeddingAddHom_apply₂, map_sub, map_sub]; abel
  rwa [e1] at h4
theorem auxiliary_statement_holds₃ : Cnt := by
  intro c i hq
  choose q L using hq
  have := countable_B c
  have hfg : ∀ τ : c.Tri, (preimageLattice τ.x).FG := fun τ => lat_fg τ.β.ne_zero (L τ)
  choose G hG using hfg
  choose Y hY using fun (τ : c.Tri) j => (L τ).dens ((i.n : ℚ)⁻¹ • c.D.e j)
  choose Y' hY' using fun (τ : c.Tri) s => (L τ).dens (i.x s)
  refine ⟨c.B × Finset c.B × (Fin (2 * c.D.g) → c.B) × (Fin i.r → c.B), inferInstance,
    fun τ => ((τ.β : c.B), G τ, Y τ, Y' τ), fun τ τ' h => ?_⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨hβ, h1, h2, h3⟩ := h
  have hL : preimageLattice τ.x = preimageLattice τ'.x := by rw [← hG, ← hG, h1]
  have hΛ : ∀ y, emb c τ.x y ∈ c.D.Λ ↔ emb c τ'.x y ∈ c.D.Λ := fun y => by
    rw [← mem_preimageLattice, hL, mem_preimageLattice]
  obtain ⟨ν, s⟩ := τ.sim
  obtain ⟨ν', s'⟩ := τ'.sim
  refine ⟨1, 1, eq1_of 1 1 one_pos (by simp [hβ]) s s' (L τ) (L τ') (fun y => by simpa using hΛ y)
    (fun j y y' a b => ?_) (fun j y y' a b => ?_)⟩
  · have := cnt_pt hΛ (hY τ j) (by rw [congrFun h2 j]; exact hY τ' j) a b
    simpa using this
  · have := cnt_pt hΛ (hY' τ j) (by rw [congrFun h3 j]; exact hY' τ' j) a b
    simpa using this
end UnitaryShimuraModels.PeriodMap₃
end
end
