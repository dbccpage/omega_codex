import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.NoetherNormalisation
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.AlgebraicityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.Osgood
section
open Filter Topology Algebra
noncomputable section
namespace UniformisedCompactification
namespace LocalHolomorphicSections
section
variable {e : ℕ}

theorem aeval_pt (a : Fin (e + 1) → ℂ) (p : MvPolynomial (Fin (e + 1)) ℂ) :
    MvPolynomial.aeval a p = MvPolynomial.eval a p :=
  DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval a) p

def ptL (η : MvPolynomial (Fin (e + 1)) ℂ) (a : Fin (e + 1) → ℂ) (h : MvPolynomial.eval a η ≠ 0) :
    Localization.Away η →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (M := Submonoid.powers η) (f := MvPolynomial.aeval a) (by
    rintro ⟨_, k, rfl⟩
    refine isUnit_iff_ne_zero.mpr ?_
    rw [map_pow, aeval_pt]
    exact pow_ne_zero k h)

theorem ptL_algebraMap (η : MvPolynomial (Fin (e + 1)) ℂ) (a : Fin (e + 1) → ℂ) (h : MvPolynomial.eval a η ≠ 0)
    (p : MvPolynomial (Fin (e + 1)) ℂ) :
    ptL η a h (algebraMap _ (Localization.Away η) p) = MvPolynomial.eval a p := by
  rw [ptL, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact aeval_pt a p

theorem eval_diff (q : ℂ → Fin (e + 1) → ℂ) (hq : ∀ i, Differentiable ℂ (fun v => q v i))
    (p : MvPolynomial (Fin (e + 1)) ℂ) : Differentiable ℂ (fun v => MvPolynomial.eval (q v) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ h₁ h₂ => simp only [map_add]; exact h₁.fun_add h₂
  | mul_X p₁ i h₁ => simp only [map_mul, MvPolynomial.eval_X]; exact h₁.fun_mul (hq i)

theorem differentiableOn_ptL (η : MvPolynomial (Fin (e + 1)) ℂ) (q : ℂ → Fin (e + 1) → ℂ)
    (hq : ∀ i, Differentiable ℂ (fun v => q v i)) (Ω : Set ℂ) (hΩ : ∀ v ∈ Ω, MvPolynomial.eval (q v) η ≠ 0)
    (b : ℂ → Localization.Away η →ₐ[ℂ] ℂ) (hb : ∀ v (h : v ∈ Ω), b v = ptL η (q v) (hΩ v h))
    (l : Localization.Away η) : DifferentiableOn ℂ (fun v => b v l) Ω := by
  obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj (S := Localization.Away η) η l
  have hf : ∀ v ∈ Ω, b v l = MvPolynomial.eval (q v) p / MvPolynomial.eval (q v) η ^ k := fun v h => by
    have := congrArg (b v) hp
    rw [map_mul, map_pow, hb v h, ptL_algebraMap, ptL_algebraMap] at this
    rw [eq_div_iff (pow_ne_zero k (hΩ v h)), hb v h, this]
  have hd : DifferentiableOn ℂ (fun v => MvPolynomial.eval (q v) p / MvPolynomial.eval (q v) η ^ k) Ω :=
    (eval_diff q hq p).differentiableOn.div ((eval_diff q hq η).differentiableOn.pow k)
      fun v h => pow_ne_zero k (hΩ v h)
  exact hd.congr hf
end
end LocalHolomorphicSections

open LocalHolomorphicSections in
theorem brLocV : AlgebraicBranchLifting.LocalBranchFibres := by
  classical
  intro e D T _ _ P η hη hfin het hD c ε hε hc v₀ hv₀
  let A := MvPolynomial (Fin (e + 1)) ℂ
  let L := Localization.Away η
  let ι : L →+* T := IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη
  have hι : ∀ p : A, ι (algebraMap A L p) = P p := fun p => IsLocalization.Away.lift_eq η hη p
  let _ : Algebra L T := ι.toAlgebra
  have hal : ∀ l, algebraMap L T l = ι l := fun _ => rfl
  have : IsScalarTower ℂ L T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hal, IsScalarTower.algebraMap_apply ℂ A L, hι, MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, P.commutes]
  have : Module.Finite L T := hfin
  have : Algebra.Etale L T := het
  let q : ℂ → Fin (e + 1) → ℂ := fun v => c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v))
  let Ω : Set ℂ := {v | 0 < v.im}
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hqη : ∀ v ∈ Ω, MvPolynomial.eval (q v) η ≠ 0 := fun v hv => by
    refine hc _ ?_ ?_
    · exact mul_ne_zero (by exact_mod_cast hε.ne') (Complex.exp_ne_zero _)
    · have hre : (2 * Real.pi * Complex.I * v).re = -(2 * Real.pi * v.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      have h1 : Real.exp (-(2 * Real.pi * v.im)) < 1 := by
        rw [Real.exp_lt_one_iff]
        have : 0 < 2 * Real.pi * v.im := mul_pos Real.two_pi_pos hv
        linarith
      nlinarith
  have hq : ∀ i, Differentiable ℂ (fun v => q v i) := fun i => by
    by_cases h : i = 0
    · subst h
      have : (fun v => q v 0) = fun v => c 0 + ε * Complex.exp (2 * Real.pi * Complex.I * v) := by
        funext v; simp [q]
      rw [this]
      fun_prop
    · have : (fun v => q v i) = fun _ => c i := by
        funext v; simp [q, h]
      rw [this]
      fun_prop
  let b : ℂ → L →ₐ[ℂ] ℂ := fun v => if h : v ∈ Ω then ptL η (q v) (hqη v h) else ptL η (q v₀) (hqη v₀ hv₀)
  have hbe : ∀ v (h : v ∈ Ω), b v = ptL η (q v) (hqη v h) := fun v h => by simp only [b, dif_pos h]
  have hb := differentiableOn_ptL η q hq Ω hqη b hbe
  have hiff : ∀ v ∈ Ω, ∀ y : T →ₐ[ℂ] ℂ, y ∈ AlgebraicBranchLifting.FiberOverExpCurve P c ε v ↔ Over (b v) y := fun v h y => by
    constructor
    · intro hy
      have hy' : (fun i => y (P (MvPolynomial.X i))) = q v := funext hy
      have : ((y : T →+* ℂ).comp ι) = ((b v : L →ₐ[ℂ] ℂ) : L →+* ℂ) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers η)
        refine RingHom.ext fun p => ?_
        change y (ι (algebraMap A L p)) = b v (algebraMap A L p)
        rw [hι, hbe v h, ptL_algebraMap, ← hy']
        exact PolynomialRootBounds.alg_eval P y p
      exact fun l => DFunLike.congr_fun this l
    · intro hy i
      have := hy (algebraMap A L (MvPolynomial.X i))
      rw [hal, hι, hbe v h, ptL_algebraMap, MvPolynomial.eval_X] at this
      exact this
  obtain ⟨hf0, U, hU, hvU, σ, h1, h2⟩ := loc_sections (T := T) b hΩo hb hv₀
  refine ⟨hf0.subset fun y hy => (hiff v₀ hv₀ y).1 hy, U ∩ Ω, hU.inter hΩo, ⟨hvU, hv₀⟩, σ, fun x hx => ?_, fun v hv y hy => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h1 x ((hiff v₀ hv₀ x).1 hx)
    exact ⟨fun t => (a1 t).mono Set.inter_subset_left, a2, fun v hv => (hiff v hv.2 _).2 (a3 v hv.1)⟩
  · obtain ⟨x, hx, rfl⟩ := h2 v hv.1 y ((hiff v hv.2 y).1 hy)
    exact ⟨x, (hiff v₀ hv₀ x).2 hx, rfl⟩
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace HolomorphicFrames
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem neg_chg {Z : Frame₃ F} {h : PlacewiseMatrixTwo F} (hd : detProd h ≠ 0) (hZ : IsNeg Z) : IsNeg (changeFrame₃ Z h) := fun w =>
  MajorantStandardSequence.chg_neg (Z w) (h w) (fun h0 => hd (Finset.prod_eq_zero (Finset.mem_univ w) h0)) (hZ w)

theorem splitForm_map_infinitePlace_embedding (w : InfinitePlace F) : (Sfm F).map w.embedding = Sfm ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply, apply_ite]

theorem uni_emb {g : GL RankFourIndex F} (hg : IsUni g) (w : InfinitePlace F) :
    (g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding = Sfm ℂ := by
  have e1 : (g.val.map w.embedding)ᴴ = ((g.val.map (cmConj F))ᵀ).map w.embedding := by
    ext i j
    simp [conjTranspose_apply, cmConj, NumberField.IsCMField.complexEmbedding_complexConj]
  rw [e1, ← splitForm_map_infinitePlace_embedding w, ← Matrix.map_mul, ← Matrix.map_mul, hg]

theorem neg_act {g : GL RankFourIndex F} (hg : IsUni g) {Z : Frame₃ F} (hZ : IsNeg Z) : IsNeg (actF g.val Z) := by
  intro w
  have e : (actF g.val Z w)ᴴ * Sfm ℂ * actF g.val Z w = (Z w)ᴴ * Sfm ℂ * Z w := by
    calc (actF g.val Z w)ᴴ * Sfm ℂ * actF g.val Z w
        = (Z w)ᴴ * ((g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding) * Z w := by
          simp only [actF, conjTranspose_mul, Matrix.mul_assoc]
      _ = (Z w)ᴴ * Sfm ℂ * Z w := by rw [uni_emb hg w]
  rw [e]; exact hZ w

theorem detProd_one₂ : detProd (1 : PlacewiseMatrixTwo F) = 1 := by simp [detProd]

theorem act_one (Z : Frame₃ F) : actF (1 : GL RankFourIndex F).val Z = Z := by
  funext w; simp [actF]

theorem chg_one (Z : Frame₃ F) : changeFrame₃ Z 1 = Z := by
  funext w; simp [changeFrame₃]

section U
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a)

theorem pi_chg (j : u.J) {Z : Frame₃ F} (hZ : IsNeg Z) {h : PlacewiseMatrixTwo F} (hd : detProd h ≠ 0) :
    u.π j (changeFrame₃ Z h) = u.π j Z :=
  ((u.eq_iff j j Z (changeFrame₃ Z h) hZ (neg_chg hd hZ)).2 ⟨rfl, 1, one_mem _, h, hd, by rw [act_one]⟩).symm

theorem pi_act (j : u.J) {Z : Frame₃ F} (hZ : IsNeg Z) {γ : GL RankFourIndex F} (hγ : γ ∈ u.Γ j) :
    u.π j (actF γ.val Z) = u.π j Z :=
  ((u.eq_iff j j Z (actF γ.val Z) hZ (neg_act ((u.ari j).uni γ hγ) hZ)).2
    ⟨rfl, γ, hγ, 1, by rw [detProd_one₂]; exact one_ne_zero, by rw [chg_one]⟩).symm

theorem evZ_eq_evalAt {j : u.J} {U : Y.Opens} (t : Γ(Y, U)) {Z : Frame₃ F} (h : ⊤ ≤ u.π j Z ⁻¹ᵁ U) :
    evZ u j U t Z = evalAt (u.π j Z) U h t := dif_pos h

theorem evZ_congr {j : u.J} {U : Y.Opens} (t : Γ(Y, U)) {Z Z' : Frame₃ F} (e : u.π j Z = u.π j Z') :
    evZ u j U t Z = evZ u j U t Z' := by
  unfold evZ; generalize u.π j Z = x at e ⊢; subst e; rfl

theorem ex_chart (ω : Coc X) (a : Y ⟶ X) (x : Sp ℂ ⟶ Y) : ∃ i, ⊤ ≤ x ⁻¹ᵁ (a ⁻¹ᵁ ω.U i) := by
  have hc : a.base (x.base (IsLocalRing.closedPoint ℂ)) ∈ (⨆ i, ω.U i) := by rw [ω.cov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hc
  refine ⟨i, fun p _ => ?_⟩
  have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  subst this; exact hi

def chartIdx (j : u.J) (Z : Frame₃ F) : ω.I := Classical.choose (ex_chart ω a (u.π j Z))

theorem top_le_preimage_chartIdx (j : u.J) (Z : Frame₃ F) : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U (chartIdx u j Z)) :=
  Classical.choose_spec (ex_chart ω a (u.π j Z))

def formOfSection₂ (m : ℕ) (s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)) (j : u.J) (Z : Frame₃ F) : ℂ :=
  evZ u j _ (s (chartIdx u j Z)) Z / u.φ (chartIdx u j Z) j Z ^ m

theorem indep {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) {j : u.J} {Z : Frame₃ F} (hZ : IsNeg Z)
    {i i' : ω.I} (hi : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (hi' : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i')) :
    evZ u j _ (s i) Z / u.φ i j Z ^ m = evZ u j _ (s i') Z / u.φ i' j Z ^ m := by
  have h12 : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ (ω.U i ⊓ ω.U i')) := fun p hp => ⟨hi hp, hi' hp⟩
  have hsec : evalAt (u.π j Z) _ hi (s i) = evalAt (u.π j Z) _ h12 (a.app (ω.U i ⊓ ω.U i') (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))) ^ m *
      evalAt (u.π j Z) _ hi' (s i') := by
    have := congrArg (evalAt (u.π j Z) _ h12) (hs i i')
    rwa [UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res _ _ h12 hi, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_pow, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res _ _ h12 hi'] at this
  have hph : u.φ i j Z = evalAt (u.π j Z) _ h12 (a.app (ω.U i ⊓ ω.U i') (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))) * u.φ i' j Z := by
    have h12' : ⊤ ≤ (u.π j Z ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U i') := by rw [Scheme.Hom.comp_preimage]; exact h12
    rw [u.φ_chg i i' j Z h12' hZ, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp (u.π j Z) a le_rfl h12 h12', ← Scheme.Hom.app_eq_appLE]
  have hEne : evalAt (u.π j Z) _ h12 (a.app (ω.U i ⊓ ω.U i') (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))) ≠ 0 :=
    (((ω.c i i').isUnit.map (a.app _).hom).map (UnitarySimilitudeShimura.RingValuedSectionValues.evR (u.π j Z) _ h12)).ne_zero
  rw [evZ_eq_evalAt u _ hi, evZ_eq_evalAt u _ hi', hsec, hph, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero m hEne)

theorem val_eq {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) {j : u.J} {Z : Frame₃ F} (hZ : IsNeg Z)
    {i : ω.I} (hi : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) : formOfSection₂ u m s j Z = evZ u j _ (s i) Z / u.φ i j Z ^ m :=
  indep u hs hZ (top_le_preimage_chartIdx u j Z) hi

theorem repForm {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) : u.Rep m s (formOfSection₂ u m s) := by
  intro i j Z h hZ
  rw [val_eq u hs hZ h, evZ_eq_evalAt u _ h, div_mul_cancel₀ _ (pow_ne_zero m (u.φ_ne i j Z hZ h))]

theorem frm_hom {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F)
    (hZ : IsNeg Z) (hd : detProd h ≠ 0) : detProd h ^ (2 * m) * formOfSection₂ u m s j (changeFrame₃ Z h) = formOfSection₂ u m s j Z := by
  have hi := top_le_preimage_chartIdx u j Z
  have e := pi_chg u j hZ hd
  have hi' : ⊤ ≤ u.π j (changeFrame₃ Z h) ⁻¹ᵁ (a ⁻¹ᵁ ω.U (chartIdx u j Z)) := by rw [e]; exact hi
  rw [val_eq u hs (neg_chg hd hZ) hi', val_eq u hs hZ hi, evZ_congr u _ e, u.φ_hom _ j Z h hZ hd,
    mul_pow, ← pow_mul, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hd)]

theorem frm_inv {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) (γ : GL RankFourIndex F)
    (hγ : γ ∈ u.Γ j) (Z : Frame₃ F) (hZ : IsNeg Z) : formOfSection₂ u m s j (actF γ.val Z) = formOfSection₂ u m s j Z := by
  have hi := top_le_preimage_chartIdx u j Z
  have e := pi_act u j hZ hγ
  have hi' : ⊤ ≤ u.π j (actF γ.val Z) ⁻¹ᵁ (a ⁻¹ᵁ ω.U (chartIdx u j Z)) := by rw [e]; exact hi
  rw [val_eq u hs (neg_act ((u.ari j).uni γ hγ) hZ) hi', val_eq u hs hZ hi, evZ_congr u _ e,
    u.φ_inv _ j Z hZ γ hγ]

end U
end HolomorphicFrames
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace HolomorphicFrames
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def stdCoord (Z : Frame₃ F) : PlacewiseMatrixTwo F := fun w => (Z w).toRows₁ * ((Z w).toRows₂)⁻¹
def lowBlock (Z : Frame₃ F) : PlacewiseMatrixTwo F := fun w => (Z w).toRows₂

theorem neg_std {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) : IsNeg (standardFrame₂ ζ) := by
  intro w
  simp only [standardFrame₂]
  rw [MajorantStandardSequence.std_form]; exact hζ w

theorem splitFrame {Z : Frame₃ F} (hZ : IsNeg Z) : Z = changeFrame₃ (standardFrame₂ (stdCoord Z)) (lowBlock Z) ∧ InDom (stdCoord Z) ∧ detProd (lowBlock Z) ≠ 0 :=
  ⟨funext fun w => (MajorantStandardSequence.frame_split (Z w) (hZ w)).1, fun w => (MajorantStandardSequence.frame_split (Z w) (hZ w)).2,
    Finset.prod_ne_zero_iff.2 fun w _ => MajorantStandardSequence.neg_low_det (Z w) (hZ w)⟩

theorem differentiableAt_stdCoord₂ {Z₀ : Frame₃ F} (hZ : IsNeg Z₀) : DifferentiableAt ℂ stdCoord Z₀ := by
  refine differentiableAt_pi.2 fun w => differentiableAt_pi.2 fun l => differentiableAt_pi.2 fun k => ?_
  have hd := MajorantStandardSequence.neg_low_det (Z₀ w) (hZ w)
  rw [det_fin_two] at hd
  simp only [stdCoord, Matrix.inv_def, Ring.inverse_eq_inv', adjugate_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases l <;> fin_cases k <;> simp <;> fun_prop (disch := simpa using hd)

theorem differentiableAt_detProd_lowBlock₂ (Z₀ : Frame₃ F) : DifferentiableAt ℂ (fun Z => detProd (lowBlock Z)) Z₀ := by
  simp only [detProd, lowBlock, det_fin_two, Matrix.toRows₂_apply]; fun_prop

section U
variable {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ} [SmoothOfRelativeDimension (domainDim F) f] {ω : Coc X} {a : Y ⟶ X}
  [IsAffineHom a] (u : Unif F f ω a)

theorem frm_split {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) {Z : Frame₃ F} (hZ : IsNeg Z) :
    formOfSection₂ u m s j Z = formOfSection₂ u m s j (standardFrame₂ (stdCoord Z)) / detProd (lowBlock Z) ^ (2 * m) := by
  obtain ⟨e, hD, hd⟩ := splitFrame hZ
  have := frm_hom u hs j (standardFrame₂ (stdCoord Z)) (lowBlock Z) (neg_std hD) hd
  rw [← e] at this
  rw [← this, mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]

theorem hol_std (hp : PiHol) {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) {ζ₀ : PlacewiseMatrixTwo F}
    (hD : InDom ζ₀) : DifferentiableAt ℂ (fun ζ => formOfSection₂ u m s j (standardFrame₂ ζ)) ζ₀ := by
  obtain ⟨i, hc⟩ := ex_chart ω a (u.π j (standardFrame₂ ζ₀))
  obtain ⟨U, hU, h0, hin, hφ, hev⟩ := hp F X Y f ω a u j i ζ₀ hD hc
  have hn := hU.mem_nhds h0
  have h1 : DifferentiableAt ℂ (fun ζ => evZ u j _ (s i) (standardFrame₂ ζ)) ζ₀ := (hev (s i)).differentiableAt hn
  have h2 : DifferentiableAt ℂ (fun ζ => u.φ i j (standardFrame₂ ζ) ^ m) ζ₀ := (hφ.differentiableAt hn).fun_pow m
  have h3 : u.φ i j (standardFrame₂ ζ₀) ^ m ≠ 0 := pow_ne_zero m (u.φ_ne i j _ (neg_std hD) hc)
  refine (h1.fun_mul (h2.fun_inv h3)).congr_of_eventuallyEq ?_
  filter_upwards [hn] with ζ hζ
  rw [val_eq u hs (neg_std (hin ζ hζ).1) (hin ζ hζ).2, div_eq_mul_inv]

theorem frm_hol (hp : PiHol) {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) :
    DifferentiableOn ℂ (formOfSection₂ u m s j) {Z | IsNeg Z} := by
  intro Z₀ hZ₀
  obtain ⟨_, hD, hd⟩ := splitFrame hZ₀
  have h1 : DifferentiableAt ℂ (fun Z => formOfSection₂ u m s j (standardFrame₂ (stdCoord Z))) Z₀ := (hol_std u hp hs j hD).comp Z₀ (differentiableAt_stdCoord₂ hZ₀)
  have h2 : DifferentiableAt ℂ (fun Z => detProd (lowBlock Z) ^ (2 * m)) Z₀ := (differentiableAt_detProd_lowBlock₂ Z₀).fun_pow _
  have h3 : detProd (lowBlock Z₀) ^ (2 * m) ≠ 0 := pow_ne_zero _ hd
  refine (h1.fun_mul (h2.fun_inv h3)).differentiableWithinAt.congr_of_eventuallyEq ?_
    (by rw [frm_split u hs j hZ₀, div_eq_mul_inv])
  filter_upwards [self_mem_nhdsWithin] with Z hZ
  rw [frm_split u hs j hZ, div_eq_mul_inv]

end U
end HolomorphicFrames

theorem sectionsAreForms_of_holomorphic (hp : PiHol) : SectionsAreForms := by
  intro F _ _ _ X Y _ f _ ω a _ u m s hs
  exact ⟨HolomorphicFrames.formOfSection₂ u m s, fun j => ⟨HolomorphicFrames.frm_hol u hp hs j, fun Z h hZ hd => HolomorphicFrames.frm_hom u hs j Z h hZ hd,
    fun γ hγ Z hZ => HolomorphicFrames.frm_inv u hs j γ hγ Z hZ⟩, HolomorphicFrames.repForm u hs⟩

end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev algOn jpA evA rho)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UniformisedCompactification.FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem actF_val_one (Z : Frame₃ F) : actF (1 : GL RankFourIndex F).val Z = Z := by
  funext w; simp [actF]

def ptOf (u : Unif F f ω a) (j : u.J) (Z : Frame₃ F) (hZ : IsNeg Z) : ComplexPointsOver f := ⟨u.π j Z, u.ovr j Z hZ⟩

theorem chartAt (ho : Osgood) [hs : SmoothOfRelativeDimension (domainDim F) f] (u : Unif F f ω a) (j : u.J)
    (Z₀ : Frame₃ F) (hZ₀ : IsNeg Z₀) (i : ω.I) (hi : In (ptOf u j Z₀ hZ₀) (a ⁻¹ᵁ ω.U i)) :
    ∃ (W : Y.Opens) (_ : IsAffineOpen W) (γ : GL RankFourIndex F) (O : Set (Fin (domainDim F) → ℂ))
      (ψ : (Fin (domainDim F) → ℂ) → (Fin (domainDim F) → ℂ)) (v : (Fin (domainDim F) → ℂ) → Frame₃ F)
      (q : (Fin (domainDim F) → ℂ) → ComplexPointsOver f) (r : ℝ),
      W ≤ a ⁻¹ᵁ ω.U i ∧ γ ∈ u.Γ j ∧ IsBottomBlockInvertible (actF γ.val Z₀) ∧ IsOpen O ∧ flatTauCoord₂ (actF γ.val Z₀) ∈ O ∧
      ψ (flatTauCoord₂ (actF γ.val Z₀)) = 0 ∧ DifferentiableOn ℂ ψ O ∧ (∀ x ∈ O, ψ x ∈ ball 0 r ∧ flatTauCoord₂ (v (ψ x)) = x) ∧
      DifferentiableOn ℂ v (ball 0 r) ∧ DifferentiableOn ℂ (fun z => u.φ i j (v z)) (ball 0 r) ∧
      (∀ z ∈ ball (0 : Fin (domainDim F) → ℂ) r, IsNeg (v z) ∧ (q z).1 = u.π j (v z) ∧ In (q z) W) ∧
      (∀ b : Γ(Y, W), DifferentiableOn ℂ (fun z => ev W b (q z)) (ball 0 r)) ∧ q 0 = ptOf u j Z₀ hZ₀ ∧
      Set.InjOn q (ball 0 r) ∧ 0 < r ∧
      ∀ ε > 0, ∀ᶠ p in 𝓝 (ptOf u j Z₀ hZ₀), ∃ z ∈ ball (0 : Fin (domainDim F) → ℂ) (min r ε), q z = p := by
  obtain ⟨W, hW, hy, hle, hst⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_std hs hi
  let := algOn f W
  have : Algebra.IsStandardSmoothOfRelativeDimension (domainDim F) ℂ Γ(Y, W) := hst.toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := Γ(Y, W)) (domainDim F)
  have hfin : Algebra.FiniteType ℂ Γ(Y, W) := inferInstance
  have hf : (hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ f = specMapOfRingHom₂ (algebraMap ℂ Γ(Y, W)) := UnitarySimilitudeShimura.AutomorphicAmpleness.fromSpec_f hW
  have hU : ⊤ ≤ ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) ⁻¹ᵁ ω.U i := by
    intro p _
    change ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) p ∈ ω.U i
    rw [Scheme.Hom.comp_apply]
    exact hle (hW.range_fromSpec ▸ Set.mem_range_self _ : _ ∈ (W : Set Y))
  obtain ⟨c, j', v, hv, hφv, hz⟩ := u.hol i Γ(Y, W) (domainDim F) hW.fromSpec (evA (ptOf u j Z₀ hZ₀) W hy) hf hU
  have hA : algebraMap ℂ Γ(Y, W) = rho f W := rfl
  obtain ⟨q, hq⟩ : ∃ q : (Fin (domainDim F) → ℂ) → ComplexPointsOver f, q = fun z => jpA hW hA (c.σ z) := ⟨_, rfl⟩
  have hq1 : ∀ z ∈ ball (0 : Fin (domainDim F) → ℂ) c.r, (q z).1 = u.π j' (v z) := fun z hz' => by
    rw [(hz z hz').2, hq]; rfl
  have hqW : ∀ z, In (q z) W := fun z => by rw [hq]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hW hA _
  have hev : ∀ z b, ev W b (q z) = c.σ z b := fun z b => by rw [hq]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom hW hA _ b
  have hq0 : q 0 = ptOf u j Z₀ hZ₀ := by
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hW (hqW 0) hy fun b => ?_
    rw [hev, c.ctr, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]
  have h00 : (0 : Fin (domainDim F) → ℂ) ∈ ball 0 c.r := mem_ball_self c.pos
  have e0 : u.π j Z₀ = u.π j' (v 0) := by rw [← hq1 0 h00, hq0]; rfl
  obtain ⟨rfl, γ, hγ, h₀, hh₀, e₀⟩ := (u.eq_iff j j' Z₀ (v 0) hZ₀ (hz 0 h00).1).1 e0
  have hbot : IsBottomBlockInvertible (actF γ.val Z₀) := isBottomBlockInvertible_of_chg (by rw [← e₀]; exact isBottomBlockInvertible_of_neg (hz 0 h00).1)
  have hgd : DifferentiableOn ℂ (fun z => flatTauCoord₂ (v z)) (ball 0 c.r) := fun z hz' =>
    (differentiableAt_flatTauCoord₂ v z (hv.differentiableAt (isOpen_ball.mem_nhds hz')) (isBottomBlockInvertible_of_neg (hz z hz').1)).differentiableWithinAt
  have hinj : Set.InjOn q (ball 0 c.r) := fun z hz1 z' hz2 e =>
    c.inj hz1 hz2 (AlgHom.ext fun b => by rw [← hev, ← hev, e])
  have hginj : Set.InjOn (fun z => flatTauCoord₂ (v z)) (ball 0 c.r) := fun z hz1 z' hz2 e => by
    obtain ⟨h, hh, e'⟩ := exists_changeFrame_of_flatTauCoord_eq (isBottomBlockInvertible_of_neg (hz z hz1).1) (isBottomBlockInvertible_of_neg (hz z' hz2).1) e
    refine hinj hz1 hz2 (Subtype.ext ?_)
    rw [hq1 z hz1, hq1 z' hz2]
    exact (u.eq_iff j j (v z) (v z') (hz z hz1).1 (hz z' hz2).1).2 ⟨rfl, 1, one_mem _, h, hh, by rw [actF_val_one]; exact e'⟩
  obtain ⟨O, ψ, hO, hgO, hψ0, hψd, hψ⟩ := locInv ho _ c.pos hgd hginj
  have hg0 : flatTauCoord₂ (v 0) = flatTauCoord₂ (actF γ.val Z₀) := by rw [e₀, flatTauCoord_changeFrame _ (det_ne_zero_of_detProd_ne_zero₂ h₀ hh₀)]
  refine ⟨W, hW, γ, O, ψ, v, q, c.r, hle, hγ, hbot, hO, hg0 ▸ hgO, hg0 ▸ hψ0, hψd, hψ, hv, hφv,
    fun z hz' => ⟨(hz z hz').1, hq1 z hz', hqW z⟩, fun b => (c.hol b).congr fun z _ => hev z b, hq0, hinj,
    c.pos, fun ε hε => ?_⟩
  obtain ⟨S, ε', hε', hS⟩ := c.nhd ε hε
  have e1 : ∀ᶠ p in 𝓝 (ptOf u j Z₀ hZ₀), ∀ s ∈ S, ‖ev W s p - ev W s (ptOf u j Z₀ hZ₀)‖ < ε' := by
    rw [Filter.eventually_all_finset]
    intro s _
    have := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont s hy).tendsto
    rw [Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this ε' hε'
  filter_upwards [e1, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_in hy] with p h1 h2
  obtain ⟨z, hz', e⟩ := hS (evA p W h2) fun s hs' => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]; exact h1 s hs'
  exact ⟨z, hz', UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hW (hqW z) h2 fun b => by rw [hev, e, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]⟩

end UniformisedCompactification.FlatFrameCoordinates
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UniformisedCompactification.FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def detBot (Z : Frame₃ F) : ℂ := ∏ w, (Z w).toRows₂.det

theorem detBot_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Frame₃ F) (x : E)
    (hV : DifferentiableAt ℂ V x) : DifferentiableAt ℂ (fun p => detBot (V p)) x := by
  have he : ∀ w i j, DifferentiableAt ℂ (fun p => V p w i j) x := fun w i j =>
    (frameEntryCLM₃ w i j).differentiableAt.comp x hV
  simp only [detBot, det_fin_two, toRows₂, of_apply]
  classical
  exact (HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun w p => V p w (Sum.inr 0) 0 * V p w (Sum.inr 1) 1 - V p w (Sum.inr 0) 1 * V p w (Sum.inr 1) 0)
    fun w _ => (((he w _ _).fun_mul (he w _ _)).fun_sub ((he w _ _).fun_mul (he w _ _))).hasFDerivAt).differentiableAt

theorem detBot_ne {Z : Frame₃ F} (h : IsBottomBlockInvertible Z) : detBot Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => h w

theorem detBot_chg (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) : detBot (changeFrame₃ Z h) = detBot Z * detProd h := by
  simp only [detBot, detProd, changeFrame₃, toRows₂_mul, det_mul, Finset.prod_mul_distrib]

theorem isBottomBlockInvertible_nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Frame₃ F) (x : E)
    (hV : DifferentiableAt ℂ V x) (h : IsBottomBlockInvertible (V x)) : ∀ᶠ y in 𝓝 x, IsBottomBlockInvertible (V y) := by
  refine Filter.eventually_all.2 fun w => ?_
  have he : ∀ i j, ContinuousAt (fun p => V p w i j) x := fun i j =>
    ((frameEntryCLM₃ w i j).differentiableAt.comp x hV).continuousAt
  have hc : ContinuousAt (fun p => (V p w).toRows₂.det) x := by
    simp only [det_fin_two, toRows₂, of_apply]
    exact ((he _ _).mul (he _ _)).sub ((he _ _).mul (he _ _))
  exact hc.eventually_ne (h w)

theorem chg_chg_inv (Z : Frame₃ F) {h : PlacewiseMatrixTwo F} (hh : ∀ w, (h w).det ≠ 0) :
    changeFrame₃ (changeFrame₃ Z h) (fun w => (h w)⁻¹) = Z := by
  funext w
  simp only [changeFrame₃, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hh w)), Matrix.mul_one]

theorem act_inv_act (γ : GL RankFourIndex F) (Z : Frame₃ F) : actF (γ⁻¹).val (actF γ.val Z) = Z := by
  funext w
  simp only [actF, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp

theorem neg_back {γ : GL RankFourIndex F} (hγ : IsUni γ⁻¹) {X : Frame₃ F} {h : PlacewiseMatrixTwo F} (hh : ∀ w, (h w).det ≠ 0)
    (H : IsNeg (changeFrame₃ (actF γ.val X) h)) : IsNeg (actF γ.val X) ∧ IsNeg X := by
  have h1 : IsNeg (actF γ.val X) := by
    have := isNeg_changeFrame H (h := fun w => (h w)⁻¹) fun w => by
      rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (hh w)
    rwa [chg_chg_inv _ hh] at this
  refine ⟨h1, ?_⟩
  have := isNeg_actF hγ h1
  rwa [act_inv_act] at this

end UniformisedCompactification.FlatFrameCoordinates
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UniformisedCompactification.FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem exists_chart (u : Unif F f ω a) (j : u.J) (Z : Frame₃ F) (hZ : IsNeg Z) :
    ∃ i, In (ptOf u j Z hZ) (a ⁻¹ᵁ ω.U i) := by
  have : a ((ptOf u j Z hZ).1 (IsLocalRing.closedPoint ℂ)) ∈ (⨆ i, ω.U i) := by rw [ω.cov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  exact ⟨i, (UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff _ _).2 hi⟩

theorem tendsto_pt (ho : Osgood) [SmoothOfRelativeDimension (domainDim F) f] (u : Unif F f ω a) (j : u.J)
    (Z : ℕ → Frame₃ F) (Z₀ : Frame₃ F) (hZ : ∀ m, IsNeg (Z m)) (hZ₀ : IsNeg Z₀) (hl : Tendsto Z atTop (𝓝 Z₀)) :
    Tendsto (fun m => ptOf u j (Z m) (hZ m)) atTop (𝓝 (ptOf u j Z₀ hZ₀)) := by
  obtain ⟨i, hi⟩ := exists_chart u j Z₀ hZ₀
  obtain ⟨W, hW, γ, O, ψ, v, q, r, hle, hγ, hbot, hO, hO0, hψ0, hψd, hψ, hv, hφv, hvq, hevq, hq0, hinj, hr, -⟩ :=
    chartAt ho u j Z₀ hZ₀ i hi
  have hdμ := differentiableAt_flatTauCoord₂ _ Z₀ (act_diff γ.val Z₀) hbot
  have e1 : ∀ᶠ m in atTop, IsBottomBlockInvertible (actF γ.val (Z m)) ∧ flatTauCoord₂ (actF γ.val (Z m)) ∈ O :=
    hl.eventually ((isBottomBlockInvertible_nhds _ Z₀ (act_diff γ.val Z₀) hbot).and
      (hdμ.continuousAt.preimage_mem_nhds (hO.mem_nhds hO0)))
  have hψc : ContinuousAt ψ (flatTauCoord₂ (actF γ.val Z₀)) := (hψd.differentiableAt (hO.mem_nhds hO0)).continuousAt
  have hz : Tendsto (fun m => ψ (flatTauCoord₂ (actF γ.val (Z m)))) atTop (𝓝 0) := by
    rw [← hψ0]; exact hψc.tendsto.comp (hdμ.continuousAt.tendsto.comp hl)
  have h00 : (0 : Fin (domainDim F) → ℂ) ∈ ball 0 r := mem_ball_self hr
  have hp0 : In (ptOf u j Z₀ hZ₀) W := hq0 ▸ (hvq 0 h00).2.2
  have hq : Tendsto (fun m => q (ψ (flatTauCoord₂ (actF γ.val (Z m))))) atTop (𝓝 (ptOf u j Z₀ hZ₀)) := by
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.tendsto_of_aff hW hp0 (e1.mono fun m hm => (hvq _ (hψ _ hm.2).1).2.2) fun b => ?_
    have hc : ContinuousAt (fun z => ev W b (q z)) 0 := ((hevq b).differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
    have := hc.tendsto.comp hz
    rwa [Function.comp_def, hq0] at this
  refine hq.congr' (e1.mono fun m ⟨hb, hm⟩ => ?_)
  obtain ⟨hz1, hz2⟩ := hψ _ hm
  obtain ⟨h, hh, e⟩ := exists_changeFrame_of_flatTauCoord_eq hb (isBottomBlockInvertible_of_neg (hvq _ hz1).1) hz2.symm
  refine Subtype.ext ?_
  rw [(hvq _ hz1).2.1]
  exact ((u.eq_iff j j _ _ (hZ m) (hvq _ hz1).1).2 ⟨rfl, γ, hγ, h, hh, e⟩).symm

end UniformisedCompactification.FlatFrameCoordinates
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UniformisedCompactification.FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem not_noLim (ho : Osgood) [SmoothOfRelativeDimension (domainDim F) f] (u : Unif F f ω a) (j j₀ : u.J)
    (Z : ℕ → Frame₃ F) (Z₀ : Frame₃ F) (hZ : ∀ m, IsNeg (Z m)) (hZ₀ : IsNeg Z₀)
    (hl : Tendsto (fun m => ptOf u j (Z m) (hZ m)) atTop (𝓝 (ptOf u j₀ Z₀ hZ₀))) : ¬ NoLim (u.Γ j) Z := by
  classical
  obtain ⟨i, hi⟩ := exists_chart u j₀ Z₀ hZ₀
  obtain ⟨W, hW, γ, O, ψ, v, q, r, hle, hγ, hbot, hO, hO0, hψ0, hψd, hψ, hv, hφv, hvq, hevq, hq0, hinj, hr, hnhd⟩ :=
    chartAt ho u j₀ Z₀ hZ₀ i hi
  let z : ℕ → (Fin (domainDim F) → ℂ) := fun m =>
    if h : ∃ z ∈ ball (0 : Fin (domainDim F) → ℂ) r, q z = ptOf u j (Z m) (hZ m) then h.choose else 0
  have hzs : ∀ m, (∃ z ∈ ball (0 : Fin (domainDim F) → ℂ) r, q z = ptOf u j (Z m) (hZ m)) →
      z m ∈ ball 0 r ∧ q (z m) = ptOf u j (Z m) (hZ m) := fun m h => by
    simp only [z, dif_pos h]; exact h.choose_spec
  have hev : ∀ ε > 0, ∀ᶠ m in atTop, z m ∈ ball 0 r ∧ q (z m) = ptOf u j (Z m) (hZ m) ∧ ‖z m‖ < ε := by
    intro ε hε
    filter_upwards [hl.eventually (hnhd ε hε)] with m ⟨z', hz', e⟩
    have hz'r : z' ∈ ball (0 : Fin (domainDim F) → ℂ) r := ball_subset_ball (min_le_left _ _) hz'
    obtain ⟨h1, h2⟩ := hzs m ⟨z', hz'r, e⟩
    have : z m = z' := hinj h1 hz'r (h2.trans e.symm)
    refine ⟨h1, h2, ?_⟩
    rw [this]
    have := mem_ball_zero_iff.1 hz'
    exact this.trans_le (min_le_right _ _)
  have htz : Tendsto z atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hev ε hε] with m hm
    simpa [dist_eq_norm] using hm.2.2
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hev r hr)
  have H : ∀ m, ∃ γ' ∈ u.Γ j, ∃ h, detProd h ≠ 0 ∧ v (z (m + M)) = changeFrame₃ (actF γ'.val (Z (m + M))) h := by
    intro m
    obtain ⟨h1, h2, -⟩ := hM (m + M) (Nat.le_add_left _ _)
    have e : u.π j (Z (m + M)) = u.π j₀ (v (z (m + M))) := by
      rw [← (hvq _ h1).2.1, h2]; rfl
    exact ((u.eq_iff j j₀ _ _ (hZ _) (hvq _ h1).1).1 e).2
  choose γ' hγ' h' hh' e' using H
  intro hN
  apply hN (v 0) (fun m => m + M) γ' h' (hvq 0 (mem_ball_self hr)).1 (strictMono_id.add_const M) hγ' hh'
  have hc : ContinuousAt v 0 := (hv.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
  have := hc.tendsto.comp (htz.comp (tendsto_add_atTop_nat M))
  refine this.congr fun m => ?_
  exact e' m

end UniformisedCompactification.FlatFrameCoordinates

namespace UniformisedCompactification
open FlatFrameCoordinates

theorem alTop (ho : Osgood) : UniformisationContinuousOpen := by
  intro F _ _ _ X Y _ f _ ω a _ u
  refine ⟨fun j Z Z₀ U h₀ hZ hZ₀ hl => ?_, fun j j₀ Z Z₀ U h₀ h hU hZ hZ₀ ht => ?_⟩
  · have hp := tendsto_pt ho u j Z Z₀ hZ hZ₀ hl
    refine ⟨hp.eventually (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_in (f := f) (y := ptOf u j Z₀ hZ₀) h₀), fun h t => ?_⟩
    have := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont t (y := ptOf u j Z₀ hZ₀) h₀).tendsto.comp hp
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of t (y := ptOf u j Z₀ hZ₀) h₀] at this
    refine this.congr fun m => ?_
    exact UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of t (y := ptOf u j (Z m) (hZ m)) (h m)
  · refine not_noLim ho u j j₀ Z Z₀ hZ hZ₀ ?_
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.tendsto_of_aff hU (y := ptOf u j₀ Z₀ hZ₀) h₀ (Filter.Eventually.of_forall h) fun b => ?_
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of b (y := ptOf u j₀ Z₀ hZ₀) h₀]
    refine (ht b).congr fun m => ?_
    exact (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of b (y := ptOf u j (Z m) (hZ m)) (h m)).symm

end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UniformisedCompactification
open FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem piHol (ho : Osgood) : PiHol := by
  intro F _ _ _ X Y _ f _ ω a _ u j i ζ₀ hd hi
  have hZ₀ : IsNeg (standardFrame₂ ζ₀) := (neg_std_iff ζ₀).2 hd
  obtain ⟨W, hW, γ, O, ψ, v, q, r, hle, hγ, hbot, hO, hO0, hψ0, hψd, hψ, hv, hφv, hvq, hevq, hq0, hinj, hr, -⟩ :=
    chartAt ho u j (standardFrame₂ ζ₀) hZ₀ i hi
  have hγi : IsUni γ⁻¹ := (u.ari j).uni _ (inv_mem hγ)
  obtain ⟨μ, hμ⟩ : ∃ μ : PlacewiseMatrixTwo F → (Fin (domainDim F) → ℂ), μ = fun ζ => flatTauCoord₂ (actF γ.val (standardFrame₂ ζ)) := ⟨_, rfl⟩
  have key : ∀ ζ, IsBottomBlockInvertible (actF γ.val (standardFrame₂ ζ)) → μ ζ ∈ O → ∃ hS : IsNeg (standardFrame₂ ζ), InDom ζ ∧
      ptOf u j (standardFrame₂ ζ) hS = q (ψ (μ ζ)) ∧
      u.φ i j (standardFrame₂ ζ) = u.φ i j (v (ψ (μ ζ))) * (detBot (actF γ.val (standardFrame₂ ζ)) * (detBot (v (ψ (μ ζ))))⁻¹) ^ 2 := by
    intro ζ hb hm
    obtain ⟨hz1, hz2⟩ := hψ _ hm
    have hvn := (hvq _ hz1).1
    obtain ⟨h, hh, e⟩ := exists_changeFrame_of_flatTauCoord_eq hb (isBottomBlockInvertible_of_neg hvn) (by rw [hz2, hμ])
    obtain ⟨hA, hS⟩ := neg_back hγi (det_ne_zero_of_detProd_ne_zero₂ h hh) (e ▸ hvn)
    have hπ : u.π j (standardFrame₂ ζ) = u.π j (v (ψ (μ ζ))) := (u.eq_iff j j _ _ hS hvn).2 ⟨rfl, γ, hγ, h, hh, e⟩
    refine ⟨hS, (neg_std_iff ζ).1 hS, Subtype.ext ?_, ?_⟩
    · rw [(hvq _ hz1).2.1]; exact hπ
    · have hD : detBot (actF γ.val (standardFrame₂ ζ)) ≠ 0 := detBot_ne hb
      rw [e, detBot_chg, u.φ_hom _ _ _ _ hA hh, u.φ_inv _ _ _ hS _ hγ]
      field_simp
  have hUo : IsOpen {ζ | IsBottomBlockInvertible (actF γ.val (standardFrame₂ ζ)) ∧ μ ζ ∈ O} := by
    refine isOpen_iff_mem_nhds.2 fun ζ ⟨hb, hm⟩ => ?_
    have hdμ : DifferentiableAt ℂ μ ζ := by rw [hμ]; exact differentiableAt_flatTauCoord₂ _ ζ (actStd_diff γ.val ζ) hb
    exact (isBottomBlockInvertible_nhds _ ζ (actStd_diff γ.val ζ) hb).and (hdμ.continuousAt.preimage_mem_nhds (hO.mem_nhds hm))
  have hdz : ∀ ζ, IsBottomBlockInvertible (actF γ.val (standardFrame₂ ζ)) → μ ζ ∈ O → DifferentiableAt ℂ (fun ζ => ψ (μ ζ)) ζ := by
    intro ζ hb hm
    have hdμ : DifferentiableAt ℂ μ ζ := by rw [hμ]; exact differentiableAt_flatTauCoord₂ _ ζ (actStd_diff γ.val ζ) hb
    exact (hψd.differentiableAt (hO.mem_nhds hm)).comp ζ hdμ
  refine ⟨{ζ | IsBottomBlockInvertible (actF γ.val (standardFrame₂ ζ)) ∧ μ ζ ∈ O}, hUo, ⟨hbot, by rw [hμ]; exact hO0⟩,
    fun ζ ⟨hb, hm⟩ => ?_, ?_, fun t => ?_⟩
  · obtain ⟨hS, hD, hp, -⟩ := key ζ hb hm
    refine ⟨hD, ?_⟩
    have := ((hvq _ (hψ _ hm).1).2.2).mono hle
    rw [← hp] at this
    exact this
  · have hG : DifferentiableOn ℂ (fun ζ => u.φ i j (v (ψ (μ ζ))) *
        (detBot (actF γ.val (standardFrame₂ ζ)) * (detBot (v (ψ (μ ζ))))⁻¹) ^ 2) {ζ | IsBottomBlockInvertible (actF γ.val (standardFrame₂ ζ)) ∧ μ ζ ∈ O} := by
      intro ζ ⟨hb, hm⟩
      have hzb := (hψ _ hm).1
      have h1 := (hφv.differentiableAt (isOpen_ball.mem_nhds hzb)).comp ζ (hdz ζ hb hm)
      have h2 : DifferentiableAt ℂ (fun ζ => v (ψ (μ ζ))) ζ :=
        (hv.differentiableAt (isOpen_ball.mem_nhds hzb)).comp ζ (hdz ζ hb hm)
      have h3 := detBot_diff (fun ζ' => actF γ.val (standardFrame₂ ζ')) ζ (actStd_diff γ.val ζ)
      have h4 := detBot_diff (fun ζ' => v (ψ (μ ζ'))) ζ h2
      exact (h1.mul ((h3.mul (h4.inv (detBot_ne (isBottomBlockInvertible_of_neg (hvq _ hzb).1)))).pow 2)).differentiableWithinAt
    exact hG.congr fun ζ ⟨hb, hm⟩ => (key ζ hb hm).2.2.2
  · have hG : DifferentiableOn ℂ (fun ζ => ev W (Y.presheaf.map (homOfLE hle).op t) (q (ψ (μ ζ))))
        {ζ | IsBottomBlockInvertible (actF γ.val (standardFrame₂ ζ)) ∧ μ ζ ∈ O} := by
      intro ζ ⟨hb, hm⟩
      have hzb := (hψ _ hm).1
      exact (((hevq _).differentiableAt (isOpen_ball.mem_nhds hzb)).comp ζ (hdz ζ hb hm)).differentiableWithinAt
    refine hG.congr fun ζ ⟨hb, hm⟩ => ?_
    obtain ⟨hS, -, hp, -⟩ := key ζ hb hm
    have hin := (hvq _ (hψ _ hm).1).2.2
    show ev _ t (ptOf u j (standardFrame₂ ζ) hS) = _
    rw [hp, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res hle t hin]
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open UnitaryShimuraModels (evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UniformisedCompactification.ComplexPointSections
variable {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {T : Type} [CommRing T] [Algebra ℂ T]

theorem spm_comp_comp_eq_id (y : Sp T ⟶ Y) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T)) (σ : T →ₐ[ℂ] ℂ) :
    (specMapOfRingHom₂ σ.toRingHom ≫ y) ≫ f = 𝟙 _ := by
  rw [Category.assoc, hy]
  have : (σ.toRingHom).comp (algebraMap ℂ T) = RingHom.id ℂ := by
    ext c; simp
  simp only [specMapOfRingHom₂]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, this]
  simp

def complexPointOfAlgHom (y : Sp T ⟶ Y) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T)) (σ : T →ₐ[ℂ] ℂ) : ComplexPointsOver f :=
  ⟨specMapOfRingHom₂ σ.toRingHom ≫ y, spm_comp_comp_eq_id y hy σ⟩

theorem exists_ev_complexPointOfAlgHom_mul_pow_eq (y : Sp T ⟶ Y) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T)) (U : Y.Opens) (b : Γ(Y, U)) (σ₀ : T →ₐ[ℂ] ℂ)
    (h₀ : In (complexPointOfAlgHom y hy σ₀) U) : ∃ (g a : T) (n : ℕ), σ₀ g ≠ 0 ∧ ∀ σ : T →ₐ[ℂ] ℂ, σ g ≠ 0 →
      In (complexPointOfAlgHom y hy σ) U ∧ ev U b (complexPointOfAlgHom y hy σ) * σ g ^ n = σ a := by
  have hx₀ := (UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff _ _).1 h₀
  obtain ⟨O, ⟨g, rfl⟩, hxg, hle⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (specMapOfRingHom₂ σ₀.toRingHom) (IsLocalRing.closedPoint ℂ) ∈ ((y ⁻¹ᵁ U : (Sp T).Opens) : Set (Sp T)) from by
      have e := Scheme.Hom.comp_apply (specMapOfRingHom₂ σ₀.toRingHom) y (show Sp ℂ from IsLocalRing.closedPoint ℂ)
      show y _ ∈ U
      rw [← e]
      exact hx₀) (y ⁻¹ᵁ U).isOpen
  have hg₀ : σ₀ g ≠ 0 := by
    intro h0
    apply hxg
    show σ₀ g ∈ IsLocalRing.maximalIdeal ℂ
    rw [h0]
    exact zero_mem _
  let L := Localization.Away g
  let ι : T →+* L := algebraMap T L
  have hx : ⊤ ≤ (specMapOfRingHom₂ ι ≫ y) ⁻¹ᵁ U := by
    intro p _
    show (specMapOfRingHom₂ ι ≫ y) p ∈ U
    rw [Scheme.Hom.comp_apply]
    apply hle
    show ι g ∉ (p : PrimeSpectrum L).asIdeal
    intro h
    exact (p : PrimeSpectrum L).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit g))
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g (evalAt (specMapOfRingHom₂ ι ≫ y) U hx b)
  refine ⟨g, a, n, hg₀, fun σ hσ => ?_⟩
  have hu : IsUnit (σ.toRingHom g) := isUnit_iff_ne_zero.2 hσ
  let σL : L →+* ℂ := IsLocalization.Away.lift g hu
  have hσL : σL.comp ι = σ.toRingHom := IsLocalization.Away.lift_comp g hu
  have he : specMapOfRingHom₂ σ.toRingHom ≫ y = specMapOfRingHom₂ σL ≫ specMapOfRingHom₂ ι ≫ y := by
    rw [← hσL]
    simp only [specMapOfRingHom₂]
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hin : In (complexPointOfAlgHom y hy σ) U := by
    intro p _
    show (complexPointOfAlgHom y hy σ).1 p ∈ U
    rw [show (complexPointOfAlgHom y hy σ).1 = specMapOfRingHom₂ σ.toRingHom ≫ y from rfl, he, Scheme.Hom.comp_apply]
    exact hx trivial
  refine ⟨hin, ?_⟩
  have key : ∀ (z : Sp ℂ ⟶ Y) (_ : z = specMapOfRingHom₂ σL ≫ specMapOfRingHom₂ ι ≫ y) (h : ⊤ ≤ z ⁻¹ᵁ U),
      evalAt z U h b = σL (evalAt (specMapOfRingHom₂ ι ≫ y) U hx b) := by
    rintro _ rfl h
    exact UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_spm_comp σL (specMapOfRingHom₂ ι ≫ y) U hx h b
  rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of b hin, key (complexPointOfAlgHom y hy σ).1 he hin]
  have h1 := congrArg σL ha
  rw [map_mul, map_pow] at h1
  have h2 : ∀ t : T, σL (algebraMap T L t) = σ t := fun t => RingHom.congr_fun hσL t
  rw [h2, h2] at h1
  exact h1

abbrev UpperHalfPlaneSet₂ : Set ℂ := {v : ℂ | 0 < v.im}

theorem hp_open : IsOpen UpperHalfPlaneSet₂ := isOpen_lt continuous_const Complex.continuous_im

theorem differentiableAt_ev_complexPointOfAlgHom (y : Sp T ⟶ Y) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T)) (s : ℂ → (T →ₐ[ℂ] ℂ))
    (hs : ∀ t : T, DifferentiableOn ℂ (fun v => s v t) UpperHalfPlaneSet₂) {v₀ : ℂ} (hv₀ : v₀ ∈ UpperHalfPlaneSet₂) (U : Y.Opens)
    (b : Γ(Y, U)) (h₀ : In (complexPointOfAlgHom y hy (s v₀)) U) :
    (∀ᶠ v in 𝓝 v₀, In (complexPointOfAlgHom y hy (s v)) U) ∧ DifferentiableAt ℂ (fun v => ev U b (complexPointOfAlgHom y hy (s v))) v₀ := by
  obtain ⟨g, a, n, hg, H⟩ := exists_ev_complexPointOfAlgHom_mul_pow_eq y hy U b (s v₀) h₀
  have hd : ∀ t : T, DifferentiableAt ℂ (fun v => s v t) v₀ := fun t =>
    (hs t).differentiableAt (hp_open.mem_nhds hv₀)
  have e1 : ∀ᶠ v in 𝓝 v₀, s v g ≠ 0 := (hd g).continuousAt.eventually_ne hg
  refine ⟨e1.mono fun v hv => (H (s v) hv).1, ?_⟩
  have h2 : DifferentiableAt ℂ (fun v => s v a / s v g ^ n) v₀ := (hd a).div ((hd g).pow n) (pow_ne_zero _ hg)
  refine h2.congr_of_eventuallyEq (e1.mono fun v hv => ?_)
  simp only
  rw [eq_div_iff (pow_ne_zero _ hv)]
  exact (H (s v) hv).2

theorem continuousAt_complexPointOfAlgHom (y : Sp T ⟶ Y) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T)) (s : ℂ → (T →ₐ[ℂ] ℂ))
    (hs : ∀ t : T, DifferentiableOn ℂ (fun v => s v t) UpperHalfPlaneSet₂) {v₀ : ℂ} (hv₀ : v₀ ∈ UpperHalfPlaneSet₂) :
    ContinuousAt (fun v => complexPointOfAlgHom y hy (s v)) v₀ := by
  have hx : (complexPointOfAlgHom y hy (s v₀)).1 (IsLocalRing.closedPoint ℂ) ∈ (⊤ : Y.Opens) := trivial
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset hx
  have hin : In (complexPointOfAlgHom y hy (s v₀)) W := (UnitarySimilitudeShimura.AutomorphicAmpleness.in_iff _ _).2 hxW
  refine UnitarySimilitudeShimura.AutomorphicAmpleness.tendsto_of_aff hW hin (differentiableAt_ev_complexPointOfAlgHom y hy s hs hv₀ W 0 hin).1 fun b => ?_
  exact (differentiableAt_ev_complexPointOfAlgHom y hy s hs hv₀ W b hin).2.continuousAt.tendsto
end UniformisedCompactification.ComplexPointSections
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev algOn jpA evA rho)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.ComplexPointSections
open FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

def centredCoord {n : ℕ} {W : Y.Opens} (t : Fin n → Γ(Y, W)) (y₀ p : ComplexPointsOver f) : Fin n → ℂ := fun k => ev W (t k) p - ev W (t k) y₀

theorem centredCoord_self₂ {n : ℕ} {W : Y.Opens} (t : Fin n → Γ(Y, W)) (y₀ : ComplexPointsOver f) : centredCoord t y₀ y₀ = 0 := by
  funext k; simp [centredCoord]

theorem secAt [hs : SmoothOfRelativeDimension (domainDim F) f] (u : Unif F f ω a) (j : u.J) (Z₀ : Frame₃ F) (hZ₀ : IsNeg Z₀) :
    ∃ (W : Y.Opens) (t : Fin (domainDim F) → Γ(Y, W)) (v : (Fin (domainDim F) → ℂ) → Frame₃ F) (r : ℝ) (γ : GL RankFourIndex F)
      (h₀ : PlacewiseMatrixTwo F), 0 < r ∧ In (ptOf u j Z₀ hZ₀) W ∧ DifferentiableOn ℂ v (ball 0 r) ∧
      (∀ z ∈ ball (0 : Fin (domainDim F) → ℂ) r, IsNeg (v z)) ∧ γ ∈ u.Γ j ∧ detProd h₀ ≠ 0 ∧
      v 0 = changeFrame₃ (actF γ.val Z₀) h₀ ∧ ∀ᶠ p in 𝓝 (ptOf u j Z₀ hZ₀), In p W ∧ centredCoord t (ptOf u j Z₀ hZ₀) p ∈ ball 0 r ∧
        u.π j (v (centredCoord t (ptOf u j Z₀ hZ₀) p)) = p.1 := by
  obtain ⟨i, hi⟩ := exists_chart u j Z₀ hZ₀
  obtain ⟨W, hW, hy, hle, hst⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_std hs hi
  let := algOn f W
  have : Algebra.IsStandardSmoothOfRelativeDimension (domainDim F) ℂ Γ(Y, W) := hst.toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := Γ(Y, W)) (domainDim F)
  have hfin : Algebra.FiniteType ℂ Γ(Y, W) := inferInstance
  have hf : (hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ f = specMapOfRingHom₂ (algebraMap ℂ Γ(Y, W)) := UnitarySimilitudeShimura.AutomorphicAmpleness.fromSpec_f hW
  have hU : ⊤ ≤ ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) ⁻¹ᵁ ω.U i := by
    intro p _
    change ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) p ∈ ω.U i
    rw [Scheme.Hom.comp_apply]
    exact hle (hW.range_fromSpec ▸ Set.mem_range_self _ : _ ∈ (W : Set Y))
  obtain ⟨c, j', v, hv, -, hz⟩ := u.hol i Γ(Y, W) (domainDim F) hW.fromSpec (evA (ptOf u j Z₀ hZ₀) W hy) hf hU
  have hA : algebraMap ℂ Γ(Y, W) = rho f W := rfl
  obtain ⟨q, hq⟩ : ∃ q : (Fin (domainDim F) → ℂ) → ComplexPointsOver f, q = fun z => jpA hW hA (c.σ z) := ⟨_, rfl⟩
  have hq1 : ∀ z ∈ ball (0 : Fin (domainDim F) → ℂ) c.r, (q z).1 = u.π j' (v z) := fun z hz' => by
    rw [(hz z hz').2, hq]; rfl
  have hqW : ∀ z, In (q z) W := fun z => by rw [hq]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hW hA _
  have hev : ∀ z b, ev W b (q z) = c.σ z b := fun z b => by rw [hq]; exact UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom hW hA _ b
  have hq0 : q 0 = ptOf u j Z₀ hZ₀ := by
    refine UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hW (hqW 0) hy fun b => ?_
    rw [hev, c.ctr, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]
  have h00 : (0 : Fin (domainDim F) → ℂ) ∈ ball 0 c.r := mem_ball_self c.pos
  have e0 : u.π j Z₀ = u.π j' (v 0) := by rw [← hq1 0 h00, hq0]; rfl
  obtain ⟨rfl, γ, hγ, h₀, hh₀, e₀⟩ := (u.eq_iff j j' Z₀ (v 0) hZ₀ (hz 0 h00).1).1 e0
  obtain ⟨t, ht⟩ := c.crd
  refine ⟨W, t, v, c.r, γ, h₀, c.pos, hy, hv, fun z hz' => (hz z hz').1, hγ, hh₀, e₀, ?_⟩
  obtain ⟨S, ε', hε', hS⟩ := c.nhd 1 one_pos
  have e1 : ∀ᶠ p in 𝓝 (ptOf u j Z₀ hZ₀), ∀ s ∈ S, ‖ev W s p - ev W s (ptOf u j Z₀ hZ₀)‖ < ε' := by
    rw [Filter.eventually_all_finset]
    intro s _
    have := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont s hy).tendsto
    rw [Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this ε' hε'
  filter_upwards [e1, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_in hy] with p h1 h2
  obtain ⟨z, hz', e⟩ := hS (evA p W h2) fun s hs' => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]; exact h1 s hs'
  have hzb : z ∈ ball (0 : Fin (domainDim F) → ℂ) c.r := ball_subset_ball (min_le_left _ _) hz'
  have hqp : q z = p := UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hW (hqW z) h2 fun b => by rw [hev, e, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]
  have hzc : centredCoord t (ptOf u j Z₀ hZ₀) p = z := by
    funext k
    simp only [centredCoord]
    rw [← hqp, hev, ht z hzb k, ← UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply _ W hy]
    ring
  rw [hzc]
  exact ⟨h2, hzb, by rw [← hq1 z hzb, hqp]⟩

theorem cov_of_sheets {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} (hp : Continuous p)
    (H : ∀ x : B, ∃ (V : Set B) (ι : Type) (s : ι → V → E), Nonempty ι ∧ IsOpen V ∧ x ∈ V ∧ (∀ i, Continuous (s i)) ∧
      (∀ i y, p (s i y) = y) ∧ (∀ e, p e ∈ V → ∃ i y, s i y = e) ∧ (∀ i i' y y', s i y = s i' y' → i = i') ∧
      ∀ i, IsOpen (Set.range (s i))) : IsCoveringMap p := by
  have key : ∀ x : B, ∃ (ι : Type) (_ : TopologicalSpace ι) (_ : DiscreteTopology ι) (t : Bundle.Trivialization ι p),
      x ∈ t.baseSet := by
    intro x
    obtain ⟨V, ι, s, hι, hVo, hxV, hsc, hps, hex, hdis, hop⟩ := H x
    let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    have : Nonempty (B → E) := ⟨fun _ => s hι.some ⟨x, hxV⟩⟩
    refine ⟨ι, inferInstance, inferInstance, hVo.trivializationDiscrete (fun i => Set.range (s i)) V
      (fun i W hW => ⟨fun h => (h.preimage hp).inter (hop i), fun h => ?_⟩) (fun i => ?_) (fun i => ?_) ?_ ?_, hxV⟩
    · have h1 : IsOpen ((s i) ⁻¹' (p ⁻¹' W ∩ Set.range (s i))) := h.preimage (hsc i)
      have h2 := hVo.isOpenMap_subtype_val _ h1
      convert h2 using 1
      ext b
      constructor
      · intro hb
        refine ⟨⟨b, hW hb⟩, ⟨?_, ⟨_, rfl⟩⟩, rfl⟩
        show p _ ∈ W
        rw [hps]
        exact hb
      · rintro ⟨y, ⟨hy, -⟩, rfl⟩
        have : p (s i y) ∈ W := hy
        rwa [hps] at this
    · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ e
      rw [hps, hps] at e
      rw [Subtype.ext e]
    · intro b hb
      exact ⟨s i ⟨b, hb⟩, ⟨_, rfl⟩, hps _ _⟩
    · intro i i' hne
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨y, rfl⟩ ⟨y', e⟩
      exact hne (hdis _ _ _ _ e.symm)
    · intro e he
      obtain ⟨i, y, rfl⟩ := hex e he
      exact Set.mem_iUnion.2 ⟨i, _, rfl⟩
  choose ι i1 i2 t ht using key
  exact IsCoveringMap.mk p ι t ht
end UniformisedCompactification.ComplexPointSections
end
end
section
namespace UniformisedCompactification
theorem alTop' : UniformisationContinuousOpen := alTop osgood
end UniformisedCompactification
end
section
namespace UniformisedCompactification
theorem piHol' : PiHol := piHol osgood
end UniformisedCompactification
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.ComplexPointSections
open FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

abbrev TauDomain₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Type := {ζ : PlacewiseMatrixTwo F // InDom ζ}

def frameTauCoord₂ (Z : Frame₃ F) : PlacewiseMatrixTwo F := fun w => matrixTauCoord₂ (Z w)

theorem frameTauCoord_standardFrame (ζ : PlacewiseMatrixTwo F) : frameTauCoord₂ (standardFrame₂ ζ) = ζ := by
  funext w
  simp [frameTauCoord₂, matrixTauCoord₂, standardFrame₂]

theorem frameTauCoord_changeFrame (Z : Frame₃ F) {h : PlacewiseMatrixTwo F} (hh : detProd h ≠ 0) : frameTauCoord₂ (changeFrame₃ Z h) = frameTauCoord₂ Z := by
  funext w
  exact matrixTauCoord_mul₂ _ _ (det_ne_zero_of_detProd_ne_zero₂ h hh w)

theorem exists_standardFrame_frameTauCoord_eq {Z : Frame₃ F} (hb : IsBottomBlockInvertible Z) : ∃ h : PlacewiseMatrixTwo F, detProd h ≠ 0 ∧ standardFrame₂ (frameTauCoord₂ Z) = changeFrame₃ Z h := by
  refine ⟨fun w => (Z w).toRows₂⁻¹, Finset.prod_ne_zero_iff.2 fun w _ => ?_, ?_⟩
  · rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (hb w)
  · funext w
    have e : ∀ (z : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ),
        z * h = fromRows (z.toRows₁ * h) (z.toRows₂ * h) := by
      intro z h
      conv_lhs => rw [← fromRows_toRows z]
      rw [fromRows_mul]
    simp only [standardFrame₂, changeFrame₃, frameTauCoord₂, matrixTauCoord₂]
    rw [e, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hb w))]

theorem neg_kap {Z : Frame₃ F} (hZ : IsNeg Z) : InDom (frameTauCoord₂ Z) ∧ ∃ h : PlacewiseMatrixTwo F, detProd h ≠ 0 ∧ standardFrame₂ (frameTauCoord₂ Z) = changeFrame₃ Z h := by
  obtain ⟨h, hh, e⟩ := exists_standardFrame_frameTauCoord_eq (isBottomBlockInvertible_of_neg hZ)
  exact ⟨(neg_std_iff _).1 (e ▸ isNeg_changeFrame hZ (det_ne_zero_of_detProd_ne_zero₂ h hh)), h, hh, e⟩

def mvMat (γ : GL RankFourIndex F) (ζ : PlacewiseMatrixTwo F) : PlacewiseMatrixTwo F := frameTauCoord₂ (actF γ.val (standardFrame₂ ζ))

theorem mv_spec {γ : GL RankFourIndex F} (hγ : IsUni γ) {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) :
    InDom (mvMat γ ζ) ∧ ∃ h : PlacewiseMatrixTwo F, detProd h ≠ 0 ∧ standardFrame₂ (mvMat γ ζ) = changeFrame₃ (actF γ.val (standardFrame₂ ζ)) h :=
  neg_kap (isNeg_actF hγ ((neg_std_iff ζ).2 hζ))

theorem mv_mul (g : GL RankFourIndex F) {g' : GL RankFourIndex F} (hg' : IsUni g') {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) :
    mvMat (g * g') ζ = mvMat g (mvMat g' ζ) := by
  obtain ⟨-, h, hh, e⟩ := mv_spec hg' hζ
  show frameTauCoord₂ (actF (g * g').val _) = frameTauCoord₂ (actF g.val (standardFrame₂ (mvMat g' ζ)))
  rw [e, AlgebraicBranchLifting.actF_changeFrame, frameTauCoord_changeFrame _ hh, Units.val_mul, AlgebraicBranchLifting.actF_mul]

theorem mv_one (ζ : PlacewiseMatrixTwo F) : mvMat 1 ζ = ζ := by
  simp only [mvMat]
  rw [FlatFrameCoordinates.actF_val_one, frameTauCoord_standardFrame]

theorem mv_inv {γ : GL RankFourIndex F} (hγ : IsUni γ) {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) : mvMat γ⁻¹ (mvMat γ ζ) = ζ := by
  rw [← mv_mul _ hγ hζ, inv_mul_cancel, mv_one]

theorem differentiableAt_frameTauCoord₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Frame₃ F) (x : E)
    (hV : DifferentiableAt ℂ V x) (hb : IsBottomBlockInvertible (V x)) : DifferentiableAt ℂ (fun p => frameTauCoord₂ (V p)) x := by
  have : DifferentiableAt ℂ (fun p => (fun w a b => frameTauCoord₂ (V p) w a b : InfinitePlace F → Fin 2 → Fin 2 → ℂ)) x :=
    differentiableAt_pi.2 fun w => differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b =>
      differentiableAt_matrixTauCoord₂ (fun p => V p w) x (fun i j => (frameEntryCLM₃ w i j).differentiableAt.comp x hV) (hb w) a b
  exact this

theorem std_diff (ζ : PlacewiseMatrixTwo F) : DifferentiableAt ℂ (fun ζ' : PlacewiseMatrixTwo F => standardFrame₂ ζ') ζ := by
  simpa only [AlgebraicBranchLifting.actF_one] using actStd_diff (1 : Matrix RankFourIndex RankFourIndex F) ζ

theorem std_cont : Continuous (fun ζ : PlacewiseMatrixTwo F => standardFrame₂ ζ) :=
  continuous_iff_continuousAt.2 fun ζ => (std_diff ζ).continuousAt

def mvDom (γ : GL RankFourIndex F) (hγ : IsUni γ) (ζ : TauDomain₂ F) : TauDomain₂ F := ⟨mvMat γ ζ.1, (mv_spec hγ ζ.2).1⟩

theorem continuous_mvDom (γ : GL RankFourIndex F) (hγ : IsUni γ) : Continuous (mvDom γ hγ) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun ζ => ?_) _
  have hneg := isNeg_actF hγ ((neg_std_iff ζ.1).2 ζ.2)
  have h1 : ContinuousAt (mvMat γ) ζ.1 :=
    (differentiableAt_frameTauCoord₂ (fun ζ' => actF γ.val (standardFrame₂ ζ')) ζ.1 (actStd_diff γ.val ζ.1) (isBottomBlockInvertible_of_neg hneg)).continuousAt
  exact ContinuousAt.comp (f := Subtype.val) h1 continuous_subtype_val.continuousAt

theorem pi_kap (u : Unif F f ω a) (j : u.J) {Z : Frame₃ F} (hZ : IsNeg Z) : u.π j (standardFrame₂ (frameTauCoord₂ Z)) = u.π j Z := by
  obtain ⟨hd, h, hh, e⟩ := neg_kap hZ
  exact ((u.eq_iff j j Z _ hZ ((neg_std_iff _).2 hd)).2
    ⟨rfl, 1, one_mem _, h, hh, by rw [FlatFrameCoordinates.actF_val_one]; exact e⟩).symm

theorem pi_mv (u : Unif F f ω a) (j : u.J) {γ : GL RankFourIndex F} (hγ : γ ∈ u.Γ j) {ζ : PlacewiseMatrixTwo F} (hζ : InDom ζ) :
    u.π j (standardFrame₂ (mvMat γ ζ)) = u.π j (standardFrame₂ ζ) := by
  obtain ⟨hd, h, hh, e⟩ := mv_spec ((u.ari j).uni γ hγ) hζ
  exact ((u.eq_iff j j _ _ ((neg_std_iff _).2 hζ) ((neg_std_iff _).2 hd)).2 ⟨rfl, γ, hγ, h, hh, e⟩).symm

theorem mv_of_eq (u : Unif F f ω a) {j j' : u.J} {ζ ζ' : PlacewiseMatrixTwo F} (hζ : InDom ζ) (hζ' : InDom ζ')
    (e : u.π j (standardFrame₂ ζ) = u.π j' (standardFrame₂ ζ')) : j = j' ∧ ∃ γ ∈ u.Γ j, ζ' = mvMat γ ζ := by
  obtain ⟨rfl, γ, hγ, h, hh, e'⟩ := (u.eq_iff j j' _ _ ((neg_std_iff _).2 hζ) ((neg_std_iff _).2 hζ')).1 e
  refine ⟨rfl, γ, hγ, ?_⟩
  calc ζ' = frameTauCoord₂ (standardFrame₂ ζ') := (frameTauCoord_standardFrame ζ').symm
    _ = mvMat γ ζ := by rw [e', frameTauCoord_changeFrame _ hh]; rfl

@[instance_reducible] def jTop (u : Unif F f ω a) : TopologicalSpace u.J := ⊥
attribute [local instance] jTop
theorem jDisc (u : Unif F f ω a) : DiscreteTopology u.J := ⟨rfl⟩
attribute [local instance] jDisc

def domainToPoints (u : Unif F f ω a) (e : u.J × TauDomain₂ F) : ComplexPointsOver f := ptOf u e.1 (standardFrame₂ e.2.1) ((neg_std_iff _).2 e.2.2)

theorem continuous_domainToPoints₂ [SmoothOfRelativeDimension (domainDim F) f] (u : Unif F f ω a) : Continuous (domainToPoints u) := by
  refine continuous_prod_of_discrete_left.2 fun j => ?_
  have h1 : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  have h2 : FirstCountableTopology (PlacewiseMatrixTwo F) := inferInstance
  have h3 : FirstCountableTopology (TauDomain₂ F) := Topology.IsInducing.subtypeVal.firstCountableTopology
  refine continuous_iff_seqContinuous.2 fun {x p} hx => ?_
  exact tendsto_pt osgood u j _ _ (fun m => (neg_std_iff _).2 (x m).2) ((neg_std_iff _).2 p.2) ((std_cont.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hx))
end UniformisedCompactification.ComplexPointSections
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.ComplexPointSections
open FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

attribute [local instance] jTop jDisc

theorem domainToPoints_val₂ (u : Unif F f ω a) (e : u.J × TauDomain₂ F) : (domainToPoints u e).1 = u.π e.1 (standardFrame₂ e.2.1) := rfl

theorem sheets [SmoothOfRelativeDimension (domainDim F) f] (hf : FreeProperlyDiscontinuous F) (u : Unif F f ω a) (x : ComplexPointsOver f) :
    ∃ (V : Set (ComplexPointsOver f)) (ι : Type) (s : ι → V → u.J × TauDomain₂ F), Nonempty ι ∧ IsOpen V ∧ x ∈ V ∧
      (∀ i, Continuous (s i)) ∧ (∀ i y, domainToPoints u (s i y) = y) ∧ (∀ e, domainToPoints u e ∈ V → ∃ i y, s i y = e) ∧
      (∀ i i' y y', s i y = s i' y' → i = i') ∧ ∀ i, IsOpen (Set.range (s i)) := by
  obtain ⟨j, Z₀, hZ₀, hx⟩ := u.surj x.1 x.2
  have hxe : x = ptOf u j Z₀ hZ₀ := Subtype.ext hx.symm
  obtain ⟨W, t, v, r, γ₀, h₀, hr, hW, hv, hneg, -, -, -, hev⟩ := secAt u j Z₀ hZ₀
  rw [← hxe] at hW hev
  have h00 : (0 : Fin (domainDim F) → ℂ) ∈ ball 0 r := mem_ball_self hr
  have huni : ∀ γ : u.Γ j, IsUni γ.1 := fun γ => (u.ari j).uni _ γ.2
  obtain ⟨S, hS⟩ : ∃ S : ComplexPointsOver f → Frame₃ F, S = fun p => v (centredCoord t x p) := ⟨_, rfl⟩
  have hS0 : S x = v 0 := by rw [hS]; simp only; rw [centredCoord_self₂]
  have hScont : ∀ p, In p W → centredCoord t x p ∈ ball 0 r → ContinuousAt S p := by
    intro p hp hz
    have h1 : ContinuousAt (centredCoord t x) p := continuousAt_pi.2 fun k =>
      (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont (t k) hp).sub continuousAt_const
    rw [hS]
    exact ContinuousAt.comp (f := centredCoord t x) (hv.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt h1
  have hkc : ∀ p, In p W → centredCoord t x p ∈ ball 0 r → ContinuousAt (fun p => frameTauCoord₂ (S p)) p := by
    intro p hp hz
    have hb : IsBottomBlockInvertible (S p) := isBottomBlockInvertible_of_neg (by rw [hS]; exact hneg _ hz)
    exact ContinuousAt.comp (f := S) (g := frameTauCoord₂)
      (differentiableAt_frameTauCoord₂ (fun Z => Z) (S p) differentiableAt_id hb).continuousAt (hScont p hp hz)
  have hd0 := (neg_kap (hneg 0 h00)).1
  obtain ⟨U, hU, hUp⟩ := (hf (u.Γ j) (u.Λ j) u.n (u.ari j)).2 (standardFrame₂ (frameTauCoord₂ (v 0))) ((neg_std_iff _).2 hd0)
  have ff : ∀ g ∈ u.Γ j, ∀ ζ ζ' : TauDomain₂ F, standardFrame₂ ζ.1 ∈ U → standardFrame₂ ζ'.1 ∈ U → mvMat g ζ.1 = ζ'.1 → g = 1 := by
    intro g hg ζ ζ' h1 h2 e
    obtain ⟨-, h, hh, e'⟩ := mv_spec ((u.ari j).uni g hg) ζ.2
    refine hUp g hg _ h1 ((neg_std_iff _).2 ζ.2) _ h2 h⁻¹ ?_
    rw [← e, e', AlgebraicBranchLifting.changeFrame_changeFrame_inv hh]
  obtain ⟨V, hVdef⟩ : ∃ V : Set (ComplexPointsOver f), V = interior {p | In p W ∧ centredCoord t x p ∈ ball 0 r ∧ u.π j (S p) = p.1 ∧
      standardFrame₂ (frameTauCoord₂ (S p)) ∈ interior U} := ⟨_, rfl⟩
  have hVo : IsOpen V := hVdef ▸ isOpen_interior
  have hVs : ∀ p ∈ V, In p W ∧ centredCoord t x p ∈ ball 0 r ∧ u.π j (S p) = p.1 ∧ standardFrame₂ (frameTauCoord₂ (S p)) ∈ interior U := by
    intro p hp
    rw [hVdef] at hp
    have h := interior_subset hp
    exact h
  have hxV : x ∈ V := by
    rw [hVdef, mem_interior_iff_mem_nhds]
    have hxW : In x W := hW
    have hz0 : centredCoord t x x ∈ ball 0 r := by rw [centredCoord_self₂]; exact h00
    have hc : ContinuousAt (fun p => standardFrame₂ (frameTauCoord₂ (S p))) x := (std_cont.continuousAt).comp (hkc x hxW hz0)
    have h3 : ∀ᶠ p in 𝓝 x, standardFrame₂ (frameTauCoord₂ (S p)) ∈ interior U := by
      refine hc.eventually_mem (isOpen_interior.mem_nhds ?_)
      rw [hS0]
      exact mem_interior_iff_mem_nhds.2 hU
    filter_upwards [hev, h3] with p h1 h2
    refine ⟨h1.1, h1.2.1, ?_, h2⟩
    rw [hS]
    exact h1.2.2
  have hSneg : ∀ p ∈ V, IsNeg (S p) := fun p hp => by
    rw [hS]
    exact hneg _ (hVs p hp).2.1
  let c : V → TauDomain₂ F := fun p => ⟨frameTauCoord₂ (S p.1), (neg_kap (hSneg p.1 p.2)).1⟩
  have hcc : Continuous c := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (f := Subtype.val) (hkc p.1 (hVs _ p.2).1 (hVs _ p.2).2.1)
      continuous_subtype_val.continuousAt) _
  have hpc : ∀ p : V, u.π j (standardFrame₂ (c p).1) = p.1.1 := fun p =>
    (pi_kap u j (hSneg _ p.2)).trans (hVs _ p.2).2.2.1
  have hcN : ∀ p : V, standardFrame₂ (c p).1 ∈ interior U := fun p => (hVs _ p.2).2.2.2
  have hCo : IsOpen (Set.range c) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p₁, rfl⟩
    have hcont : Continuous (fun ζ : TauDomain₂ F => domainToPoints u (j, ζ)) :=
      (continuous_domainToPoints₂ u).comp (continuous_const.prodMk continuous_id)
    have o1 : IsOpen {ζ : TauDomain₂ F | standardFrame₂ ζ.1 ∈ interior U ∧ domainToPoints u (j, ζ) ∈ V} :=
      (isOpen_interior.preimage (std_cont.comp continuous_subtype_val)).inter (hVo.preimage hcont)
    have hp₁ : domainToPoints u (j, c p₁) = p₁.1 := Subtype.ext (hpc p₁)
    refine Filter.mem_of_superset (o1.mem_nhds ⟨hcN p₁, by rw [hp₁]; exact p₁.2⟩) ?_
    rintro ζ ⟨h1, h2⟩
    let p : V := ⟨domainToPoints u (j, ζ), h2⟩
    obtain ⟨-, g, hg, e⟩ := mv_of_eq u ζ.2 (c p).2 ((show u.π j (standardFrame₂ ζ.1) = p.1.1 from rfl).trans (hpc p).symm)
    have hg1 : g = 1 := ff g hg ζ (c p) (interior_subset h1) (interior_subset (hcN p)) e.symm
    subst hg1
    rw [mv_one] at e
    exact ⟨p, Subtype.ext e⟩
  refine ⟨V, u.Γ j, fun γ p => (j, mvDom γ.1 (huni γ) (c p)), ⟨1⟩, hVo, hxV, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun γ => continuous_const.prodMk ((continuous_mvDom _ _).comp hcc)
  · exact fun γ p => Subtype.ext ((pi_mv u j γ.2 (c p).2).trans (hpc p))
  · rintro ⟨j', ζ⟩ he
    let p : V := ⟨_, he⟩
    obtain ⟨hj, γ, hγ, e⟩ := mv_of_eq u (c p).2 ζ.2 (hpc p)
    subst hj
    exact ⟨⟨γ, hγ⟩, p, Prod.ext rfl (Subtype.ext e.symm)⟩
  · intro γ γ' p p' e
    have e2 : mvMat γ.1 (c p).1 = mvMat γ'.1 (c p').1 := congrArg (fun e : u.J × TauDomain₂ F => (e.2).1) e
    have e3 : mvMat (γ'.1⁻¹ * γ.1) (c p).1 = (c p').1 := by
      rw [mv_mul _ (huni γ) (c p).2, e2, mv_inv (huni γ') (c p').2]
    have h1 := ff _ (mul_mem (inv_mem γ'.2) γ.2) (c p) (c p') (interior_subset (hcN p)) (interior_subset (hcN p')) e3
    exact Subtype.ext (inv_mul_eq_one.1 h1).symm
  · intro γ
    have hinv : IsUni γ.1⁻¹ := (u.ari j).uni _ (inv_mem γ.2)
    have hR : Set.range (fun p => ((j, mvDom γ.1 (huni γ) (c p)) : u.J × TauDomain₂ F)) =
        Prod.fst ⁻¹' {j} ∩ Prod.snd ⁻¹' ((mvDom γ.1⁻¹ hinv) ⁻¹' Set.range c) := by
      ext ⟨j', ζ⟩
      constructor
      · rintro ⟨p, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨rfl, p, Subtype.ext (mv_inv (huni γ) (c p).2).symm⟩
      · rintro ⟨hj, p, e⟩
        have e1 : (c p).1 = mvMat γ.1⁻¹ ζ.1 := congrArg Subtype.val e
        have e2 : mvMat γ.1 (c p).1 = ζ.1 := by
          rw [e1]
          have := mv_inv hinv ζ.2
          rwa [inv_inv] at this
        exact ⟨p, Prod.ext (Set.mem_singleton_iff.1 hj).symm (Subtype.ext e2)⟩
    rw [hR]
    exact ((isOpen_discrete {j}).preimage continuous_fst).inter
      ((hCo.preimage (continuous_mvDom _ _)).preimage continuous_snd)

theorem isCoveringMap_domainToPoints₂ [SmoothOfRelativeDimension (domainDim F) f] (hf : FreeProperlyDiscontinuous F) (u : Unif F f ω a) : IsCoveringMap (domainToPoints u) :=
  cov_of_sheets (continuous_domainToPoints₂ u) (sheets hf u)
end UniformisedCompactification.ComplexPointSections
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.ComplexPointSections
open FlatFrameCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

attribute [local instance] jTop jDisc
open UpperHalfPlane in
theorem lift_cont [SmoothOfRelativeDimension (domainDim F) f] (hf : FreeProperlyDiscontinuous F) (u : Unif F f ω a) {T : Type} [CommRing T]
    [Algebra ℂ T] (y : Sp T ⟶ Y) (s : ℂ → (T →ₐ[ℂ] ℂ)) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T))
    (hs : ∀ t : T, DifferentiableOn ℂ (fun v => s v t) UpperHalfPlaneSet₂) :
    ∃ (j : u.J) (ζ : ℂ → PlacewiseMatrixTwo F), ContinuousOn ζ UpperHalfPlaneSet₂ ∧ ∀ v ∈ UpperHalfPlaneSet₂, InDom (ζ v) ∧ u.π j (standardFrame₂ (ζ v)) = (complexPointOfAlgHom y hy (s v)).1 := by
  let cu : ℍ → ComplexPointsOver f := fun τ => complexPointOfAlgHom y hy (s (τ : ℂ))
  have hcu : Continuous cu := continuous_iff_continuousAt.2 fun τ =>
    ContinuousAt.comp (f := fun τ : ℍ => (τ : ℂ)) (g := fun v => complexPointOfAlgHom y hy (s v))
      (continuousAt_complexPointOfAlgHom y hy s hs τ.im_pos) UpperHalfPlane.continuous_coe.continuousAt
  obtain ⟨j₀, Z₀, hZ₀, e⟩ := u.surj (cu I).1 (cu I).2
  obtain ⟨hd₀, -⟩ := neg_kap hZ₀
  have he : domainToPoints u (j₀, ⟨frameTauCoord₂ Z₀, hd₀⟩) = cu I := Subtype.ext ((pi_kap u j₀ hZ₀).trans e)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := (isCoveringMap_domainToPoints₂ hf u).existsUnique_continuousMap_lifts ⟨cu, hcu⟩ I _ he
  have hGp : ∀ τ, domainToPoints u (G τ) = cu τ := fun τ => congrFun hG τ
  have hj : ∀ τ, (G τ).1 = (G I).1 := fun τ =>
    PreconnectedSpace.constant inferInstance (f := fun τ => (G τ).1) (continuous_fst.comp G.continuous)
  refine ⟨(G I).1, fun v => (G (ofComplex v)).2.1, ?_, fun v hv => ?_⟩
  · intro v hv
    have hτ : ((ofComplex v : ℍ) : ℂ) = v := by rw [ofComplex_apply_of_im_pos hv]
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hτ, ← UpperHalfPlane.isOpenEmbedding_coe.continuousAt_iff]
    have : (fun v => (G (ofComplex v)).2.1) ∘ (fun τ : ℍ => (τ : ℂ)) = fun τ => (G τ).2.1 := by
      funext τ
      simp only [Function.comp, ofComplex_apply]
    rw [show ((fun v => (G (ofComplex v)).2.1) ∘ ((↑) : ℍ → ℂ)) = _ from this]
    exact (continuous_subtype_val.comp (continuous_snd.comp G.continuous)).continuousAt
  · have hτ : ((ofComplex v : ℍ) : ℂ) = v := by rw [ofComplex_apply_of_im_pos hv]
    refine ⟨(G (ofComplex v)).2.2, ?_⟩
    have h1 := congrArg Subtype.val (hGp (ofComplex v))
    rw [domainToPoints_val₂, hj] at h1
    rw [h1]
    show (complexPointOfAlgHom y hy (s ((ofComplex v : ℍ) : ℂ))).1 = _
    rw [hτ]

theorem lift_hol [SmoothOfRelativeDimension (domainDim F) f] (hf : FreeProperlyDiscontinuous F) (u : Unif F f ω a) {T : Type} [CommRing T]
    [Algebra ℂ T] (y : Sp T ⟶ Y) (s : ℂ → (T →ₐ[ℂ] ℂ)) (hy : y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T))
    (hs : ∀ t : T, DifferentiableOn ℂ (fun v => s v t) UpperHalfPlaneSet₂) (j : u.J) (ζ : ℂ → PlacewiseMatrixTwo F) (hc : ContinuousOn ζ UpperHalfPlaneSet₂)
    (hL : ∀ v ∈ UpperHalfPlaneSet₂, InDom (ζ v) ∧ u.π j (standardFrame₂ (ζ v)) = (complexPointOfAlgHom y hy (s v)).1) {v₀ : ℂ} (hv₀ : v₀ ∈ UpperHalfPlaneSet₂) :
    DifferentiableAt ℂ (fun w => standardFrame₂ (ζ w)) v₀ := by
  obtain ⟨hd₀, hp₀⟩ := hL v₀ hv₀
  have hZ₀ : IsNeg (standardFrame₂ (ζ v₀)) := (neg_std_iff _).2 hd₀
  have hy0 : ptOf u j _ hZ₀ = complexPointOfAlgHom y hy (s v₀) := Subtype.ext hp₀
  obtain ⟨W, t, v, r, γ, h₀, hr, hW, hv, hneg, hγ, hh₀, he₀, hev⟩ := secAt u j _ hZ₀
  rw [hy0] at hW hev
  have h00 : (0 : Fin (domainDim F) → ℂ) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℂ → Frame₃ F, Zs = fun w => v (centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w))) := ⟨_, rfl⟩
  have hzd : ∀ w ∈ UpperHalfPlaneSet₂, In (complexPointOfAlgHom y hy (s w)) W →
      DifferentiableAt ℂ (fun w => centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w))) w := fun w hw hin =>
    differentiableAt_pi.2 fun k => (differentiableAt_ev_complexPointOfAlgHom y hy s hs hw W (t k) hin).2.sub_const _
  have hZd : ∀ w ∈ UpperHalfPlaneSet₂, In (complexPointOfAlgHom y hy (s w)) W → centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w)) ∈ ball 0 r →
      DifferentiableAt ℂ Zs w := fun w hw hin hz => by
    rw [hZs]
    exact DifferentiableAt.comp w (hv.differentiableAt (isOpen_ball.mem_nhds hz)) (hzd w hw hin)
  obtain ⟨Ω, hΩd⟩ : ∃ Ω : Set ℂ, Ω = interior {w | w ∈ UpperHalfPlaneSet₂ ∧ In (complexPointOfAlgHom y hy (s w)) W ∧
      centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w)) ∈ ball 0 r ∧ u.π j (Zs w) = (complexPointOfAlgHom y hy (s w)).1} := ⟨_, rfl⟩
  have hΩo : IsOpen Ω := hΩd ▸ isOpen_interior
  have hΩs : ∀ w ∈ Ω, w ∈ UpperHalfPlaneSet₂ ∧ In (complexPointOfAlgHom y hy (s w)) W ∧
      centredCoord t (complexPointOfAlgHom y hy (s v₀)) (complexPointOfAlgHom y hy (s w)) ∈ ball 0 r ∧ u.π j (Zs w) = (complexPointOfAlgHom y hy (s w)).1 := fun w hw => by
    rw [hΩd] at hw
    have h := interior_subset hw
    exact h
  have hv₀Ω : v₀ ∈ Ω := by
    rw [hΩd, mem_interior_iff_mem_nhds]
    filter_upwards [hp_open.mem_nhds hv₀, (continuousAt_complexPointOfAlgHom y hy s hs hv₀).tendsto.eventually hev] with w h1 h2
    refine ⟨h1, h2.1, h2.2.1, ?_⟩
    rw [hZs]
    exact h2.2.2
  have hZs0 : Zs v₀ = v 0 := by
    rw [hZs]
    simp only
    rw [centredCoord_self₂]
  have hZsn : ∀ w ∈ Ω, IsNeg (Zs w) := fun w hw => by
    rw [hZs]
    exact hneg _ (hΩs w hw).2.2.1
  have hneg' : ∀ w ∈ Ω, IsNeg (standardFrame₂ (ζ w)) := fun w hw => (neg_std_iff _).2 (hL w (hΩs w hw).1).1
  have L := AlgebraicBranchLifting.loc (hf (u.Γ j) (u.Λ j) u.n (u.ari j)).2 (Z := fun w => standardFrame₂ (ζ w)) (Z' := Zs) hΩo
    (std_cont.comp_continuousOn (hc.mono fun w hw => (hΩs w hw).1))
    (fun w hw => (hZd w (hΩs w hw).1 (hΩs w hw).2.1 (hΩs w hw).2.2.1).continuousAt.continuousWithinAt)
    hneg' hv₀Ω hγ hh₀ (hZs0.trans he₀)
  have ev : (fun w => standardFrame₂ (ζ w)) =ᶠ[𝓝 v₀] fun w => standardFrame₂ (frameTauCoord₂ (actF γ⁻¹.val (Zs w))) := by
    filter_upwards [L] with w hw
    obtain ⟨h1, -, -, h4⟩ := hΩs w hw.1
    have epi : u.π j (standardFrame₂ (ζ w)) = u.π j (Zs w) := (hL w h1).2.trans h4.symm
    obtain ⟨-, g, hg, h, hh, e⟩ := (u.eq_iff j j _ _ (hneg' w hw.1) (hZsn w hw.1)).1 epi
    have hgγ : g = γ := hw.2 g hg h hh e
    subst hgγ
    rw [e, AlgebraicBranchLifting.actF_changeFrame, frameTauCoord_changeFrame _ hh, AlgebraicBranchLifting.actF_inv_actF₃, frameTauCoord_standardFrame]
  have hs₀ := hΩs v₀ hv₀Ω
  have d0 := hZd v₀ hs₀.1 hs₀.2.1 hs₀.2.2.1
  have hb : IsBottomBlockInvertible (actF γ⁻¹.val (Zs v₀)) :=
    isBottomBlockInvertible_of_neg (isNeg_actF ((u.ari j).uni _ (inv_mem hγ)) (hZsn v₀ hv₀Ω))
  have d1 : DifferentiableAt ℂ (fun w => actF γ⁻¹.val (Zs w)) v₀ := DifferentiableAt.comp (g := fun Z => actF γ⁻¹.val Z) v₀ (act_diff _ _) d0
  have d2 := differentiableAt_frameTauCoord₂ _ v₀ d1 hb
  have d3 : DifferentiableAt ℂ (fun w => standardFrame₂ (frameTauCoord₂ (actF γ⁻¹.val (Zs w)))) v₀ :=
    DifferentiableAt.comp (g := fun ζ' : PlacewiseMatrixTwo F => standardFrame₂ ζ') v₀ (std_diff _) d2
  exact d3.congr_of_eventuallyEq ev
end UniformisedCompactification.ComplexPointSections

namespace UniformisedCompactification
theorem holomorphicCurveLift_holds₂ : AlgebraicBranchLifting.HolomorphicCurveLift := by
  intro F _ _ _ X Y _ f _ ω a _ u T _ _ y s hy hs
  obtain ⟨j, ζ, hc, hL⟩ := ComplexPointSections.lift_cont (freeProperlyDiscontinuous_holds F) u y s hy hs
  exact ⟨j, fun v => standardFrame₂ (ζ v),
    fun v hv => (ComplexPointSections.lift_hol (freeProperlyDiscontinuous_holds F) u y s hy hs j ζ hc hL hv).differentiableWithinAt,
    fun v hv => ⟨(FlatFrameCoordinates.neg_std_iff _).2 (hL v hv).1, (hL v hv).2⟩⟩

theorem holomorphicCurveLift_of_continuousOpen₂ (_hp : PiHol) (_ht : UniformisationContinuousOpen) : AlgebraicBranchLifting.HolomorphicCurveLift := holomorphicCurveLift_holds₂
end UniformisedCompactification
end
end
section
open NumberField
noncomputable section
namespace UniformisedCompactification
theorem branchLiftsWithMonodromy_of_hypotheses (hp : UniformisedCompactification.PiHol) (ht : UniformisedCompactification.UniformisationContinuousOpen)
    (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UniformisedCompactification.FreeProperlyDiscontinuous F) : UniformisedCompactification.BranchLiftsWithMonodromy :=
  AlgebraicBranchLifting.branchLifts_of_local_lift brLocV (holomorphicCurveLift_of_continuousOpen₂ hp ht) hf
end UniformisedCompactification
end
end
