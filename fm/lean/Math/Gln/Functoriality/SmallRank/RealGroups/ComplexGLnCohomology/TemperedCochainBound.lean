import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ExteriorAlgebraWeights
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
open Matrix Complex Module
open scoped ComplexConjugate InnerProductSpace Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ExteriorWeightCohomology
open SymplecticTransfer
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.Lr.G UnitaryBaseChange.Sy UnitaryBaseChange.Wt UnitaryBaseChange.ExteriorMultiplicationMatrices
variable {n : ℕ} {σ : URep (GL (Fin n) ℂ)} {k : Fin n → ℤ} {u : Fin n → ℂ} {a : σ.E}
theorem ex_iso (ha : a ≠ 0) (hu : ∀ i, (u i).re = 0) (m : Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) (u i))) (MatrixCoefficientModule σ a)) :
    ∃ S : PP k u ≃ₗ[ℂ] KFiniteVectorSpace σ, ∀ κ (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin n)) (f : PP k u) (hf : rt κ f.1 ∈ PP k u),
      S ⟨rt κ f.1, hf⟩ = kV σ hκ (S f) := by
  obtain ⟨T, t, f, hf, f0⟩ := m
  rw [span_principalSeriesKFinite] at t hf
  have gkP : IsGK (PP k u) := gk _
  obtain ⟨w0, hw0⟩ := (t f hf).1
  have u0 : w0.1 ≠ 0 := fun e => f0 (by rw [← hw0, show w0 = 0 from Subtype.ext e, map_zero])
  obtain ⟨p, hp, q⟩ := LocalHarmonicAnalysis.Lr.standardModule_coefficients LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n σ a _ _ T ha (fun _ => qcC _ _) le_rfl gkP t w0
  have inj : ∀ x ∈ PP k u, T x = 0 → x = 0 := fun x hx x0 => by
    refine (LocalHarmonicAnalysis.irreducible_principalSeries_complex n _ (fun _ => qcC _ _) (fun i y hy => by rw [norm_complexCharacter _ _ hy, hu]; simp) p x (continuous_of_smoothG hp.1) (continuous_of_smoothG hx.1)
      hp.2.2 hx.2.2 (funext fun g => (q x hx 0 (x0.trans (map_zero _).symm) g).symm.trans (by simp))).resolve_left ?_
    rintro rfl
    have := q f hf w0 hw0.symm 1
    rw [show σ.ρ 1 w0.1 = w0.1 from (ur σ).one _] at this
    exact u0 (by simpa [LocalHarmonicAnalysis.Lr.pr] using this)
  obtain ⟨S, s1, -⟩ := S_ex σ (k := k) (u := u) ha t
  have iS : Function.Injective S := (injective_iff_map_eq_zero _).2 fun x e =>
    Subtype.ext (inj x.1 x.2 (by rw [← s1, e, map_zero]))
  have sS : Function.Surjective S := fun v => by
    obtain ⟨x, hx, e⟩ := onto gkP (irrGK_range_coefficient σ ch1 ha) t ⟨f, hf, f0⟩ (cf σ 1 a v) ⟨v, rfl⟩
    exact ⟨⟨x, hx⟩, matrixCoefficient_injective σ ch1 ha ((s1 ⟨x, hx⟩).trans e)⟩
  refine ⟨LinearEquiv.ofBijective S ⟨iS, sS⟩, fun κ hκ x hx => ?_⟩
  refine matrixCoefficient_injective σ ch1 ha ?_
  show cf σ 1 a (S ⟨rt κ x.1, hx⟩) = cf σ 1 a (kV σ hκ (S x))
  rw [s1, ← rt_cf_eq_cf_kV σ ch1 a hκ, s1]
  exact (t x.1 x.2).2.1 κ hκ
variable {δ : Type} [Fintype δ] [DecidableEq δ] {w : (complexGLSymmetricSpace n).CoefficientSystem δ}
theorem co_rel (hW : ∀ x ∈ UnitaryMaximalCompact ℂ (Fin n), w.W x = 1) {c} (hc : c ∈ w.RelativeLieCochains (ur σ)) {κ} (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin n)) (P p) :
    ∑ R, ((Lam (adp κ) P R : ℝ) : ℂ) • σ.ρ κ (c (R, p)) = c (P, p) := by
  have := congrFun ((SmoothVectorEstimates.mem_Co w).1 hc κ hκ) (P, p)
  rw [hW κ hκ] at this
  simp only [matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  exact this
theorem ent (hW : ∀ x ∈ UnitaryMaximalCompact ℂ (Fin n), w.W x = 1) {c} (hc : c ∈ w.RelativeLieCochains (ur σ)) (x) : c x ∈ KFiniteVectorSpace σ := by
  obtain ⟨P, p⟩ := x
  have le : Submodule.span ℂ ((fun κ => σ.ρ κ (c (P, p))) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) ≤ Submodule.span ℂ (Set.range c) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨κ, hκ, rfl⟩
    have e := co_rel hW hc (inv_mem hκ) P p
    show σ.ρ κ (c (P, p)) ∈ _
    rw [← e, map_sum]
    refine Submodule.sum_mem _ fun R _ => ?_
    rw [map_smul, show σ.ρ κ (σ.ρ κ⁻¹ (c (R, p))) = c (R, p) from
      ((ur σ).mul κ κ⁻¹ _).symm.trans ((congrArg (fun g => σ.ρ g (c (R, p))) (mul_inv_cancel κ)).trans ((ur σ).one _))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range c)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  exact Submodule.finiteDimensional_of_le le
variable (S : PP k u ≃ₗ[ℂ] KFiniteVectorSpace σ)
theorem f_rel (hS : ∀ κ (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin n)) (f : PP k u) (hf : rt κ f.1 ∈ PP k u), S ⟨rt κ f.1, hf⟩ = kV σ hκ (S f))
    (hW : ∀ x ∈ UnitaryMaximalCompact ℂ (Fin n), w.W x = 1) {c} (hc : c ∈ w.RelativeLieCochains (ur σ)) {κ} (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin n)) (P p) (g) :
    (S.symm ⟨c (P, p), ent hW hc _⟩).1 g = ∑ R, ((Lam (adp κ) P R : ℝ) : ℂ) * (S.symm ⟨c (R, p), ent hW hc _⟩).1 (g * κ) := by
  set F : Finset (ιP n) → PP k u := fun R => S.symm ⟨c (R, p), ent hW hc _⟩ with hF
  have hr : ∀ R, rt κ (F R).1 ∈ PP k u := fun R => ((gk _) _ (F R).2).2.2.1 κ hκ
  set Gs : PP k u := ∑ R, ((Lam (adp κ) P R : ℝ) : ℂ) • (⟨rt κ (F R).1, hr R⟩ : PP k u)
  have e : S Gs = ⟨c (P, p), ent hW hc _⟩ := by
    simp only [Gs, map_sum, map_smul, hS κ hκ, hF, LinearEquiv.apply_symm_apply]
    refine Subtype.ext ?_
    refine Eq.trans ?_ (co_rel hW hc hκ P p)
    simp [kV]
  have e' : S.symm ⟨c (P, p), ent hW hc _⟩ = Gs := by rw [← e, LinearEquiv.symm_apply_apply]
  rw [e']
  simp [Gs, rt]
  rfl
theorem apply_tz_eq_prod_zpow_mul {f : GL (Fin n) ℂ → ℂ} (hf : f ∈ PP k 0) (z : Fin n → ℂ) (hz) : f (tz z hz) = (∏ c, z c ^ k c) * f 1 := by
  have := hf.2.2 (tz z hz) 1 (blockTriangular_diagonal _)
  rw [mul_one] at this
  rw [this]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [diagonalUnit_val₄, hz a, chC]
theorem co_bound (ha : a ≠ 0) (π : Equiv.Perm (Fin n)) (hk : ∀ c, -k c = twoRhoArrangement π c)
    (m : Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) 0)) (MatrixCoefficientModule σ a)) (hW : ∀ x ∈ UnitaryMaximalCompact ℂ (Fin n), w.W x = 1) :
    FiniteDimensional ℂ (w.RelativeLieCochains (ur σ)) ∧ finrank ℂ (w.RelativeLieCochains (ur σ)) ≤ 2 ^ n * Fintype.card δ := by
  obtain ⟨S, hS⟩ := ex_iso (k := k) (u := 0) ha (fun _ => rfl) m
  let Ev : w.RelativeLieCochains (ur σ) →ₗ[ℂ] (Finset (ιP n) × δ → ℂ) :=
    { toFun := fun c x => (S.symm ⟨c.1 x, ent hW c.2 x⟩).1 1
      map_add' := fun c c' => funext fun x => by
        have : (⟨(c + c').1 x, ent hW (c + c').2 x⟩ : KFiniteVectorSpace σ) = ⟨c.1 x, ent hW c.2 x⟩ + ⟨c'.1 x, ent hW c'.2 x⟩ := rfl
        rw [this, map_add]; rfl
      map_smul' := fun r c => funext fun x => by
        have : (⟨(r • c).1 x, ent hW (r • c).2 x⟩ : KFiniteVectorSpace σ) = r • ⟨c.1 x, ent hW c.2 x⟩ := rfl
        rw [this, map_smul]; rfl }
  have inj : Function.Injective Ev := (injective_iff_map_eq_zero _).2 fun c h0 => by
    refine Subtype.ext (funext fun ⟨P, p⟩ => ?_)
    have e0 : ∀ R p, (S.symm ⟨c.1 (R, p), ent hW c.2 _⟩).1 1 = 0 := fun R p => congrFun h0 (R, p)
    have e1 : (S.symm ⟨c.1 (P, p), ent hW c.2 _⟩).1 = (0 : PP k 0).1 := principalSeries_ext_maximalCompact (S.symm ⟨c.1 (P, p), ent hW c.2 _⟩).2 (Submodule.zero_mem _) fun x => by
      have := f_rel S hS hW c.2 (inv_mem x.2) P p x.1
      rw [this]
      refine (Finset.sum_eq_zero fun R _ => ?_).trans rfl
      rw [mul_inv_cancel, e0, mul_zero]
    have e2 : S.symm ⟨c.1 (P, p), ent hW c.2 _⟩ = 0 := Subtype.ext e1
    have e3 := congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff S.symm).1 e2)
    exact e3
  have b := wt_bound (δ := δ) k π hk (LinearMap.range Ev) (by
    rintro _ ⟨c, rfl⟩ z hz P p
    have e := f_rel S hS hW c.2 (tz_mem_KU z hz) P p 1
    show _ = (S.symm ⟨c.1 (P, p), ent hW c.2 _⟩).1 1
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [one_mul, apply_tz_eq_prod_zpow_mul (S.symm ⟨c.1 (R, p), ent hW c.2 _⟩).2]
    show _ * (_ * (S.symm ⟨c.1 (R, p), ent hW c.2 _⟩).1 1) = _ * (_ * (S.symm ⟨c.1 (R, p), ent hW c.2 _⟩).1 1)
    ring)
  rw [LinearMap.finrank_range_of_inj inj] at b
  exact ⟨FiniteDimensional.of_injective Ev inj, b⟩
end UnitaryBaseChange.ExteriorWeightCohomology
