import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ExplicitFormulas
import Gln.GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension
import Gln.GaussianModel.Foundations.Zeros.AnalyticHypotheses
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.CrossingMeasureUnique
import Gln.GaussianModel.FiniteCovers.InfinitePlace.LocalGroup
import Gln.GaussianModel.FiniteCovers.InfinitePlace.LocalMap
import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.FiniteCovers.Assembly.StageGroups
import Gln.GaussianModel.QuaternionForms.Cone.LocalGroups
import Gln.GaussianModel.QuaternionForms.Cone.PeriodicPlaces
import Gln.GaussianModel.QuaternionForms.Cone.ExplicitFormula.LocalTerms
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Covers
import Gln.GaussianModel.QuaternionForms.LocalFactors.Stabilisers
import Gln.GaussianModel.QuaternionForms.LocalFactors.FunctionalEquation
import Gln.GaussianModel.QuaternionForms.LocalFactors.MotiveExtensions
import Gln.GaussianModel.QuaternionForms.LocalFactors.ExplicitFormulaFields
import Gln.GaussianModel.QuaternionForms.LocalFactors.ThetaCodeField
import Gln.GaussianModel.LanglandsGroup.Main
import Gln.GaussianModel.LanglandsGroup.Group.Chebotarev
import Gln.GaussianModel.LanglandsGroup.Group.FrobeniusClasses
import Gln.GaussianModel.LanglandsGroup.Group.LieQuotients
import Gln.GaussianModel.LanglandsGroup.Group.Morphisms
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Transfer
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Uniqueness
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.FrobeniusCycles
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Defs
import Gln.GaussianModel.FormsAsCovers.Correspondence.WeilSubgroupLabels
import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone QuaternionForms.Translations LanglandsGroupTheory Filter MeasureTheory

theorem SigJoin.exists_places {L : Lin} [World L] [Large L] {Z : Flow} {Θ : Theta L} {N : Cover Θ Z}
    (h : Equipped L) (a : IsAbsolute N) :
    ∃ (ι : WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, haveI := Fact.mk p.2; WeilGroup p × Lie.S3 →ₜ* Z),
      (∀ w, Z.pos (ι w) = WeilReal.pos w) ∧
      (∀ p g, haveI := Fact.mk p.2; Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p) ∧
      (∀ (M : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M] (f : Z →ₜ* M),
        Galois.NoSmallSubgroups M → ∀ᶠ p : Nat.Primes in cofinite, haveI := Fact.mk p.2
          (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (frob N p)) (f (j p g))) ∧
      ∀ (ρ : URep Z) (gamma : ℂ → ℂ) (M : Nat.Primes → ℂ → ℂ), FactorOf WeilReal.Basic (fun x => ρ.char (ι x)) gamma →
        (∀ p : Nat.Primes, haveI := Fact.mk p.2; FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) (M p)) →
          ∃ r, HasEquation gamma M r := by
  obtain ⟨L', _, _, _, S, -, m, -⟩ := FiniteCoverTheory.Join.exists_stage h a
  haveI := S.ground.large
  obtain ⟨K, _, α, φ, hφ⟩ := exists_presentsCover S.Θ.cover
  haveI := hφ.integral
  have H := hφ.hypothesis S.ground.mainTheorems
  obtain ⟨X, ψ, hψ⟩ := hφ.exists_extension S.E.toCover
  obtain ⟨L'', _, R, κ, cr, A⟩ := FiniteCoverTheory.Infinity.exists_arithmetic hψ
  obtain ⟨I⟩ := FiniteCoverTheory.Infinity.nonempty_atInfinity H X
  have loc : ∀ p : Nat.Primes, haveI := Fact.mk p.2
      ∃ (j : WeilGroup p × Lie.S3 →ₜ* Z) (o : X.β.Place), o.IsOver (some p) ∧
        (∀ g, Z.pos (j g) = WeilGroup.deg g.1 * Real.log p) ∧ (∀ g, j g ∈ o.D) ∧
        ∀ (ρ : URep Z) (b : ℝ → ℂ) (M : ℂ → ℂ), IsTerms κ ρ b → FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j x)) M →
          ∀ s : ℂ, 0 < s.re → M s = GaussianFoundations.Statement.factorAt b p s := by
    intro p
    haveI := Fact.mk p.2
    obtain ⟨-, -, h3, h4, -⟩ := H.localGroups
    obtain ⟨o₀, ho⟩ := h3 p
    have ov : o₀.IsOver (some p) := (ho o₀).2 ⟨1, one_smul _ _⟩
    obtain ⟨C⟩ := h4 o₀
    obtain ⟨T⟩ := H.largest C ov
    obtain ⟨w, hw⟩ := H.exists_product T ov
    have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hpos : ∀ σ, QuaternionForms.pos σ = WeilGroup.deg (w σ).1 * Real.log p := by
      intro σ
      have e := (hw σ).2
      simp only [WeilGroup.weilToQuaternion, Shape.u, (hw σ).1] at e
      have n : ((T.Y.rot σ : Lie.S3) : Quaternion ℝ) ≠ 0 := by
        intro z; have := (T.Y.rot σ).2; simp [z] at this
      have e2 := smul_left_injective ℝ n e
      have e3 := congrArg Real.log e2
      rw [Real.log_rpow hp, Real.log_exp] at e3
      linarith
    let l := T.localisation X
    let i := (Cocompact.incl l.o.D).comp l.r
    have ov' : l.o.IsOver (some p) := l.above.isOver.2 ov
    refine ⟨i.toContinuousMonoidHom.comp (w.symm : _ →ₜ* _), l.o, ov', fun g => ?_, fun g => (l.r (w.symm g)).2, ?_⟩
    · have := (i.pos_map' (w.symm g)).trans (hpos _)
      rw [w.apply_symm_apply] at this; exact this
    · intro ρ b M hb hM s hs
      obtain ⟨D, μ, sp, -, hμ⟩ := A.exists_splits ov' l.B
      have lo := l.local ov T.obeys
      rw [← hμ] at lo
      refine Factors.factor_prime hb sp A.full T.bot lo w (fun σ => (hw σ).1) hpos hM (fun σ => ?_) hs
      show _ = ρ.char (i (w.symm (w σ)))
      rw [w.symm_apply_apply]
  choose j o ov pos_j_eq_deg_mul_log jD jL using loc
  refine ⟨I.ι, j, I.pos_ι, pos_j_eq_deg_mul_log, ?_, ?_⟩
  · intro M _ _ _ _ _ f nM
    filter_upwards [FiniteCoverTheory.Infinity.ae_slice R cr f nM, m.frobenius f nM] with p h1 h2
    obtain ⟨k, θ, θD, θp, c⟩ := A.stabiliser f h1 (ov p)
    refine ⟨fun g d => k _ (jD p g) (by rw [pos_j_eq_deg_mul_log, d]; simp), fun g d => ?_⟩
    obtain ⟨x, hx⟩ := h2 _ _ (isFrobenius_frob N p) (isFrobenius_frob S.E.toCover p)
    have c1 : IsConj (f (frob N p)) (f (frob S.E.toCover p)) :=
      isConj_iff.2 ⟨f x, by rw [← map_inv, ← map_mul, ← map_mul]; exact hx.symm⟩
    have z : Z.pos (θ⁻¹ * j p g) = 0 := by
      have := Z.pos_mul θ (θ⁻¹ * j p g)
      rw [mul_inv_cancel_left, pos_j_eq_deg_mul_log, d, θp] at this
      rw [Int.cast_one, one_mul] at this; linarith
    have e := k _ (mul_mem (inv_mem θD) (jD p g)) z
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact c1.trans (e ▸ c)
  · intro ρ gamma M hg hM
    obtain ⟨Sp, c⟩ := A.crossing
    obtain ⟨b, hb⟩ := c.exists_terms ρ
    obtain ⟨M', r, ⟨Q, η, Ξ, h1, h2, h3, h4, h5, h6⟩, -, hM'⟩ := I.equation A H hb hg
    refine ⟨r, Q, η, Ξ, h1, h2, h3, h4, h5, fun s hs => ?_⟩
    obtain ⟨P, hP, e⟩ := h6 s hs
    refine ⟨P, ?_, e⟩
    convert hP using 2 with p
    rw [hM' p s hs, jL p ρ b (M p) hb (hM p) s (by linarith)]
