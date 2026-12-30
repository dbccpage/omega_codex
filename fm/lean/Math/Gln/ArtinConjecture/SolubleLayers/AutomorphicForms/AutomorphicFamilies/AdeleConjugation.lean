import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
noncomputable section
namespace ArtinSoluble.X.Fr.AdeleConjugation
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

def cf (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+ w.adicCompletion k := .mk' (·.2 w) fun _ _ => rfl
abbrev ec (w : InfinitePlace k) := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
def ci (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ := (ec w).toRingHom.comp ((Pi.evalRingHom _ w).comp (RingHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)))

theorem ad_ext {x y : RamanujanSelberg.Ad k} (a : ∀ w, ci w x = ci w y) (b : ∀ w, cf w x = cf w y) : x = y := Prod.ext (funext fun w => (ec w).injective (a w)) (Subtype.ext (funext b))
@[simp] theorem infiniteComponent_adeleSingle (u) (w : RamanujanSelberg.Pl k) (y) : ci u (singleTerm₂ w y) = 0 := (ec u).map_zero
@[simp] theorem finiteComponent_single (w : RamanujanSelberg.Pl k) (y) : cf w (singleTerm₂ w y) = y := Pi.single_eq_same (M := fun w : RamanujanSelberg.Pl k => w.adicCompletion k) w y
@[simp] theorem finiteComponent_adeleSingle_of_ne {u w : RamanujanSelberg.Pl k} (h : u ≠ w) (y) : cf u (singleTerm₂ w y) = 0 := Pi.single_eq_of_ne (M := fun w : RamanujanSelberg.Pl k => w.adicCompletion k) h y
@[simp] theorem ci_inf (u : InfinitePlace k) (r) : ci u (iInf r) = Complex.I * r u := (ec u).apply_symm_apply _
@[simp] theorem finiteComponent_iInf (u : RamanujanSelberg.Pl k) (r) : cf u (iInf r) = 0 := rfl
theorem adeleSingle_neg (w : RamanujanSelberg.Pl k) (y) : singleTerm₂ w (-y) = -singleTerm₂ w y := ad_ext (by simp) fun v => by obtain rfl | n := eq_or_ne v w <;> simp [*]

theorem continuous_finiteComponent (w : RamanujanSelberg.Pl k) : Continuous (cf w) := by exact (RestrictedProduct.continuous_eval w).comp continuous_snd
theorem cont_ci (w : InfinitePlace k) : Continuous (ci w) := by exact (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp ((continuous_apply w).comp continuous_fst)
theorem cont_inf : Continuous (iInf (k := k)) := by
  refine .prodMk (continuous_pi fun w => ?_) continuous_const
  exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous.comp (f := fun r : _ → ℝ => Complex.I * r w) (by fun_prop)

open RestrictedProduct in
theorem continuous_adeleSingle₄ (w : RamanujanSelberg.Pl k) : Continuous (singleTerm₂ w) := by
  let f (y : w.adicCompletion k) : Πʳ u : RamanujanSelberg.Pl k, [u.adicCompletion k, u.adicCompletionIntegers k]_[.principal {w}ᶜ] :=
    ⟨Pi.single w y, Filter.eventually_principal.2 fun u (n : u ≠ w) => by simp [n]⟩
  have c : Continuous f := continuous_rng_of_principal.2 (continuous_single w)
  exact continuous_const.prodMk ((RestrictedProduct.continuous_inclusion (𝓕 := .cofinite) (by simp)).comp c)

variable (g : GlobalChoices k)

theorem mem_am {x} : x ∈ AntiInvariantAdeles g.c ↔ g.c x = -x := ⟨fun h => by
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, a, b, neg_add]
  | neg _ _ a => rw [map_neg, a], fun h => AddSubgroup.subset_closure h⟩

@[simp] theorem c_am (b : AntiInvariantAdeles g.c) : g.c b = -b := (mem_am g).1 b.2

variable (H : ConjLoc) (S : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd)
include H S

theorem ci_c (w x) : ci w (g.c x) = starRingEnd ℂ (ci w x) := by
  obtain ⟨a, b, -⟩ := H S k g
  let y : RamanujanSelberg.Ad k := (x.1, 0)
  have e : ci w (g.c (x - y)) = 0 := (map_eq_zero (ec w)).2 (congrFun (b (x - y) (sub_self x.1)) w)
  rw [map_sub, map_sub, sub_eq_zero] at e
  exact e.trans ((congrArg (ci w) (a x.1)).trans ((ec w).apply_symm_apply _))

theorem finiteComponent_conj (w) : ∃ τ : (conjOf w).adicCompletion k →+* w.adicCompletion k, (∀ y, ‖τ y‖ = ‖y‖) ∧
    (∀ a : k, τ (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧ ∀ x, cf w (g.c x) = τ (cf (conjOf w) x) := ((H S k g).2.2.1 w).imp fun _ => And.right

theorem conj_single₂ {w u : RamanujanSelberg.Pl k} (h : conjOf w = u) (y) : g.c (singleTerm₂ u y) = singleTerm₂ w (cf w (g.c (singleTerm₂ u y))) := ad_ext (by simp [ci_c g H S]) fun v => by
  subst h
  obtain rfl | n := eq_or_ne v w
  · simp
  obtain ⟨τ, -, -, e⟩ := finiteComponent_conj g H S v
  rw [e, finiteComponent_adeleSingle_of_ne n, finiteComponent_adeleSingle_of_ne ((Function.Involutive.injective ArtinGaloisProofs.g1true.conjOf_conjOf).ne n), map_zero]

theorem c_c (w : RamanujanSelberg.Pl k) (y) : g.c (g.c (singleTerm₂ w y)) = singleTerm₂ w y := by
  have q {w u : RamanujanSelberg.Pl k} (h : conjOf w = u) (a : k) : g.c (singleTerm₂ u (algebraMap k _ a)) = singleTerm₂ w (algebraMap k _ (IsCMField.complexConj k a)) := by
    subst h
    obtain ⟨τ, -, r, e⟩ := finiteComponent_conj g H S w
    rw [conj_single₂ g H S rfl, e, finiteComponent_single, r]
  refine (w.denseRange_algebraMap k).induction_on y (isClosed_eq (g.hc.1.comp (g.hc.1.comp (continuous_adeleSingle₄ w))) (continuous_adeleSingle₄ w)) fun a => ?_
  rw [q (ArtinGaloisProofs.g1true.conjOf_conjOf w), q rfl, IsCMField.complexConj_apply_apply]

theorem c_part (w) (b : AntiInvariantAdeles g.c) : g.c (singleTerm₂ w (cf w b)) = -singleTerm₂ (conjOf w) (cf (conjOf w) b) := by
  have h := ArtinGaloisProofs.g1true.conjOf_conjOf w
  generalize conjOf w = u at h ⊢
  subst h
  obtain ⟨τ, -, -, e⟩ := finiteComponent_conj g H S u
  rw [conj_single₂ g H S rfl, e, finiteComponent_single, ← e, c_am, map_neg, adeleSingle_neg]

theorem norm_conj (w) (b : AntiInvariantAdeles g.c) : ‖cf (conjOf w) b.1‖ = ‖cf w b.1‖ := by
  obtain ⟨τ, n, -, e⟩ := finiteComponent_conj g H S w
  rw [← n, ← e, c_am, map_neg, norm_neg]

theorem inf_im (b : AntiInvariantAdeles g.c) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf fun w => (ci w b.1).im) = (b.1.1, 0) := ad_ext (fun w => (ci_inf _ _).trans <| show _ = ci w b.1 by
  have := congrArg Complex.re (ci_c g H S w b)
  simp only [c_am, map_neg, Complex.neg_re, Complex.conj_re] at this
  apply Complex.ext <;> simp; linarith) fun _ => rfl

end ArtinSoluble.X.Fr.AdeleConjugation
