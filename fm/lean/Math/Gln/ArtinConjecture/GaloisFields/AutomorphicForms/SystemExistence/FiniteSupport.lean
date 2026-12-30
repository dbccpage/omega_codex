import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.Translation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.Comparison
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.PureTensor
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k]

theorem component_mem_integralGL_cofinite {N : ℕ} (s : RamanujanSelberg.G k N) : ∀ᶠ w : RamanujanSelberg.Pl k in cofinite, cpt w s ∈ RamanujanSelberg.KO w N := by
  have h : ∀ x : RamanujanSelberg.G k N, ∀ᶠ w : RamanujanSelberg.Pl k in cofinite,
      ∀ i j, (x.val i j).2 w ∈ w.adicCompletionIntegers k := fun x =>
    eventually_all.2 fun i => eventually_all.2 fun j => RestrictedProduct.eventually _ _ (x.val i j).2
  filter_upwards [h s, h s⁻¹] with w h1 h2
  let M : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) := Matrix.of fun i j => ⟨_, h1 i j⟩
  let M' : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) := Matrix.of fun i j => ⟨_, h2 i j⟩
  have e : M.map (w.adicCompletionIntegers k).subtype = (cpt w s).val := rfl
  have e' : M'.map (w.adicCompletionIntegers k).subtype = (cpt w s⁻¹).val := rfl
  have inj : Function.Injective fun A : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) =>
      A.map (w.adicCompletionIntegers k).subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨⟨M, M', inj ?_, inj ?_⟩, Units.ext e⟩
  · show (M * M').map _ = (1 : Matrix _ _ _).map _
    rw [Matrix.map_mul, e, e', Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul, ← map_mul, mul_inv_cancel,
      map_one, Units.val_one]
  · show (M' * M).map _ = (1 : Matrix _ _ _).map _
    rw [Matrix.map_mul, e, e', Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul, ← map_mul, inv_mul_cancel,
      map_one, Units.val_one]

theorem one_apply_snd {N : ℕ} (u : RamanujanSelberg.Pl k) (i j : Fin N) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 u = (1 : Matrix (Fin N) (Fin N) (u.adicCompletion k)) i j := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h]; rfl

theorem bar_cpt_one (g : GlobalChoices k)
    (hval : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), Valued.v ((g.c x).2 (conjOf w)) = Valued.v (x.2 w))
    {N : ℕ} (y : RamanujanSelberg.G k N) (u : RamanujanSelberg.Pl k) (hy : cpt (conjOf u) y = 1) : cpt u (g.bar y) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (g.c (y.val i j)).2 u = (1 : Matrix (Fin N) (Fin N) (u.adicCompletion k)) i j
  have hyij : (y.val i j).2 (conjOf u) = (1 : Matrix (Fin N) (Fin N) ((conjOf u).adicCompletion k)) i j :=
    congrArg (fun m : GL (Fin N) ((conjOf u).adicCompletion k) => m.val i j) hy
  set z : RamanujanSelberg.Ad k := y.val i j - (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j with hz
  have hz2 : z.2 (conjOf u) = 0 := by
    have : z.2 (conjOf u) = (y.val i j).2 (conjOf u) - ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 (conjOf u) := rfl
    rw [this, hyij, one_apply_snd, sub_self]
  have hcz : (g.c z).2 u = 0 := by
    have h := hval z (conjOf u)
    rw [ArtinGaloisProofs.g1true.conjOf_conjOf, hz2, map_zero] at h
    exact (Valuation.zero_iff _).mp h
  have hyz : y.val i j = z + (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j := by rw [hz, sub_add_cancel]
  have hc1 : g.c ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j) = (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j := by
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne h, map_zero]
  rw [hyz, map_add, hc1]
  have : (g.c z + (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 u =
      (g.c z).2 u + ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 u := rfl
  rw [this, hcz, zero_add, one_apply_snd]

theorem act_cpt (g : GlobalChoices k) {N : ℕ} (s y : RamanujanSelberg.G k N) (u : RamanujanSelberg.Pl k) (h1 : cpt u y = 1) (h2 : cpt u (g.bar y) = 1) :
    cpt u (g.act s y) = cpt u s := by
  unfold GlobalChoices.act
  rw [map_mul, map_mul, map_inv, h1, h2, inv_one, one_mul, mul_one]

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem loc_cpt {Tw : Tower2 k} {n : ℕ} {g : GlobalChoices k} (Lf : LocFam Tw n g) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (v : (places k).V) {s s' : RamanujanSelberg.G k (2 * n + 1)} (h : cpt v.1 s = cpt v.1 s') : Lf.loc i μ v s = Lf.loc i μ v s' := by
  have key : ∀ w : RamanujanSelberg.Pl k, w = v.1 → cpt w s = cpt w s' := by rintro w rfl; exact h
  unfold LocFam.loc
  split_ifs with hsp
  · rw [key _ (g.hs v hsp).1]
  · rw [key _ (g.hi v hsp).1]

theorem loc_support {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {O₁ O₂ : ℕ} {Lf : LocFam Tw n g} (hok : IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (hμ : IsSupportedOffS T Tw n gc μ) (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) :
    (Function.mulSupport fun v => Lf.loc i μ v s).Finite := by
  obtain ⟨C, R, t, -, -, -, -, -, -, hm⟩ := hok.2.main
  have hK : {w : RamanujanSelberg.Pl k | cpt w s ∉ RamanujanSelberg.KO w _}.Finite := (component_mem_integralGL_cofinite s).exists.elim fun _ _ => by
    have := component_mem_integralGL_cofinite s
    rw [Filter.eventually_cofinite] at this
    exact this
  have hK' : {v : (places k).V | cpt v.1 s ∉ RamanujanSelberg.KO v.1 _}.Finite :=
    hK.preimage (fun a _ b _ h => Subtype.ext h)
  have h1 : {v : (places k).V | v ∈ R}.Finite := R.finite_toSet
  have h2 : {v : (places k).V | v ∈ (W0 T Tw n gc).S}.Finite := (W0 T Tw n gc).S.finite_toSet
  have h3 : {v : (places k).V | v ∈ μ.support.image ArtinGalois.AW.Places.pl}.Finite := (μ.support.image _).finite_toSet
  refine (((h1.union h2).union h3).union hK').subset ?_
  intro v hv
  by_contra hn
  have hR : v ∉ R := fun h => hn (Or.inl (Or.inl (Or.inl h)))
  have hSv : v ∉ (W0 T Tw n gc).S := fun h => hn (Or.inl (Or.inl (Or.inr h)))
  have hI : v ∉ μ.support.image ArtinGalois.AW.Places.pl := fun h => hn (Or.inl (Or.inr h))
  have hKv : cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ := by
    by_contra h; exact hn (Or.inr h)
  apply hv
  have hnot : ¬ IsSplitPlaceOfS T Tw n gc v := fun h' => hSv h'.1
  exact (hm i μ hμ v hnot).2.1 hR (lenAt_eq_one hI) s hs hKv

end ArtinGaloisProofs.TestSystemExistence
