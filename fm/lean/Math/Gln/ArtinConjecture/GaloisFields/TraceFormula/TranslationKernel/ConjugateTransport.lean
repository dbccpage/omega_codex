import Gln.ArtinConjecture.GaloisFields.TraceFormula.TranslationKernel.ConjugateEmbedding
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.WhittakerModels
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TranslationKernelConjugation
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ThetaSpectralExpansion

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem snd_mul (X Y : RamanujanSelberg.Ad k) (u : RamanujanSelberg.Pl k) : (X * Y).2 u = X.2 u * Y.2 u := rfl
theorem snd_add (X Y : RamanujanSelberg.Ad k) (u : RamanujanSelberg.Pl k) : (X + Y).2 u = X.2 u + Y.2 u := rfl
theorem snd_sub (X Y : RamanujanSelberg.Ad k) (u : RamanujanSelberg.Pl k) : (X - Y).2 u = X.2 u - Y.2 u := rfl

def conjugationCompletionEquiv (w : RamanujanSelberg.Pl k) : (conjOf w).adicCompletion k ≃+* w.adicCompletion k where
  toFun z := (g.c (adeleSingleAtPlace (conjOf w) z)).2 w
  invFun z := (g.c (adeleSingleAtPlace w z)).2 (conjOf w)
  left_inv z := by
    show (g.c (adeleSingleAtPlace w ((g.c (adeleSingleAtPlace (conjOf w) z)).2 w))).2 (conjOf w) = z
    rw [← conj_placeInclusion, cc, iw_snd_apply_self]
  right_inv z := by
    show (g.c (adeleSingleAtPlace (conjOf w) ((g.c (adeleSingleAtPlace w z)).2 (conjOf w)))).2 w = z
    rw [← c_iw' g w (conjOf w) (ArtinGaloisProofs.g1true.conjOf_conjOf w), cc, iw_snd_apply_self]
  map_mul' a b := by
    show (g.c (adeleSingleAtPlace (conjOf w) (a * b))).2 w = (g.c (adeleSingleAtPlace (conjOf w) a)).2 w * (g.c (adeleSingleAtPlace (conjOf w) b)).2 w
    rw [placeInclusion_mul, map_mul, snd_mul]
  map_add' a b := by
    show (g.c (adeleSingleAtPlace (conjOf w) (a + b))).2 w = (g.c (adeleSingleAtPlace (conjOf w) a)).2 w + (g.c (adeleSingleAtPlace (conjOf w) b)).2 w
    rw [placeInclusion_add, map_add, snd_add]

theorem conjugationCompletionEquiv_apply (w : RamanujanSelberg.Pl k) (z : (conjOf w).adicCompletion k) :
    conjugationCompletionEquiv g w z = (g.c (adeleSingleAtPlace (conjOf w) z)).2 w := rfl

theorem norm_conjugationCompletionEquiv (w : RamanujanSelberg.Pl k) (z : (conjOf w).adicCompletion k) : ‖conjugationCompletionEquiv g w z‖ = ‖z‖ := by
  rw [conjugationCompletionEquiv_apply, cn, iw_snd_apply_self]

theorem continuous_conjugationCompletionEquiv (w : RamanujanSelberg.Pl k) : Continuous (conjugationCompletionEquiv g w) :=
  AddMonoidHomClass.continuous_of_bound (conjugationCompletionEquiv g w) 1 fun z => by rw [norm_conjugationCompletionEquiv, one_mul]

theorem conjugationCompletionEquiv_algebraMap (w : RamanujanSelberg.Pl k) (a : k) :
    conjugationCompletionEquiv g w (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := by
  set x : RamanujanSelberg.Ad k := algebraMap k (RamanujanSelberg.Ad k) a with hx
  have hxw : ∀ u : RamanujanSelberg.Pl k, x.2 u = algebraMap k (u.adicCompletion k) a := fun u => rfl
  have hD : (g.c (x - adeleSingleAtPlace (conjOf w) (x.2 (conjOf w)))).2 w = 0 := by
    have := cn g (x - adeleSingleAtPlace (conjOf w) (x.2 (conjOf w))) w
    rw [snd_sub, iw_snd_apply_self, sub_self, norm_zero] at this
    exact norm_eq_zero.1 this
  rw [map_sub, snd_sub, sub_eq_zero] at hD
  rw [conjugationCompletionEquiv_apply, ← hxw, ← hD, hx, g.hc.2 a]
  rfl

theorem jFin_val {N : ℕ} (u : RamanujanSelberg.Pl k) (Y : GL (Fin N) (u.adicCompletion k)) (a b : Fin N) :
    (RamanujanSelberg.finitePlaceEmbedding u Y).val a b = (if a = b then (1 : RamanujanSelberg.Ad k) else 0) + adeleSingleAtPlace u (Y.val a b - if a = b then 1 else 0) := by
  simp only [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.one_apply]
  rfl

theorem bar_jFin {N : ℕ} (w : RamanujanSelberg.Pl k) (Y : GL (Fin N) ((conjOf w).adicCompletion k)) :
    g.bar (RamanujanSelberg.finitePlaceEmbedding (conjOf w) Y) = RamanujanSelberg.finitePlaceEmbedding w (Matrix.GeneralLinearGroup.map (conjugationCompletionEquiv g w).toRingHom Y) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show g.c ((RamanujanSelberg.finitePlaceEmbedding (conjOf w) Y).val a b) = (RamanujanSelberg.finitePlaceEmbedding w (Matrix.GeneralLinearGroup.map (conjugationCompletionEquiv g w).toRingHom Y)).val a b
  rw [jFin_val, jFin_val, map_add, conj_placeInclusion]
  show _ + adeleSingleAtPlace w (conjugationCompletionEquiv g w _) = _ + adeleSingleAtPlace w (conjugationCompletionEquiv g w (Y.val a b) - _)
  rw [map_sub]
  split_ifs
  · rw [map_one, map_one]
  · rw [map_zero, map_zero]

abbrev mT (w : RamanujanSelberg.Pl k) (r : ℕ) : (LocalCorrespondence.lf (conjOf w)).G r →* (LocalCorrespondence.lf w).G r :=
  Matrix.GeneralLinearGroup.map (conjugationCompletionEquiv g w).toRingHom

theorem continuous_mT (w : RamanujanSelberg.Pl k) (r : ℕ) : Continuous (mT g w r) := by
  apply Continuous.units_map
  exact continuous_id.matrix_map (continuous_conjugationCompletionEquiv g w)

theorem surjective_mT (w : RamanujanSelberg.Pl k) (r : ℕ) : Function.Surjective (mT g w r) := by
  intro y
  refine ⟨Matrix.GeneralLinearGroup.map (conjugationCompletionEquiv g w).symm.toRingHom y, Units.ext (Matrix.ext fun i j => ?_)⟩
  change (conjugationCompletionEquiv g w) ((conjugationCompletionEquiv g w).symm (y.val i j)) = y.val i j
  exact (conjugationCompletionEquiv g w).apply_symm_apply _

def sb (w : RamanujanSelberg.Pl k) {r : ℕ} (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r where
  V := τ.V
  π := τ.π.comp (mT g w r)
  smooth a := (τ.smooth a).preimage (continuous_mT g w r)
  irr := ArtinGaloisProofs.ConjugateCompletionIso.irr_comp τ.π (mT g w r) (surjective_mT g w r) τ.irr

theorem conjugateTransportRep_apply (w : RamanujanSelberg.Pl k) {r : ℕ} (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (x : (LocalCorrespondence.lf (conjOf w)).G r) (a : τ.V) :
    (sb g w τ).π x a = τ.π (mT g w r x) a := rfl

theorem trp_sb_self (w : RamanujanSelberg.Pl k) {r : ℕ} (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) : ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport (sb g w τ) τ :=
  ⟨conjugationCompletionEquiv g w, LinearEquiv.refl ℂ _, continuous_conjugationCompletionEquiv g w, conjugationCompletionEquiv_algebraMap g w, fun _ _ => rfl⟩

end ArtinGaloisProofs.TranslationKernelConjugation
