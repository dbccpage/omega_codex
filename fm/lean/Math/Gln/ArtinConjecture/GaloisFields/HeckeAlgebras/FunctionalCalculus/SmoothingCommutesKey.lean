import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.AssemblyKey
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def adeleInfiniteComponentHom : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def evW (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k where
  toFun x := x.2 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def iv (v : RamanujanSelberg.Pl k) (x : v.adicCompletion k) : RamanujanSelberg.Ad k :=
  ((0 : InfiniteAdeleRing k), (RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v x :
    IsDedekindDomain.FiniteAdeleRing (𝓞 k) k))

theorem jFin_val (v : RamanujanSelberg.Pl k) (a : GL (Fin r) (v.adicCompletion k)) :
    (RamanujanSelberg.finitePlaceEmbedding v a : RamanujanSelberg.G k r).val = 1 + (a.val - 1).map (iv v) := rfl

theorem jFin_map (v : RamanujanSelberg.Pl k) (a : GL (Fin r) (v.adicCompletion k)) {R : Type} [CommRing R] (φ : RamanujanSelberg.Ad k →+* R)
    (hφ : ∀ x, φ (iv v x) = 0) : (RamanujanSelberg.finitePlaceEmbedding v a : RamanujanSelberg.G k r).val.map φ = 1 := by
  ext i j
  rw [jFin_val, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.map_apply, hφ, add_zero, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

theorem localEmbedding_commute_of_component_eq_one (v : RamanujanSelberg.Pl k) (a : GL (Fin r) (v.adicCompletion k)) (h : RamanujanSelberg.G k r) (hv : cpt v h = 1) :
    RamanujanSelberg.finitePlaceEmbedding v a * h = h * RamanujanSelberg.finitePlaceEmbedding v a := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  have hvm : h.val.map (evW v) = 1 := congrArg Units.val hv
  ext i j
  refine Prod.ext ?_ ?_
  · have e : ∀ M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k), (M i j).1 = M.map adeleInfiniteComponentHom i j := fun M => rfl
    rw [e, e, Matrix.map_mul, Matrix.map_mul, jFin_map v a adeleInfiniteComponentHom (fun x => rfl), one_mul, mul_one]
  · apply IsDedekindDomain.FiniteAdeleRing.ext
    intro w
    have e : ∀ M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k), (M i j).2 w = M.map (evW w) i j := fun M => rfl
    rw [e, e, Matrix.map_mul, Matrix.map_mul]
    by_cases hw : w = v
    · subst hw
      rw [hvm, one_mul, mul_one]
    · rw [jFin_map v a (evW w) (fun x => RestrictedProduct.single_eq_of_ne' (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) x (Ne.symm hw)), one_mul, mul_one]

theorem cpt_jFin (v : RamanujanSelberg.Pl k) (a : GL (Fin r) (v.adicCompletion k)) : cpt v (RamanujanSelberg.finitePlaceEmbedding v a : RamanujanSelberg.G k r) = a := by
  apply Units.ext
  show (RamanujanSelberg.finitePlaceEmbedding v a : RamanujanSelberg.G k r).val.map (evW v) = a.val
  ext i j
  rw [jFin_val, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.map_apply]
  have : evW v (iv v ((a.val - 1) i j)) = (a.val - 1) i j :=
    RestrictedProduct.single_eq_same (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v _
  rw [this, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem orbit_finite (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    (MulAction.orbit (RamanujanSelberg.KO v r) (g : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)).Finite := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  exact CyclicBaseChange.A.DistinguishedPeriods.orbit_fin SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open g

theorem perm_sum (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) (f : RamanujanSelberg.G k r → ℂ)
    (hf : ∀ x ∈ RamanujanSelberg.KO v r, ∀ y, f (y * RamanujanSelberg.finitePlaceEmbedding v x) = f y) (kk : GL (Fin r) (v.adicCompletion k))
    (hkk : kk ∈ RamanujanSelberg.KO v r) (y : RamanujanSelberg.G k r) :
    ∑ᶠ c ∈ MulAction.orbit (RamanujanSelberg.KO v r) (g : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r),
        f (y * RamanujanSelberg.finitePlaceEmbedding v kk * RamanujanSelberg.finitePlaceEmbedding v c.out) =
      ∑ᶠ c ∈ MulAction.orbit (RamanujanSelberg.KO v r) (g : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r), f (y * RamanujanSelberg.finitePlaceEmbedding v c.out) := by
  let K' : RamanujanSelberg.KO v r := ⟨kk, hkk⟩
  refine finsum_mem_eq_of_bijOn (fun c => K' • c) ⟨?_, ?_, ?_⟩ ?_
  · rintro c ⟨m, rfl⟩
    exact ⟨K' * m, mul_smul _ _ _⟩
  · intro c _ c' _ h
    exact smul_left_cancel K' h
  · rintro c ⟨m, rfl⟩
    refine ⟨K'⁻¹ • (m • (g : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r)), ⟨K'⁻¹ * m, mul_smul _ _ _⟩, ?_⟩
    show K' • K'⁻¹ • _ = _
    rw [smul_inv_smul]
  · intro c _
    show f (y * RamanujanSelberg.finitePlaceEmbedding v kk * RamanujanSelberg.finitePlaceEmbedding v c.out) = f (y * RamanujanSelberg.finitePlaceEmbedding v (K' • c).out)
    have e1 : K' • c = ((kk * c.out : GL (Fin r) (v.adicCompletion k)) : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) (kk * c.out)
    rw [e1, hm, map_mul, map_mul, ← mul_assoc, ← mul_assoc, hf _ m.2]

theorem smoothingCommutesHecke_holds : ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements.SmoothingCommutesHecke := by
  intro hSat hSp hK hA k _ _ _ r Z hr Sg β hβ v hv g u hu
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have hO := orbit_finite v g
  have hβc : Continuous β := (hβ.1 []).1
  have hβs : HasCompactSupport β := hβ.2.2.1
  have hβv := hβ.2.2.2.2 v hv
  have huK := hu.2.2.1 v hv
  funext x
  unfold Fix.R RamanujanSelberg.hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ hO]
  have hpt : ∀ h, β h * ∑ᶠ c ∈ MulAction.orbit (RamanujanSelberg.KO v r) (g : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r),
      u (x * h * RamanujanSelberg.finitePlaceEmbedding v c.out) = ∑ c ∈ hO.toFinset, β h * u (x * RamanujanSelberg.finitePlaceEmbedding v c.out * h) := by
    intro h
    by_cases hb : β h = 0
    · simp [hb]
    have hkk := hβv.1 h hb
    set kk := cpt v h
    set h' := h * (RamanujanSelberg.finitePlaceEmbedding v kk)⁻¹ with hh'
    have hc : cpt v h' = 1 := by rw [hh', map_mul, map_inv, cpt_jFin, mul_inv_cancel]
    have hh : h = h' * RamanujanSelberg.finitePlaceEmbedding v kk := by rw [hh', inv_mul_cancel_right]
    rw [← Finset.mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ hO]
    congr 1
    have e1 : ∀ c : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r,
        u (x * h * RamanujanSelberg.finitePlaceEmbedding v c.out) = u (x * h' * RamanujanSelberg.finitePlaceEmbedding v kk * RamanujanSelberg.finitePlaceEmbedding v c.out) := fun c => by
      rw [hh, ← mul_assoc]
    have e2 : ∀ c : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r,
        u (x * RamanujanSelberg.finitePlaceEmbedding v c.out * h) = u (x * h' * RamanujanSelberg.finitePlaceEmbedding v c.out) := fun c => by
      rw [hh, ← mul_assoc, huK _ hkk, mul_assoc x, localEmbedding_commute_of_component_eq_one v c.out h' hc, ← mul_assoc]
    simp only [e1, e2]
    exact perm_sum v g u huK kk hkk (x * h')
  simp only [hpt]
  refine integral_finset_sum _ fun c _ => ?_
  refine Continuous.integrable_of_hasCompactSupport ?_ (hβs.mul_right)
  exact hβc.mul (hu.1.comp (continuous_const.mul continuous_id))

end ArtinGaloisProofs.ClosedSpanOperatorsKey
