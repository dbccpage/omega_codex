import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Annulus
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section hil
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))

def SphericalL2Submodule₂ : Submodule ℂ (RamanujanSelberg.G k r → ℂ) where
  carrier := {f | Z.L2 Sg f}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun q g => by simp only [Pi.add_apply, ha.2.1 q g, hb.2.1 q g],
    fun v hv x hx g => by simp only [Pi.add_apply, ha.2.2.1 v hv x hx g, hb.2.2.1 v hv x hx g], ha.2.2.2.add hb.2.2.2⟩
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ _ => rfl, MemLp.zero⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, fun q g => by simp only [Pi.smul_apply, hf.2.1 q g],
    fun v hv x hx g => by simp only [Pi.smul_apply, hf.2.2.1 v hv x hx g], hf.2.2.2.const_smul c⟩

abbrev L2D := Lp ℂ 2 (Z.μ.restrict Z.D)

def toL : SphericalL2Submodule₂ Z Sg →ₗ[ℂ] L2D Z where
  toFun f := MemLp.toLp f.1 f.2.2.2.2
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

def HS : Submodule ℂ (L2D Z) := (LinearMap.range (toL Z Sg)).topologicalClosure

instance : CompleteSpace (HS Z Sg) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def toH : SphericalL2Submodule₂ Z Sg →ₗ[ℂ] HS Z Sg := (toL Z Sg).codRestrict (HS Z Sg)
  (fun f => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ f))

theorem coe_toSphericalHilbert (f : SphericalL2Submodule₂ Z Sg) : ((toH Z Sg f : HS Z Sg) : L2D Z) = toL Z Sg f := rfl

theorem denseRange_toSphericalHilbert : DenseRange (toH Z Sg) := by
  intro x
  rw [closure_subtype]
  have : ((↑) : HS Z Sg → L2D Z) '' Set.range (toH Z Sg) = Set.range (toL Z Sg) := by
    ext y; constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩; exact ⟨toH Z Sg f, ⟨f, rfl⟩, rfl⟩
  rw [this]
  exact x.2

theorem norm_toSphericalHilbert (f : SphericalL2Submodule₂ Z Sg) : ‖toH Z Sg f‖ = (eLpNorm f.1 2 (Z.μ.restrict Z.D)).toReal := by
  show ‖(toL Z Sg f : L2D Z)‖ = _
  exact Lp.norm_toLp _ f.2.2.2.2

end hil

section op
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]

theorem hecke_zero (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) : RamanujanSelberg.hecke v g (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  obtain ⟨S, -, hS⟩ := exists_finset_hecke_eq_sum v g
  funext x; simp [hS]

def HkV {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) : SphericalL2Submodule₂ Z Sg →ₗ[ℂ] SphericalL2Submodule₂ Z Sg where
  toFun f := ⟨RamanujanSelberg.hecke v g f.1, sphericalL2_hecke Z hv g f.2⟩
  map_add' f f' := Subtype.ext (by
    show RamanujanSelberg.hecke v g (f.1 + f'.1) = RamanujanSelberg.hecke v g f.1 + RamanujanSelberg.hecke v g f'.1
    have := hecke_smul_add₂ v g 1 f.1 f'.1; simpa using this)
  map_smul' c f := Subtype.ext (by
    show RamanujanSelberg.hecke v g (c • f.1) = c • RamanujanSelberg.hecke v g f.1
    have := hecke_smul_add₂ v g c f.1 0; simpa [hecke_zero] using this)

theorem val_sphericalHeckeMap {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) (f : SphericalL2Submodule₂ Z Sg) :
    (HkV Z Sg hv g f).1 = RamanujanSelberg.hecke v g f.1 := rfl

theorem sphericalHeckeMap_bounded {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) :
    ∃ C, ∀ f, ‖toH Z Sg (HkV Z Sg hv g f)‖ ≤ C * ‖toH Z Sg f‖ := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) g
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ
  refine ⟨J.card, fun f => ?_⟩
  rw [norm_toSphericalHilbert, norm_toSphericalHilbert]
  have h := eLpNorm_hecke_le_card_mul Z hv g hJ f.2
  have hf : eLpNorm f.1 2 (Z.μ.restrict Z.D) ≠ ⊤ := MemLp.eLpNorm_ne_top f.2.2.2.2
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  exact this

def Top {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) : HS Z Sg →L[ℂ] HS Z Sg :=
  ((toH Z Sg).comp (HkV Z Sg hv g)).extendOfNorm (toH Z Sg)

theorem Top_eq {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) (f : SphericalL2Submodule₂ Z Sg) :
    Top Z Sg hv g (toH Z Sg f) = toH Z Sg (HkV Z Sg hv g f) :=
  LinearMap.extendOfNorm_eq (denseRange_toSphericalHilbert Z Sg) (sphericalHeckeMap_bounded Z Sg hv g) f

omit [Z.μ.IsMulRightInvariant] in
theorem H_ext {A B : HS Z Sg →L[ℂ] HS Z Sg} (h : ∀ f, A (toH Z Sg f) = B (toH Z Sg f)) : A = B :=
  ContinuousLinearMap.ext fun x => (denseRange_toSphericalHilbert Z Sg).induction_on x (isClosed_eq A.continuous B.continuous) h

theorem Top_comm {v v' : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (hv' : v' ∉ Sg) (g : GL (Fin r) (v.adicCompletion k))
    (g' : GL (Fin r) (v'.adicCompletion k))
    (h : ∀ f : SphericalL2Submodule₂ Z Sg, RamanujanSelberg.hecke v g (RamanujanSelberg.hecke v' g' f.1) = RamanujanSelberg.hecke v' g' (RamanujanSelberg.hecke v g f.1)) :
    Commute (Top Z Sg hv g) (Top Z Sg hv' g') := by
  refine H_ext Z Sg fun f => ?_
  show Top Z Sg hv g (Top Z Sg hv' g' (toH Z Sg f)) = Top Z Sg hv' g' (Top Z Sg hv g (toH Z Sg f))
  rw [Top_eq, Top_eq, Top_eq, Top_eq]
  congr 1
  exact Subtype.ext (h f)

end op
end ArtinGaloisProofs.HeckeSpectralMeasurePair
