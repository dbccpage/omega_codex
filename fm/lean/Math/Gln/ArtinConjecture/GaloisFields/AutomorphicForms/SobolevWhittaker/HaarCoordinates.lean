import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.CongruenceSubgroupCompact
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.IteratedIntegral
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.MatrixLebesgueMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
set_option autoImplicit false
open NumberField Matrix MeasureTheory IsDedekindDomain
open NumberField.InfinitePlace.Completion
open scoped Classical Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem eG_jC_eq_jC (a : LieAlgebraBasisIndex k r) (U : GL (Fin r) ℂ) :
    eG (ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ a.1 U) = AutomorphicRepresentationsGL.jC ⟨a.1, IsTotallyComplex.isComplex a.1⟩ U :=
  RamanujanSelberg.AdelicModelIsomorphism.e_co heG ⟨a.1, IsTotallyComplex.isComplex a.1⟩ U

def ρw (w : AutomorphicRepresentationsGL.CP k) : RamanujanSelberg.GK k r →* Matrix (Fin r) (Fin r) ℂ :=
  (Units.coeHom _).comp ((Pi.evalMonoidHom (fun _ : AutomorphicRepresentationsGL.CP k => GL (Fin r) ℂ) w).comp
    ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _)))

theorem Gl_apply (w : AutomorphicRepresentationsGL.CP k) : ∀ (l : List (LieAlgebraBasisIndex k r)) (t : LieAlgebraBasisIndex k r → ℝ),
    OneParameterProduct l t w = (l.map fun a => OneParameterSubgroup a (t a) w).prod
  | [], _ => rfl
  | a :: l, t => by rw [List.map_cons, List.prod_cons, ← Gl_apply w l t]; rfl

theorem ρw_e (w : AutomorphicRepresentationsGL.CP k) (δ s : ℝ) (a : LieAlgebraBasisIndex k r) : ρw w (eG (ArtinGalois.AutomorphicHeckeAnalysis.e δ a s)) = OneParameterSubgroup a (δ * s) w := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.e
  rw [eG_jC_eq_jC]
  simp only [ρw, MonoidHom.coe_comp, Function.comp_apply, AutomorphicRepresentationsGL.jC, MonoidHom.coe_fst, MonoidHom.coe_snd,
    MonoidHom.inl_apply, MonoidHom.inr_apply, Pi.evalMonoidHom_apply, MonoidHom.mulSingle_apply, Units.coeHom_apply]
  by_cases h : a.1 = w.1
  · have hw : (⟨a.1, IsTotallyComplex.isComplex a.1⟩ : AutomorphicRepresentationsGL.CP k) = w := Subtype.ext h
    rw [hw, Pi.mulSingle_eq_same, IsUnit.unit_spec]
    simp only [OneParameterSubgroup, h, if_true]
    congr 1
  · have hw : w ≠ (⟨a.1, IsTotallyComplex.isComplex a.1⟩ : AutomorphicRepresentationsGL.CP k) := fun e => h (by rw [e])
    rw [Pi.mulSingle_eq_of_ne hw]
    simp [OneParameterSubgroup, h]

theorem complexPart_eq_oneParameterProduct (δ : ℝ) (t : LieAlgebraBasisIndex k r → ℝ) (w : AutomorphicRepresentationsGL.CP k) :
    ((eG (P δ t)).1.2 w).val = OneParameterProduct lets (δ • t) w := by
  have : ((eG (P δ t)).1.2 w).val = ρw w (eG (P δ t)) := rfl
  rw [this, Gl_apply]
  unfold P
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  exact ρw_e w δ (t a) a

theorem oneParameterProduct_finitePart_eq_one (δ : ℝ) (t : LieAlgebraBasisIndex k r → ℝ) : (eG (P δ t)).2 = 1 := by
  have : (eG (P δ t)).2 = (MonoidHom.snd _ _ : RamanujanSelberg.GK k r →* _) (eG (P δ t)) := rfl
  rw [this]
  unfold P
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  simp only [Function.comp_apply]
  unfold ArtinGalois.AutomorphicHeckeAnalysis.e
  rw [eG_jC_eq_jC]
  rfl

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem eX_P (δ : ℝ) (t : LieAlgebraBasisIndex k r → ℝ) (y : GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) :
    RankinSelbergTheory.E5.eX ((ExponentialCoordinateMap (δ • t), y) : InfinitePlaceMatrices k r × GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) = ((eG (P δ t)).1, y) := by
  refine Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext fun w => ?_)) rfl
  apply Units.ext
  have e1 : of ((ExponentialCoordinateMap (k := k) (r := r) (δ • t)).2 w) = ((eG (P δ t)).1.2 w).val := by
    rw [complexPart_eq_oneParameterProduct]; rfl
  have hdet : (of ((ExponentialCoordinateMap (k := k) (r := r) (δ • t)).2 w)).det ≠ 0 := by
    rw [e1]; exact ((eG (P δ t)).1.2 w).det_ne_zero
  show (LocalHarmonicAnalysis.Lr.Z.un ((ExponentialCoordinateMap (k := k) (r := r) (δ • t)).2 w)).val = _
  rw [LocalHarmonicAnalysis.Lr.Z.val_un_of_det_ne_zero hdet, e1]

def ExponentialCube (δ : ℝ) : Set (InfinitePlaceMatrices k r) := (fun t => ExponentialCoordinateMap (δ • t)) '' Set.Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1
def FiniteCongruencePart (L : ℕ) : Set (GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := (fun u => (eG u).2) '' LevelCongruenceSet (k := k) (r := r) L

theorem u_of_KF {L : ℕ} {y : GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)} (hy : y ∈ FiniteCongruencePart (k := k) L) :
    ∃ u ∈ LevelCongruenceSet (k := k) (r := r) L, eG u = (1, y) := by
  obtain ⟨u, hu, rfl⟩ := hy
  exact ⟨u, hu, Prod.ext (eG_fst_eq_one_of_infinitePart_eq_one u hu.1) rfl⟩

theorem qa (δ : ℝ) (L : ℕ) (m : InfinitePlaceMatrices k r) (hm : m ∈ ExponentialCube (k := k) δ) (y : GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) (hy : y ∈ FiniteCongruencePart (k := k) L) :
    RankinSelbergTheory.E5.eX (m, y) ∈ eG '' S (k := k) (r := r) δ L := by
  obtain ⟨t, ht, rfl⟩ := hm
  obtain ⟨u, hu, he⟩ := u_of_KF hy
  refine ⟨P δ t * u, ⟨t, ht, u, hu, rfl⟩, ?_⟩
  rw [map_mul, he, eX_P]
  refine Prod.ext ?_ ?_
  · show (eG (P δ t)).1 * 1 = _
    rw [mul_one]
  · show (eG (P δ t)).2 * y = y
    rw [oneParameterProduct_finitePart_eq_one, one_mul]

theorem qb (δ : ℝ) (L : ℕ) (m : InfinitePlaceMatrices k r) (y : GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) (hm : ∀ w, (of (m.2 w)).det ≠ 0)
    (h : RankinSelbergTheory.E5.eX (m, y) ∈ eG '' S (k := k) (r := r) δ L) : m ∈ ExponentialCube (k := k) δ ∧ y ∈ FiniteCongruencePart (k := k) L := by
  obtain ⟨_, ⟨t, ht, u, hu, rfl⟩, he⟩ := h
  have h1 : (eG u).1 = 1 := eG_fst_eq_one_of_infinitePart_eq_one u hu.1
  rw [map_mul] at he
  refine ⟨⟨t, ht, ?_⟩, ⟨u, hu, ?_⟩⟩
  · refine Prod.ext (Subsingleton.elim _ _) (funext fun w => funext fun i => funext fun j => ?_)
    have h2 : ((eG (P δ t) * eG u).1.2 w).val i j = ((RankinSelbergTheory.E5.eX (m, y)).1.2 w).val i j := by rw [he]
    have h3 : ((eG (P δ t) * eG u).1.2 w).val = OneParameterProduct lets (δ • t) w := by
      rw [Prod.fst_mul, h1, mul_one, complexPart_eq_oneParameterProduct]
    have h4 : ((RankinSelbergTheory.E5.eX (m, y)).1.2 w).val = of (m.2 w) := LocalHarmonicAnalysis.Lr.Z.val_un_of_det_ne_zero (hm w)
    rw [h3, h4] at h2
    exact h2
  · have h2 : (eG (P δ t) * eG u).2 = (RankinSelbergTheory.E5.eX (m, y)).2 := by rw [he]
    rw [Prod.snd_mul, oneParameterProduct_finitePart_eq_one, one_mul] at h2
    exact h2

theorem qc (hr : 0 < r) (m : InfinitePlaceMatrices k r) (hm : ∃ w, (of (m.2 w)).det = 0) : RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m = 0 := by
  obtain ⟨w, hw⟩ := hm
  unfold RankinSelbergTheory.GodementJacquetTestFunction₂.RR
  rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw, hr.ne']), mul_zero]

theorem qd (L : ℕ) (ψ : RamanujanSelberg.G k r → ℝ) (hinv : ∀ u ∈ LevelCongruenceSet (k := k) (r := r) L, ∀ x, ψ (x * u) = ψ x)
    (m : InfinitePlaceMatrices k r) (y : GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) (hy : y ∈ FiniteCongruencePart (k := k) L) :
    ψ (eG.symm (RankinSelbergTheory.E5.eX (m, y))) = ψ (eG.symm (RankinSelbergTheory.E5.eX (m, 1))) := by
  obtain ⟨u, hu, he⟩ := u_of_KF hy
  have : RankinSelbergTheory.E5.eX (m, y) = RankinSelbergTheory.E5.eX (m, 1) * eG u := by
    rw [he]
    refine Prod.ext ?_ ?_
    · show _ = (RankinSelbergTheory.E5.eX (m, 1)).1 * 1
      rw [mul_one]; rfl
    · show y = 1 * y
      rw [one_mul]
  rw [this, map_mul, eG.symm_apply_apply, hinv u hu]

end ArtinGaloisProofs.WhittakerSobolevBound
