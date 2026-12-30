import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.InertSphericalForms
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Matrix Topology IsDedekindDomain ArtinGalois.UGrp ArtinGalois.UGrpF
namespace ArtinGaloisProofs.AdelicGroupInfiniteSplitting
variable {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n))

abbrev UnitaryDatumGroup := (ud D).H
abbrev AdelicQuadraticMatrix := Matrix (Fin n) (Fin n) (Q (A Kp) (algebraMap Kp (A Kp) D.d))

def mm (g : UnitaryDatumGroup D) : AdelicQuadraticMatrix D := mA D g

theorem eq_of_adelicMatrix_eq {g h : UnitaryDatumGroup D} (e : mm D g = mm D h) : g = h := Subtype.ext (Units.ext e)
theorem adelicMatrix_mul (g h : UnitaryDatumGroup D) : mm D (g * h) = mm D g * mm D h := rfl
theorem adelicMatrix_one : mm D (1 : UnitaryDatumGroup D) = 1 := rfl

theorem A_ext {x y : A Kp} (h1 : infiniteAdeleProj x = infiniteAdeleProj y) (h2 : ∀ v, pv v x = pv v y) : x = y :=
  Prod.ext h1 (Subtype.ext (funext h2))

instance instSecondCountableTopologyInfiniteAdeleRing : SecondCountableTopology (InfiniteAdeleRing Kp) :=
  have (w : InfinitePlace Kp) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  inferInstanceAs (SecondCountableTopology (∀ w : InfinitePlace Kp, w.Completion))

instance sc_A : SecondCountableTopology (A Kp) :=
  inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing Kp × FiniteAdeleRing (𝓞 Kp) Kp))

instance t2_A : T2Space (A Kp) :=
  have : T2Space (InfiniteAdeleRing Kp) := inferInstanceAs (T2Space (∀ w : InfinitePlace Kp, w.Completion))
  inferInstanceAs (T2Space (InfiniteAdeleRing Kp × FiniteAdeleRing (𝓞 Kp) Kp))

instance lc_A : LocallyCompactSpace (A Kp) :=
  have : LocallyCompactSpace (InfiniteAdeleRing Kp) :=
    inferInstanceAs (LocallyCompactSpace (∀ w : InfinitePlace Kp, w.Completion))
  inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing Kp × FiniteAdeleRing (𝓞 Kp) Kp))

section H1
variable [hH : Fact (D.H = 1)]

theorem hermitianForm_map_adele_eq_one : D.H.map (quadraticRingMap (algebraMap Kp (A Kp)) D.d) = 1 := by
  rw [hH.out]; exact Matrix.map_one _ (map_zero _) (map_one _)

theorem star_adelicMatrix_mul_self (g : UnitaryDatumGroup D) : star (mm D g) * mm D g = 1 := by
  have h : star (mm D g) * D.H.map (quadraticRingMap (algebraMap Kp (A Kp)) D.d) * mm D g =
      D.H.map (quadraticRingMap (algebraMap Kp (A Kp)) D.d) := (show UnitaryAdelicPoints₂ D from g).2
  rwa [hermitianForm_map_adele_eq_one, Matrix.mul_one] at h

theorem adelicMatrix_inv (g : UnitaryDatumGroup D) : mm D g⁻¹ = star (mm D g) := by
  refine (left_inv_eq_right_inv (star_adelicMatrix_mul_self D g) ?_).symm
  rw [← adelicMatrix_mul, mul_inv_cancel, adelicMatrix_one]

def mk (M : AdelicQuadraticMatrix D) (h : star M * M = 1) : UnitaryDatumGroup D :=
  (⟨⟨M, star M, mul_eq_one_comm.1 h, h⟩, by
    show star M * D.H.map (quadraticRingMap (algebraMap Kp (A Kp)) D.d) * M = D.H.map (quadraticRingMap (algebraMap Kp (A Kp)) D.d)
    rw [hermitianForm_map_adele_eq_one, Matrix.mul_one, h]⟩ : UnitaryAdelicPoints₂ D)

@[simp] theorem mm_mk_eq_self (M : AdelicQuadraticMatrix D) (h : star M * M = 1) : mm D (mk D M h) = M := rfl

theorem star_apply' (M : AdelicQuadraticMatrix D) (i j : Fin n) : (star M) i j = star (M j i) := rfl

theorem Q_star_cont {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {a : R} :
    Continuous fun z : Q R a => star z := continuous_induced_rng.2 (by
  show Continuous fun z : Q R a => ((star z).re, (star z).im)
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  fun_prop)

theorem star_cont : Continuous fun M : AdelicQuadraticMatrix D => star M :=
  continuous_pi fun i => continuous_pi fun j =>
    Q_star_cont.comp ((continuous_apply i).comp (continuous_apply j))

def toP (M : AdelicQuadraticMatrix D) : Fin n → Fin n → A Kp × A Kp := fun i j => ((M i j).re, (M i j).im)

theorem isEmbedding_toP : IsEmbedding (toP D) := by
  have h : IsEmbedding fun z : Q (A Kp) (algebraMap Kp (A Kp) D.d) => (z.re, z.im) :=
    ⟨⟨rfl⟩, fun x y e => QuadraticAlgebra.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  exact IsEmbedding.piMap fun _ => IsEmbedding.piMap fun _ => h

theorem isInducing_mm : IsInducing (mm D) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · refine continuous_iff_le_induced.1 ((isEmbedding_toP D).isInducing.continuous_iff.2 ?_)
    exact continuous_fst.comp (@continuous_induced_dom (UnitaryDatumGroup D) _ (coA D) inferInstance)
  · refine (continuous_iff_le_induced (f := fun g : UnitaryDatumGroup D => coA D g)).1 ?_
    let t := TopologicalSpace.induced (mm D) inferInstance
    have c : @Continuous _ _ t _ (mm D) := continuous_induced_dom
    have c2 : @Continuous _ _ t _ fun g => star (mm D g) := (star_cont D).comp c
    have e : (fun g : UnitaryDatumGroup D => coA D g) = fun g => (toP D (mm D g), toP D (star (mm D g))) :=
      funext fun g => Prod.ext rfl (congrArg (toP D) (adelicMatrix_inv D g))
    rw [e]
    exact ((isEmbedding_toP D).continuous.comp c).prodMk ((isEmbedding_toP D).continuous.comp c2)

theorem continuous_adelicMatrix₂ : Continuous (mm D) := (isInducing_mm D).continuous

instance topGroup : IsTopologicalGroup (UnitaryDatumGroup D) where
  continuous_mul := (isInducing_mm D).continuous_iff.2 (by
    show Continuous fun p : UnitaryDatumGroup D × UnitaryDatumGroup D => mm D p.1 * mm D p.2
    exact ((continuous_adelicMatrix₂ D).comp continuous_fst).mul ((continuous_adelicMatrix₂ D).comp continuous_snd))
  continuous_inv := (isInducing_mm D).continuous_iff.2 (by
    have : (mm D ∘ fun g => g⁻¹) = fun g => star (mm D g) := funext (adelicMatrix_inv D)
    rw [this]
    exact (star_cont D).comp (continuous_adelicMatrix₂ D))

theorem isEmbedding_mm : IsEmbedding (mm D) := ⟨isInducing_mm D, fun _ _ => eq_of_adelicMatrix_eq D⟩

theorem isClosedEmbedding_mm : IsClosedEmbedding (mm D) := by
  refine ⟨isEmbedding_mm D, ?_⟩
  have : Set.range (mm D) = {M : AdelicQuadraticMatrix D | star M * M = 1} := by
    ext M
    exact ⟨fun ⟨g, e⟩ => e ▸ star_adelicMatrix_mul_self D g, fun h => ⟨mk D M h, rfl⟩⟩
  rw [this]
  have : T2Space (AdelicQuadraticMatrix D) := (isEmbedding_toP D).t2Space
  exact isClosed_eq ((star_cont D).mul continuous_id) continuous_const

theorem isClosedEmbedding_toP : IsClosedEmbedding (toP D) :=
  ⟨isEmbedding_toP D, by
    have : Set.range (toP D) = Set.univ := Set.eq_univ_of_forall fun f =>
      ⟨Matrix.of fun i j => ⟨(f i j).1, (f i j).2⟩, rfl⟩
    rw [this]; exact isClosed_univ⟩

theorem co_closed : IsClosedEmbedding fun g : UnitaryDatumGroup D => toP D (mm D g) :=
  (isClosedEmbedding_toP D).comp (isClosedEmbedding_mm D)

instance t2 : T2Space (UnitaryDatumGroup D) := (co_closed D).isEmbedding.t2Space
instance lc : LocallyCompactSpace (UnitaryDatumGroup D) := (co_closed D).locallyCompactSpace
instance sc : SecondCountableTopology (UnitaryDatumGroup D) := (co_closed D).isEmbedding.secondCountableTopology
instance borel₂ : BorelSpace (UnitaryDatumGroup D) := ⟨rfl⟩

def mixedComponentMatrix (g h : UnitaryDatumGroup D) : AdelicQuadraticMatrix D := Matrix.of fun i j =>
  ⟨((mm D g i j).re.1, (mm D h i j).re.2), ((mm D g i j).im.1, (mm D h i j).im.2)⟩

theorem map_inf (g h : UnitaryDatumGroup D) :
    (mixedComponentMatrix D g h).map (quadraticRingMap infiniteAdeleProj (algebraMap Kp (A Kp) D.d)) = (mm D g).map (quadraticRingMap infiniteAdeleProj _) := rfl
theorem map_fin (g h : UnitaryDatumGroup D) (v : HeightOneSpectrum (𝓞 Kp)) :
    (mixedComponentMatrix D g h).map (quadraticRingMap (pv v) (algebraMap Kp (A Kp) D.d)) = (mm D h).map (quadraticRingMap (pv v) _) := rfl

theorem adelicQuadraticMatrix_ext {M N : AdelicQuadraticMatrix D} (h1 : M.map (quadraticRingMap infiniteAdeleProj (algebraMap Kp (A Kp) D.d)) = N.map (quadraticRingMap infiniteAdeleProj _))
    (h2 : ∀ v, M.map (quadraticRingMap (pv v) (algebraMap Kp (A Kp) D.d)) = N.map (quadraticRingMap (pv v) _)) : M = N :=
  Matrix.ext fun i j => QuadraticAlgebra.ext
    (A_ext (congrArg (fun X => (X i j).re) h1) fun v => congrArg (fun X => (X i j).re) (h2 v))
    (A_ext (congrArg (fun X => (X i j).im) h1) fun v => congrArg (fun X => (X i j).im) (h2 v))

theorem map_unit {S : Type} [CommRing S] (f : A Kp →+* S) (M : AdelicQuadraticMatrix D) :
    (star M * M).map (quadraticRingMap f (algebraMap Kp (A Kp) D.d)) = star (M.map (quadraticRingMap f _)) * M.map (quadraticRingMap f _) := by
  rw [Matrix.map_mul]
  congr 1
  exact Matrix.ext fun i j => quadraticRingMap_star f _ (M j i)

theorem star_mixedComponentMatrix_mul_self (g h : UnitaryDatumGroup D) : star (mixedComponentMatrix D g h) * mixedComponentMatrix D g h = 1 := by
  refine adelicQuadraticMatrix_ext D ?_ fun v => ?_
  · rw [map_unit, map_inf, ← map_unit, star_adelicMatrix_mul_self]
  · rw [map_unit, map_fin, ← map_unit, star_adelicMatrix_mul_self]

def mix (g h : UnitaryDatumGroup D) : UnitaryDatumGroup D := mk D (mixedComponentMatrix D g h) (star_mixedComponentMatrix_mul_self D g h)

theorem mm_mix_eq_mixM (g h : UnitaryDatumGroup D) : mm D (mix D g h) = mixedComponentMatrix D g h := rfl

theorem mix_mul (g h g' h' : UnitaryDatumGroup D) : mix D g h * mix D g' h' = mix D (g * g') (h * h') := by
  refine eq_of_adelicMatrix_eq D (adelicQuadraticMatrix_ext D ?_ fun v => ?_)
  · rw [adelicMatrix_mul, Matrix.map_mul, mm_mix_eq_mixM, mm_mix_eq_mixM, mm_mix_eq_mixM, map_inf, map_inf, map_inf, adelicMatrix_mul, Matrix.map_mul]
  · rw [adelicMatrix_mul, Matrix.map_mul, mm_mix_eq_mixM, mm_mix_eq_mixM, mm_mix_eq_mixM, map_fin, map_fin, map_fin, adelicMatrix_mul, Matrix.map_mul]

theorem mix_self (g : UnitaryDatumGroup D) : mix D g g = g := eq_of_adelicMatrix_eq D (adelicQuadraticMatrix_ext D rfl fun _ => rfl)

theorem mix_cont : Continuous fun p : UnitaryDatumGroup D × UnitaryDatumGroup D => mix D p.1 p.2 := by
  refine (co_closed D).isInducing.continuous_iff.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  have c1 : Continuous fun p : UnitaryDatumGroup D × UnitaryDatumGroup D => toP D (mm D p.1) i j :=
    ((continuous_apply j).comp (continuous_apply i)).comp ((co_closed D).continuous.comp continuous_fst)
  have c2 : Continuous fun p : UnitaryDatumGroup D × UnitaryDatumGroup D => toP D (mm D p.2) i j :=
    ((continuous_apply j).comp (continuous_apply i)).comp ((co_closed D).continuous.comp continuous_snd)
  exact ((c1.fst.fst).prodMk c2.fst.snd).prodMk (c1.snd.fst.prodMk c2.snd.snd)

def pF : UnitaryDatumGroup D →* UnitaryDatumGroup D where
  toFun g := mix D 1 g
  map_one' := mix_self D 1
  map_mul' g h := by rw [mix_mul, mul_one]
def pI : UnitaryDatumGroup D →* UnitaryDatumGroup D where
  toFun g := mix D g 1
  map_one' := mix_self D 1
  map_mul' g h := by rw [mix_mul, mul_one]

theorem continuous_finitePart₅ : Continuous (pF D) := (mix_cont D).comp (continuous_const.prodMk continuous_id)
theorem continuous_infinitePart₂ : Continuous (pI D) := (mix_cont D).comp (continuous_id.prodMk continuous_const)
theorem infinitePart_mul_finitePart (g : UnitaryDatumGroup D) : pI D g * pF D g = g := by
  show mix D g 1 * mix D 1 g = g
  rw [mix_mul, mul_one, one_mul, mix_self]
theorem infinitePart_mul_finitePart_comm (g h : UnitaryDatumGroup D) : pI D g * pF D h = pF D h * pI D g := by
  show mix D g 1 * mix D 1 h = mix D 1 h * mix D g 1
  simp only [mix_mul, mul_one, one_mul]

def lv (v : HeightOneSpectrum (𝓞 Kp)) : UnitaryDatumGroup D →* UnitaryLocalPoints D v := loc D v
def li : UnitaryDatumGroup D →* UnitaryArchimedeanPoints D := locInf D

theorem loc_eq_iff {v : HeightOneSpectrum (𝓞 Kp)} {g h : UnitaryDatumGroup D} :
    lv D v g = lv D v h ↔ (mm D g).map (quadraticRingMap (pv v) _) = (mm D h).map (quadraticRingMap (pv v) _) :=
  ⟨fun e => congrArg (fun x => x.1.val) e, fun e => Subtype.ext (Units.ext e)⟩
theorem locInf_eq_iff {g h : UnitaryDatumGroup D} :
    li D g = li D h ↔ (mm D g).map (quadraticRingMap infiniteAdeleProj _) = (mm D h).map (quadraticRingMap infiniteAdeleProj _) :=
  ⟨fun e => congrArg (fun x => x.1.val) e, fun e => Subtype.ext (Units.ext e)⟩

theorem loc_mix (g h : UnitaryDatumGroup D) (v : HeightOneSpectrum (𝓞 Kp)) : lv D v (mix D g h) = lv D v h :=
  (loc_eq_iff D).2 rfl
theorem locInf_mix (g h : UnitaryDatumGroup D) : li D (mix D g h) = li D g := (locInf_eq_iff D).2 rfl

theorem adelicGroup_ext_localComponents {g h : UnitaryDatumGroup D} (h1 : li D g = li D h) (h2 : ∀ v, lv D v g = lv D v h) : g = h :=
  eq_of_adelicMatrix_eq D (adelicQuadraticMatrix_ext D ((locInf_eq_iff D).1 h1) fun v => (loc_eq_iff D).1 (h2 v))

end H1
end ArtinGaloisProofs.AdelicGroupInfiniteSplitting
