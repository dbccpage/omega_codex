import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.OneParameterSubgroup
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Statement
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs DworkFamily.St
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem ev_cont (w : RamanujanSelberg.Pl k) : Continuous (fun a : RamanujanSelberg.Ad k => a.2 w) :=
  (RestrictedProduct.continuous_eval w).comp continuous_snd

theorem cpt_cont (w : RamanujanSelberg.Pl k) : Continuous (fun x : RamanujanSelberg.G k r => (cpt w x).val) := by
  show Continuous fun x : RamanujanSelberg.G k r => x.val.map (fun a : RamanujanSelberg.Ad k => a.2 w)
  exact Units.continuous_val.matrix_map (ev_cont w)

theorem continuous_avf (w : RamanujanSelberg.Pl k) : Continuous (fun x : RamanujanSelberg.G k r => localAbsDet x w) := by
  unfold localAbsDet
  exact continuous_norm.comp ((continuous_id.matrix_det).comp (cpt_cont w))

theorem continuous_absDetAtPlace (v : (ArtinGalois.PW.places k).V) : Continuous (fun x : RamanujanSelberg.G k r => avF x v) := by
  unfold avF
  split_ifs
  · exact (continuous_avf _).mul (continuous_avf _)
  · exact continuous_avf _

theorem localAbsDet_mul (x y : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : localAbsDet (x * y) w = localAbsDet x w * localAbsDet y w := by
  unfold localAbsDet; rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]

theorem absDetAtPlace_mul (x y : RamanujanSelberg.G k r) (v : (ArtinGalois.PW.places k).V) : avF (x * y) v = avF x v * avF y v := by
  unfold avF; split_ifs <;> simp only [localAbsDet_mul] <;> ring

theorem det_int (w : RamanujanSelberg.Pl k) (A : Matrix (Fin r) (Fin r) (w.adicCompletion k))
    (h : ∀ i j, A i j ∈ w.adicCompletionIntegers k) : ‖A.det‖ ≤ 1 := by
  let A' : Matrix (Fin r) (Fin r) (w.adicCompletionIntegers k) := fun i j => ⟨A i j, h i j⟩
  have e : A = (w.adicCompletionIntegers k).subtype.mapMatrix A' := by ext i j; rfl
  have hm : A.det ∈ w.adicCompletionIntegers k := by
    rw [e, ← RingHom.map_det]; exact (A'.det).2
  rw [Valued.toNormedField.norm_le_one_iff]
  exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hm

def IntegralInvertibleElements (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) : Set (RamanujanSelberg.G k r) :=
  {y | ∀ i j, (∀ w, (y.val i j).2 w ∈ w.adicCompletionIntegers k) ∧ ∀ w, ((y⁻¹).val i j).2 w ∈ w.adicCompletionIntegers k}

theorem isOpen_Wi : IsOpen (IntegralInvertibleElements k r) := by
  have hO : IsOpen {a : RamanujanSelberg.Ad k | ∀ w, a.2 w ∈ w.adicCompletionIntegers k} :=
    (RestrictedProduct.isOpen_forall_mem (fun w => AutomorphicRepresentationsGL.int_open w)).preimage continuous_snd
  have e : IntegralInvertibleElements k r = ⋂ i, ⋂ j, ((fun y : RamanujanSelberg.G k r => y.val i j) ⁻¹' {a : RamanujanSelberg.Ad k | ∀ w, a.2 w ∈ w.adicCompletionIntegers k} ∩
      (fun y : RamanujanSelberg.G k r => (y⁻¹).val i j) ⁻¹' {a : RamanujanSelberg.Ad k | ∀ w, a.2 w ∈ w.adicCompletionIntegers k}) := by
    ext y; simp [IntegralInvertibleElements]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
  · exact hO.preimage ((Units.continuous_val).matrix_elem i j)
  · exact hO.preimage ((Units.continuous_val.comp continuous_inv).matrix_elem i j)

theorem one_mem_integralInvertibleElements : (1 : RamanujanSelberg.G k r) ∈ IntegralInvertibleElements k r := by
  intro i j
  simp only [inv_one, Units.val_one, Matrix.one_apply, and_self]
  intro w
  split_ifs
  · exact (w.adicCompletionIntegers k).one_mem
  · exact (w.adicCompletionIntegers k).zero_mem

theorem avf_eq_one_of_mem_Wi {y : RamanujanSelberg.G k r} (hy : y ∈ IntegralInvertibleElements k r) (w : RamanujanSelberg.Pl k) : localAbsDet y w = 1 := by
  have h1 : ‖(cpt w y).val.det‖ ≤ 1 := det_int w _ fun i j => (hy i j).1 w
  have h2 : ‖(cpt w y⁻¹).val.det‖ ≤ 1 := det_int w _ fun i j => (hy i j).2 w
  have h3 : ‖(cpt w y).val.det‖ * ‖(cpt w y⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      Matrix.det_one, norm_one]
  unfold localAbsDet
  nlinarith [norm_nonneg (cpt w y).val.det, norm_nonneg (cpt w y⁻¹).val.det]

theorem absDetAtPlace_eq_one_of_mem_integral {y : RamanujanSelberg.G k r} (hy : y ∈ IntegralInvertibleElements k r) (v : (ArtinGalois.PW.places k).V) : avF y v = 1 := by
  unfold avF; split_ifs <;> simp [avf_eq_one_of_mem_Wi hy]

theorem xSlClopen_holds : XSlClopen := by
  intro k _ _ r t
  refine ⟨?_, ?_⟩
  · have e : {x : RamanujanSelberg.G k r | ∀ v, avF x v = RamanujanSelberg.q v.1 ^ (-t v)} = ⋂ v, {x | avF x v = RamanujanSelberg.q v.1 ^ (-t v)} := by
      ext x; simp
    rw [e]
    exact isClosed_iInter fun v => isClosed_eq (continuous_absDetAtPlace v) continuous_const
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hn : (fun z : RamanujanSelberg.G k r => x⁻¹ * z) ⁻¹' IntegralInvertibleElements k r ∈ 𝓝 x := by
      refine (continuous_mul_left x⁻¹).continuousAt.preimage_mem_nhds ?_
      show IntegralInvertibleElements k r ∈ 𝓝 (x⁻¹ * x)
      rw [inv_mul_cancel]; exact isOpen_Wi.mem_nhds one_mem_integralInvertibleElements
    refine mem_of_superset hn fun z hz v => ?_
    have : z = x * (x⁻¹ * z) := by group
    rw [this, absDetAtPlace_mul, absDetAtPlace_eq_one_of_mem_integral hz v, mul_one]
    exact hx v

end ArtinGaloisProofs.SliceDerivativeRegularity
