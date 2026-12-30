import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.FrobeniusOnCommutators
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.Evaluation
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.IntegralLogarithm
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius MonoidAlgebra PadicSections.G.LengthDerivation PadicSections.G.AugmentationDecomposition PadicSections.G.TraceCharacterCongruence PadicSections.G.FrobeniusOnCommutators
namespace PadicSections.G
theorem groupRingLogarithm_lemma_holds : PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius.G4 := by
  intro l _ O _ _ si hU _ _ G _ _ P u u' hP hs h1 hd c
  have := hU.1
  simp only [Evaluation₅.ev_eq] at hd
  have h1' : (u'.coeff.sum fun _ c => c) = 1 := by
    have h : ∀ v : MonoidAlgebra O G, (monoidAlgebraLiftUnits O (1 : G →* GL (Fin 1) (PadicAlgCl l)) v).det = algebraMap O _ (v.coeff.sum fun _ c => c) := fun v => by
      rw [← mp_eq, mp, Finsupp.sum, Finsupp.sum]
      simp only [MonoidHom.one_apply, Units.val_one, ← Finset.sum_smul]
      rw [Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, Algebra.algebraMap_eq_smul_one]
    apply UnramifiedCoefficients.inj hU
    rw [← h, ← hd, h, h1]
  obtain ⟨b, hb⟩ := cong (G := G) (integralClosure O (PadicAlgCl l)) (l : O)
    (by rw [map_natCast]; exact_mod_cast (Fact.out : l.Prime).ne_zero) den (dv hU)
  obtain ⟨e, he⟩ := uni hU P hP
  have key : ∀ j ≥ e + (e + c + b), ∃ z, u ^ l ^ j - u' ^ l ^ j - (l : O) ^ (j + 1 + c) • z ∈ CommutatorSubmodule O (MonoidAlgebra O G) := by
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = e + (e + c + k + b) := ⟨j - (e + (e + c + b)), by omega⟩
    obtain ⟨y, hy⟩ := he u (fun g hg => hs g (Finset.mem_union_left _ hg)) h1 (e + c + k + b)
    obtain ⟨y', hy'⟩ := he u' (fun g hg => hs g (Finset.mem_union_right _ hg)) h1' (e + c + k + b)
    obtain ⟨z, hz⟩ := hb (e + c + k + 1) y y' fun d τ => by
      rw [add_right_comm _ 1 b, ← hy, ← hy', map_pow, map_pow, Matrix.det_pow, Matrix.det_pow, hd]
    refine ⟨(l : O) ^ (k + 1) • z, ?_⟩
    convert Submodule.smul_mem _ ((l : O) ^ (e + c + k + b + 1)) hz using 1
    rw [hy, hy']; module
  refine ⟨e + (e + c + b), fun j hj a a' ha ha' => ?_⟩
  obtain ⟨z, hz⟩ := key j hj
  obtain ⟨w, hw⟩ := key (j + 1) (by omega)
  have h2 := ph_mem_cm (si := si) l hz
  let Φ : MonoidAlgebra O G →+ MonoidAlgebra O G := AddMonoidHom.mk' (MonoidAlgebraFrobeniusPower O si l) (groupRingFrobenius_add si l)
  have hΦ : ∀ x y, MonoidAlgebraFrobeniusPower O si l (x - y) = MonoidAlgebraFrobeniusPower O si l x - MonoidAlgebraFrobeniusPower O si l y := map_sub Φ
  rw [hΦ, hΦ, groupRingFrobenius_smul, map_pow, map_natCast] at h2
  refine ⟨(l : O) • w - MonoidAlgebraFrobeniusPower O si l z, Cm_sat (pow_ne_zero (j + 1) (IntegralLogarithm.natCast_ne_zero_of_unramified hU)) ?_⟩
  convert sub_mem (add_mem (sub_mem ha' ha) hw) h2 using 1
  module
end PadicSections.G
