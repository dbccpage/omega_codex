import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.StandardFactor
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k]

theorem sum_componentAbovePlace (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (T : Finset (places k).V) (y : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) :
    (∑ v ∈ T, componentAbovePlace v y).2 w = if chosenPlaceBelow₂ hC g w ∈ T then y.2 w else 0 := by
  have : (∑ v ∈ T, componentAbovePlace v y).2 w = ∑ v ∈ T, (componentAbovePlace v y).2 w := map_sum (evHom w) _ _
  rw [this]
  simp only [componentAbovePlace_at]
  have hiff : ∀ v : (places k).V, (w = v.1 ∨ w = conjOf v.1) ↔ chosenPlaceBelow₂ hC g w = v := fun v =>
    ⟨fun h => above_uniq hC g _ _ w (eq_chOf_or_eq_conjOf_chOf hC g w) h, fun h => h ▸ eq_chOf_or_eq_conjOf_chOf hC g w⟩
  simp only [hiff]
  rw [Finset.sum_ite_eq]

theorem sum_componentAbovePlace_fst (T : Finset (places k).V) (y : RamanujanSelberg.Ad k) : (∑ v ∈ T, componentAbovePlace v y : RamanujanSelberg.Ad k).1 = 0 := by
  have : (∑ v ∈ T, componentAbovePlace v y : RamanujanSelberg.Ad k).1 = ∑ v ∈ T, (componentAbovePlace v y).1 := map_sum fstHom _ _
  rw [this]; exact Finset.sum_eq_zero fun v _ => componentAbovePlace_fst v y

theorem superdiagonalEntrySum_add {N : ℕ} {A : Type*} [AddCommMonoid A] (x y : QL.Tri N → A) :
    superdiagonalEntrySum (fun a => x a + y a) = superdiagonalEntrySum x + superdiagonalEntrySum y := by
  unfold superdiagonalEntrySum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem superdiagonalEntrySum_sum {N : ℕ} {A ι : Type*} [AddCommMonoid A] (T : Finset ι) (x : ι → QL.Tri N → A) :
    superdiagonalEntrySum (fun a => ∑ v ∈ T, x v a) = ∑ v ∈ T, superdiagonalEntrySum (x v) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact superdiagonalEntrySum_zero'
  | insert v T hv ih =>
    simp only [Finset.sum_insert hv]
    rw [superdiagonalEntrySum_add, ih]

def rho (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (ew w).toRingHom.comp ((Pi.evalRingHom (fun w : InfinitePlace k => w.Completion) w).comp
    (RingHom.fst (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)))

theorem c_fst (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (y : RamanujanSelberg.Ad k) : (g.c y).1 = (g.c (adeleOfInfinite y.1)).1 := by
  have h := inf_zero hC g (y - adeleOfInfinite y.1) (by rw [fst_sub']; exact sub_self _)
  rw [map_sub, fst_sub'] at h
  exact sub_eq_zero.mp h

theorem archimedeanComponent_act_one_unipotent (g : GlobalChoices k) {N : ℕ} (w : InfinitePlace k) (x : QL.Tri N → RamanujanSelberg.Ad k) :
    cI w (g.act 1 (ux x)) = NeumannSeriesInverse (fun i j h => rho w (x ⟨(i, j), h⟩)) * UnitriangularOfEntries₂ (fun i j h => rho w (g.c (x ⟨(i, j), h⟩))) := by
  have h1 : cI w (g.act 1 (ux x)) = (rho w).mapMatrix (g.act 1 (ux x)).val := rfl
  rw [h1]
  unfold GlobalChoices.act
  rw [mul_one, Units.val_mul, map_mul, Matrix.coe_units_inv, val_unipotentOfEntries, inv_unitriangularOfEntries_eq_neumannSeriesInverse, conj_unipotentOfEntries]
  show (NeumannSeriesInverse _).map (rho w) * (UnitriangularOfEntries₂ _).map (rho w) = _
  rw [NS_map_ringHom, map_unitriangularOfEntries]

theorem archimedeanComponent_act_one_congr (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N : ℕ} (w : InfinitePlace k) (x x' : QL.Tri N → RamanujanSelberg.Ad k)
    (h : ∀ a, (x a).1 = (x' a).1) : cI w (g.act 1 (ux x)) = cI w (g.act 1 (ux x')) := by
  rw [archimedeanComponent_act_one_unipotent, archimedeanComponent_act_one_unipotent]
  have e1 : ∀ a, rho w (x a) = rho w (x' a) := fun a => by
    show ew w ((x a).1 w) = ew w ((x' a).1 w); rw [h a]
  have e2 : ∀ a, rho w (g.c (x a)) = rho w (g.c (x' a)) := fun a => by
    show ew w ((g.c (x a)).1 w) = ew w ((g.c (x' a)).1 w); rw [c_fst hC g, c_fst hC g (x' a), h a]
  simp only [e1, e2]

end ArtinGaloisProofs.LocalOrbitalIntegrals
