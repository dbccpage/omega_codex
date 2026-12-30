import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.CauchySchwarz
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.S3

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)}

theorem heckeWord_preserves_sphericalL2 (hL2 : HeckePreservesSphericalL2) (hr : 0 < r) {u : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) :
    ∀ l : LocalElementWord k r, (∀ p ∈ l, p.1 ∉ Sg) → Z.L2 Sg (hkW l u)
  | [], _ => hu
  | q :: l, hl => hL2 k r Z hr Sg (hkW l u) q.1 q.2 (heckeWord_preserves_sphericalL2 hL2 hr hu l fun p hp => hl p (List.mem_cons_of_mem _ hp))
      (hl q (List.mem_cons_self ..))

theorem heckeWord_hecke_comm (hL2 : HeckePreservesSphericalL2) (hC : HeckeCommuteSphericalL2) (hr : 0 < r) {u : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u)
    {p : RamanujanSelberg.Pl k} (y : GL (Fin r) (p.adicCompletion k)) (hp : p ∉ Sg) :
    ∀ l : LocalElementWord k r, (∀ q ∈ l, q.1 ∉ Sg) → hkW l (RamanujanSelberg.hecke p y u) = RamanujanSelberg.hecke p y (hkW l u)
  | [], _ => rfl
  | q :: l, hl => by
      have hl' : ∀ q ∈ l, q.1 ∉ Sg := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      change RamanujanSelberg.hecke q.1 q.2 (hkW l (RamanujanSelberg.hecke p y u)) = RamanujanSelberg.hecke p y (RamanujanSelberg.hecke q.1 q.2 (hkW l u))
      rw [heckeWord_hecke_comm hL2 hC hr hu y hp l hl']
      exact hC k r Z hr Sg (hkW l u) q.1 p q.2 y (heckeWord_preserves_sphericalL2 hL2 hr hu l hl') (hl q (List.mem_cons_self ..)) hp

theorem Bq_hecke_left_eq_hecke_inv_right (hSp2 : BilinearSpectralMeasure) (hL2 : HeckePreservesSphericalL2) (hA : HeckeAdjointSphericalL2) (hC : HeckeCommuteSphericalL2) (hr : 0 < r) {F : Dat k → ℂ}
    (hF : IsBoundedMeasurable₃ F) {u u' : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') {p : RamanujanSelberg.Pl k}
    (y : GL (Fin r) (p.adicCompletion k)) (hp : p ∉ Sg) :
    SpectralSesquilinearForm₂ Z Sg F (RamanujanSelberg.hecke p y u) u' = SpectralSesquilinearForm₂ Z Sg F u (RamanujanSelberg.hecke p y⁻¹ u') := by
  have hT := hL2 k r Z hr Sg u p y hu hp
  have hT' := hL2 k r Z hr Sg u' p y⁻¹ hu' hp
  obtain ⟨⟨ν, d, h, -⟩, -⟩ := hSp2 k r Z hr Sg u _ hu hT'
  have h' : Z.IsMixedSpectralMeasure Sg (RamanujanSelberg.hecke p y u) u' ν d := by
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun l l' hll => (h.2.2.2.2 l l' hll).trans ?_⟩
    have hl : ∀ q ∈ l, q.1 ∉ Sg := fun q hq => hll q (List.mem_append_left _ hq)
    have hl' : ∀ q ∈ l', q.1 ∉ Sg := fun q hq => hll q (List.mem_append_right _ hq)
    rw [heckeWord_hecke_comm hL2 hC hr hu' y⁻¹ hp l' hl', heckeWord_hecke_comm hL2 hC hr hu y hp l hl]
    exact (hA k r Z hr Sg (hkW l u) (hkW l' u') p y (heckeWord_preserves_sphericalL2 hL2 hr hu l hl) (heckeWord_preserves_sphericalL2 hL2 hr hu' l' hl') hp).symm
  rw [spectralSesquilinearForm_eq_integral hSp2 hr hF hT hu' h', spectralSesquilinearForm_eq_integral hSp2 hr hF hu hT' h]

def IsNullVector (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (u : RamanujanSelberg.G k r → ℂ) : Prop := Z.L2 Sg u ∧ SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u u = 0

section
variable (hSp2 : BilinearSpectralMeasure) (hSpectralMeasureExists : SpectralMeasureExists) (hL2 : HeckePreservesSphericalL2) (hA : HeckeAdjointSphericalL2) (hC : HeckeCommuteSphericalL2) (hr : 0 < r)
  (hX : MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x})
include hSp2 hSpectralMeasureExists hL2 hA hC hr hX

theorem isNullVector_hecke {u : RamanujanSelberg.G k r → ℂ} (hu : IsNullVector Z Sg u) {p : RamanujanSelberg.Pl k} (y : GL (Fin r) (p.adicCompletion k))
    (hp : p ∉ Sg) : IsNullVector Z Sg (RamanujanSelberg.hecke p y u) := by
  have hT := hL2 k r Z hr Sg u p y hu.1 hp
  refine ⟨hT, ?_⟩
  rw [Bq_hecke_left_eq_hecke_inv_right hSp2 hL2 hA hC hr (BM_Fo hX) hu.1 hT y hp]
  exact Bq_Fo_eq_zero_of_self_eq_zero hSp2 hSpectralMeasureExists hr hX hu.1 (hL2 k r Z hr Sg _ p y⁻¹ hT hp) hu.2

theorem isNullVector_heckeWord {u : RamanujanSelberg.G k r → ℂ} (hu : IsNullVector Z Sg u) : ∀ l : LocalElementWord k r, (∀ p ∈ l, p.1 ∉ Sg) → IsNullVector Z Sg (hkW l u)
  | [], _ => hu
  | q :: l, hl => isNullVector_hecke hSp2 hSpectralMeasureExists hL2 hA hC hr hX
      (isNullVector_heckeWord hu l fun p hp => hl p (List.mem_cons_of_mem _ hp)) q.2 (hl q (List.mem_cons_self ..))

theorem isNullVector_add {u u' : RamanujanSelberg.G k r → ℂ} (hu : IsNullVector Z Sg u) (hu' : IsNullVector Z Sg u') : IsNullVector Z Sg (u + u') := by
  have hF := BM_Fo (r := r) hX
  have e : u + u' = (1 : ℂ) • u + u' := by rw [one_smul]
  have hL := L2_lin Z Sg 1 hu.1 hu'.1
  refine ⟨e ▸ hL, ?_⟩
  rw [e, Bq_smul_add_left hSp2 hr hF 1 hu.1 hu'.1 hL, Bq_Fo_eq_zero_of_self_eq_zero hSp2 hSpectralMeasureExists hr hX hu.1 hL hu.2,
    Bq_Fo_eq_zero_of_self_eq_zero hSp2 hSpectralMeasureExists hr hX hu'.1 hL hu'.2]
  simp

theorem isNullVector_zero : IsNullVector Z Sg (0 : RamanujanSelberg.G k r → ℂ) := by
  refine ⟨L2_zero Z Sg, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  have := norm_Bq_le hSp2 hr (BM_Fo hX) norm_complIndicator_le_one (L2_zero Z Sg) (L2_zero Z Sg)
  simpa using this

theorem isNullVector_sum {n : ℕ} (f : Fin n → RamanujanSelberg.G k r → ℂ) (hf : ∀ i, IsNullVector Z Sg (f i)) : IsNullVector Z Sg (∑ i, f i) :=
  Finset.sum_induction f (IsNullVector Z Sg) (fun a b ha hb => isNullVector_add hSp2 hSpectralMeasureExists hL2 hA hC hr hX ha hb)
    (isNullVector_zero hSp2 hSpectralMeasureExists hL2 hA hC hr hX) fun i _ => hf i

end
end ArtinGaloisProofs.SpectralSesquilinearForm
