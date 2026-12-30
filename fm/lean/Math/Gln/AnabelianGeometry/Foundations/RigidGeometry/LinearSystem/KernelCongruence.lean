import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.DiscRestriction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.EvaluationConstants
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.UnitSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.SpanningRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LevelBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Injectivity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.OverSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientRows
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Cm5
theorem systemKernel_congr {R1 R2 L : Type} [CommRing R1] [CommRing R2] [Field L] (φ1 : R1 →+* L) (φ2 : R2 →+* L) {I : Type} [Fintype I]
    (E1 : Set (I → R1)) (E2 : Set (I → R2)) (h : (fun e => φ1 ∘ e) '' E1 = (fun e => φ2 ∘ e) '' E2) : SystemKernel₂ φ1 E1 = SystemKernel₂ φ2 E2 := by
  ext y
  simp only [SystemKernel₂, Set.mem_setOf_eq]
  constructor
  · intro hy e he
    obtain ⟨e', he', hee⟩ : (fun p => φ2 (e p)) ∈ (fun e => φ1 ∘ e) '' E1 := by rw [h]; exact ⟨e, he, rfl⟩
    have := hy e' he'
    have h2 : ∀ p, φ1 (e' p) = φ2 (e p) := fun p => congrFun hee p
    simpa [h2] using this
  · intro hy e he
    obtain ⟨e', he', hee⟩ : (fun p => φ1 (e p)) ∈ (fun e => φ2 ∘ e) '' E2 := by rw [← h]; exact ⟨e, he, rfl⟩
    have := hy e' he'
    have h2 : ∀ p, φ2 (e' p) = φ1 (e p) := fun p => congrFun hee p
    simpa [h2] using this

theorem kernelTransporter_congr {R1 R2 L : Type} [CommRing R1] [CommRing R2] [Field L] (φ1 : R1 →+* L) (φ2 : R2 →+* L)
    {IA IN IN' IA' IC : Type} [Fintype IA] [Fintype IN] [Fintype IN'] [Fintype IA']
    (Em : Set (IA → R1)) (Em2 : Set (IA → R2)) (E' : Set (IN' → R1)) (E'2 : Set (IN' → R2))
    (μ : IA → IN' → IC → R1) (μ2 : IA → IN' → IC → R2) (μ' : IN → IA' → IC → R1) (μ2' : IN → IA' → IC → R2)
    (hEm : (fun e => φ1 ∘ e) '' Em = (fun e => φ2 ∘ e) '' Em2) (hE' : (fun e => φ1 ∘ e) '' E' = (fun e => φ2 ∘ e) '' E'2)
    (hμ : ∀ a b c, φ1 (μ a b c) = φ2 (μ2 a b c)) (hμ' : ∀ a b c, φ1 (μ' a b c) = φ2 (μ2' a b c)) (s : IN → L) :
    KernelTransporter φ1 Em E' μ μ' s = KernelTransporter φ2 Em2 E'2 μ2 μ2' s := by
  unfold KernelTransporter
  rw [systemKernel_congr φ1 φ2 Em Em2 hEm, systemKernel_congr φ1 φ2 E' E'2 hE']
  simp only [hμ, hμ']

variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r}
theorem image_systemOverSubring_inclusion {L : Type} [Field L] {I : Type} (U V : Subring S.K) (hUV : U ≤ V) (φ : V →+* L) (E : Set (I → S.K))
    (hE : ∀ e ∈ E, ∀ p, e p ∈ U) :
    (fun e => (φ.comp (Subring.inclusion hUV)) ∘ e) '' SystemOverSubring U E = (fun e => φ ∘ e) '' SystemOverSubring V E := by
  ext y
  simp only [Set.mem_image, SystemOverSubring, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨fun p => Subring.inclusion hUV (e p), he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨fun p => ⟨(e p : S.K), hE _ he p⟩, he, rfl⟩
end Cm5
end PadicSections.G.LocalCurveModels.Q
