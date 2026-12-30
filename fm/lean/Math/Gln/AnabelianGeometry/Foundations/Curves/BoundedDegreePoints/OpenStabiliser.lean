import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.DivisorReduction02
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.PrincipalDivisorDegree
noncomputable section
open Classical
namespace PadicSections.G.LtL_XTo_A
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem div_push (s : ConstantPreservingAut₃ Ω F) {f : F} {E : HDiv Ω F} (h : IsDivOf Ω F f E) :
    IsDivOf Ω F (s.σ f) (HDiv.push s E) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀, RingEquiv.symm_apply_apply]
  exact h V _ (IsUnif.of_push s V ht)

theorem push_single (s : ConstantPreservingAut₃ Ω F) (Q : HPlace Ω F) (n : ℤ) :
    HDiv.push s (Finsupp.single Q n) = Finsupp.single (HPlace.push s Q) n := by
  unfold HDiv.push
  simp [Finsupp.mapDomain_single]

theorem push_nonneg (s : ConstantPreservingAut₃ Ω F) {E : HDiv Ω F} (h : 0 ≤ E) : 0 ≤ HDiv.push s E := by
  intro W
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply]; exact h V

theorem deg_single1 (hd : ∀ V : HPlace Ω F, V.deg = 1) (Q : HPlace Ω F) (n : ℤ) :
    HDiv.deg (Finsupp.single Q n : HDiv Ω F) = n := by
  rw [divisor_deg_single₃, hd Q]; simp

theorem fix_pt [IsAlgClosed Ω] (hF : IsFunField Ω F) {l : ℕ} [Fact l.Prime] (τ : Au l → ConstantPreservingAut₃ Ω F)
    (hsmo : ∀ z : F, HoldsOnOpenSubgroup₂ fun σ => (τ σ).σ z = z) (Q : HPlace Ω F) :
    ∃ k1 : FinitePadicSubfield l, ∀ σ, IsIsometryFixingField k1 σ → HPlace.push (τ σ) Q = Q := by
  obtain ⟨-, -, -, -, -, hd, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨g0, -, hsec⟩ := riemannRoch_exists_section_basePointFree hF
  set D : HDiv Ω F := Finsupp.single Q ((2 * g0 + 1 : ℕ) : ℤ)
  have hD : 2 * (g0 : ℤ) ≤ D.deg := by rw [deg_single1 hd]; push_cast; omega
  obtain ⟨f, E, hfE, hnn, hQ0⟩ := hsec D hD Q
  obtain ⟨k1, hk1⟩ := hsmo f
  refine ⟨k1, fun σ hσ => ?_⟩
  have h1 := div_push (τ σ) hfE.2
  rw [hk1 σ hσ] at h1
  have hE : HDiv.push (τ σ) E = E := (PadicSections.G.LocalCurveModels.DivisorConstantReduction.div_uniq hF hfE.2 h1).symm
  have hEQ : E Q < 0 := by
    have : E Q + D Q = 0 := by simpa using hQ0
    simp only [D, Finsupp.single_eq_same] at this
    omega
  by_contra hne
  have h2 : E (HPlace.push (τ σ) Q) = E Q := by
    conv_lhs => rw [← hE]
    exact HDiv.push_apply _ _ _
  have h3 := hnn (HPlace.push (τ σ) Q)
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, D,
    Finsupp.single_eq_of_ne hne, add_zero] at h3
  omega


section K
variable {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ]

def sup (k k' : FinitePadicSubfield l) : FinitePadicSubfield l := ⟨k.1 ⊔ k'.1, by have := k.2; have := k'.2; infer_instance⟩

theorem le_sup_l (k k' : FinitePadicSubfield l) : k.1 ≤ (sup k k').1 := le_sup_left
theorem le_sup_r (k k' : FinitePadicSubfield l) : k'.1 ≤ (sup k k').1 := le_sup_right

theorem fixingGroup_antitone {k k' : FinitePadicSubfield l} (hk : k.1 ≤ k'.1) {σ : Au l} (h : IsIsometryFixingField k' σ) : IsIsometryFixingField k σ :=
  ⟨h.1, fun a ha => h.2 a (hk ha)⟩

theorem ac_mono (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (h : Ac b.j k τ) (k' : FinitePadicSubfield l) (hk : k.1 ≤ k'.1) :
    Ac b.j k' τ := by
  refine ⟨⟨h.ff.1, h.ff.2.1, fun c hc => ?_⟩, fun σ σ' h1 h2 => h.mul σ σ' (fixingGroup_antitone hk h1) (fixingGroup_antitone hk h2),
    fun σ h1 c => h.cst σ (fixingGroup_antitone hk h1) c, h.smooth₅⟩
  have : FiniteDimensional ℚ_[l] k'.1 := k'.2
  have h2 : IsAlgebraic ℚ_[l] (⟨c, hc⟩ : k'.1) := Algebra.IsAlgebraic.isAlgebraic _
  exact (b.ok.2.2.2 c).2 (IntermediateField.isAlgebraic_iff.1 h2)

end K

end PadicSections.G.LtL_XTo_A
