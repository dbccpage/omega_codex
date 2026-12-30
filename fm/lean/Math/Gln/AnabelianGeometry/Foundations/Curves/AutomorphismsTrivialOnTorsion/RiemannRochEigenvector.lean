import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.FixedEffectiveDivisor

noncomputable section

namespace PadicSections.G

open B V

theorem push_nonneg_of_nonneg {K F : Type} [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F)
    {X : HDiv K F} (hX : 0 ≤ X) : 0 ≤ HDiv.push s X := by
  intro W
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply]; exact hX V

theorem mul_aut_mem_riemannRochSpace {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (hF : IsFunField K F) (s : ConstantPreservingAut₃ K F) {A : HDiv K F} {u : F}
    (huD : IsDivOf K F u (HDiv.push s A - A)) {f : F} (hf : f ∈ LSp A) :
    u * s.σ f ∈ LSp A := by
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := CBaseT_base K F hF
  by_cases h0 : f = 0
  · rw [h0, map_zero, mul_zero]; exact (LSp A).zero_mem
  obtain ⟨P, hP⟩ := hdiv f h0
  have h1 := push_nonneg_of_nonneg s (le_of_InL hu hP (inL_of_mem_LSp₂ hf))
  have h2 := isDivOf_mul₅ huD (isDivOf_push₆ s hP)
  refine mem_of_InL (InL_of_le h2 ?_)
  have e : HDiv.push s A - A + HDiv.push s P + A = HDiv.push s (P + A) := by
    rw [map_add]; abel
  rw [e]; exact h1

def riemannRochTwistedAction {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (hF : IsFunField K F) (s : ConstantPreservingAut₃ K F) (hs : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c)
    {A : HDiv K F} {u : F} (huD : IsDivOf K F u (HDiv.push s A - A)) :
    LSp A →ₗ[K] LSp A where
  toFun f := ⟨u * s.σ f, mul_aut_mem_riemannRochSpace hF s huD f.2⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, mul_add]
  map_smul' c f := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, Algebra.smul_def, map_mul, hs, RingHom.id_apply]
    ring

theorem exists_effective_linEquiv_push_eq {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (hF : IsFunField K F) (s : ConstantPreservingAut₃ K F) (hs : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c)
    {A : HDiv K F} (hA : HDiv.push s A - A ∈ Prin K F) (hfin : FiniteDimensional K (LSp A))
    (hpos : 0 < Module.finrank K (LSp A)) :
    ∃ E : HDiv K F, 0 ≤ E ∧ E - A ∈ Prin K F ∧ HDiv.push s E = E := by
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := CBaseT_base K F hF
  obtain ⟨u, hu0, huD⟩ := hA
  have : Nontrivial (LSp A) := Module.nontrivial_of_finrank_pos hpos
  set φ := riemannRochTwistedAction hF s hs huD
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv1 : φ v = μ • v := hv.apply_eq_smul
  have hv0 : (v : F) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have he : u * s.σ (v : F) = algebraMap K F μ * (v : F) := by
    have := congrArg Subtype.val hv1
    simpa [φ, riemannRochTwistedAction, Algebra.smul_def] using this
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at he
    exact mul_ne_zero hu0 (by simpa using hv0) he
  obtain ⟨P, hP⟩ := hdiv _ hv0
  have hle := le_of_InL hu hP (inL_of_mem_LSp₂ v.2)
  refine ⟨P + A, hle, ⟨v, hv0, by simpa using hP⟩, ?_⟩
  have h1 := isDivOf_mul₅ huD (isDivOf_push₆ s hP)
  have h2 : IsDivOf K F (algebraMap K F μ * (v : F)) P := fun V t ht => by
    rw [map_mul, place_valuation_const_eq_one₆ V hμ0, one_mul, hP V t ht]
  rw [he] at h1
  have h3 := CPDesc_div_unique hu h1 h2
  rw [map_add, show HDiv.push s P + HDiv.push s A = (HDiv.push s A - A + HDiv.push s P) + A by abel,
    h3]

end PadicSections.G
