import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaCharacteristic.CharacteristicCases
import Gln.AnabelianGeometry.Foundations.Curves.ThetaCharacteristic.SemilinearDimension

noncomputable section
open Classical

namespace PadicSections.G
open B K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem riemannRoch_weilDifferential (hb : FunctionFieldBasicFacts k F) {g : ℕ} (hg : IsGenus k F g)
    {ω : Module.Dual k (RepartitionSpace k F)} {W : HDiv k F} (hω : ω ≠ 0) (hW : ∀ D, ω ∈ WeilDifferentialsOfDivisor D ↔ D ≤ W) :
    (∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (W - D)) = HDiv.deg D + 1 - g) ∧
      HDiv.deg W = 2 * (g : ℤ) - 2 := by
  have hK : ∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (W - D)) = HDiv.deg D + 1 - g := by
    intro D
    obtain ⟨hfin, hdim⟩ := weilDifferentialDimension_holds k F hb g hg D
    rw [← weilDifferentialSerreDuality_holds k F hb g hg ω W hω hW D hfin]
    omega
  refine ⟨hK, ?_⟩
  have h0 := hK 0
  have h1 := hK W
  rw [sub_zero] at h0
  rw [sub_self] at h1
  have hd0 : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]
  rw [hd0] at h0
  linarith

theorem exists_smul_weilDifferential_sq_eq_zero [IsAlgClosed k] [CharP k 2] [PerfectRing k 2] (hF : IsFunField k F) (hb : FunctionFieldBasicFacts k F)
    {g : ℕ} (hg : IsGenus k F g) {ω₀ : Module.Dual k (RepartitionSpace k F)} {W : HDiv k F}
    (hW : ω₀ ∈ WeilDifferentialsOfDivisor W) (hWd : HDiv.deg W = 2 * (g : ℤ) - 2) (v₀ : HPlace k F) :
    ∃ f : F, f ≠ 0 ∧ ∀ a : RepartitionSpace k F, RepartitionDualSmul f ω₀ (RepartitionSquare hb a) = 0 := by
  set P : HDiv k F := Finsupp.single v₀ 1 with hP
  have hPd : HDiv.deg P = 1 := by rw [hP, RiemannRochInterpolation.deg_single, hb.2.2.2.2 v₀]; simp
  set B0 : HDiv k F := W + 2 • P with hB0
  have hB0d : HDiv.deg B0 = 2 * (g : ℤ) := by
    rw [hB0, RiemannRochInterpolation.deg_add, two_nsmul, RiemannRochInterpolation.deg_add, hPd, hWd]; ring
  have : FiniteDimensional k (LSp B0) := (hg.1 B0).1
  have hL : (Module.finrank k (LSp B0) : ℤ) = g + 1 := by
    rw [RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (by rw [hB0d]; linarith), hB0d]; ring
  obtain ⟨hfinO, hdimO⟩ := weilDifferentialDimension_holds k F hb g hg (-P)
  have hl0 : Module.finrank k (LSp (-P)) = 0 :=
    RiemannRochInterpolation.finrank_zero hF (by rw [RiemannRochInterpolation.deg_neg, hPd]; norm_num)
  rw [hl0, RiemannRochInterpolation.deg_neg, hPd] at hdimO
  push_cast at hdimO
  have hmem : ∀ f ∈ LSp B0, CartierDualFunctional hb (RepartitionDualSmul f ω₀) ∈ WeilDifferentialsOfDivisor (-P) := by
    intro f hf
    have h4 := weilDifferential_smul_mem k F W B0 f ω₀ hf hW
    have he : W - B0 = 2 • (-P) := by rw [hB0, smul_neg]; abel
    rw [he] at h4
    intro a ha
    rw [cartierDualFunctional_apply]
    have : RepartitionDualSmul f ω₀ (RepartitionSquare hb a) = 0 := by
      apply h4
      rcases ha with ha | ⟨f', hf'⟩
      · exact Or.inl (repartition_sq_mem_two_smul ha)
      · exact Or.inr ⟨f' ^ 2, by rw [repartitionSquare_coe, hf']; rfl⟩
    rw [this, map_zero]
  let φ : LSp B0 →+ WeilDifferentialsOfDivisor (-P) :=
    { toFun := fun f => ⟨CartierDualFunctional hb (RepartitionDualSmul (f : F) ω₀), hmem f f.2⟩
      map_zero' := by
        apply Subtype.ext
        ext a
        simp [cartierDualFunctional_apply, repartitionDualSmul_zero_left]
      map_add' := fun f f' => by
        apply Subtype.ext
        show CartierDualFunctional hb (RepartitionDualSmul ((f : F) + f') ω₀) =
          CartierDualFunctional hb (RepartitionDualSmul (f : F) ω₀) + CartierDualFunctional hb (RepartitionDualSmul (f' : F) ω₀)
        rw [repartitionDualSmul_add_left, cartierDualFunctional_add] }
  have hs : ∀ (c : k) (f : LSp B0), φ (c ^ 2 • f) = c • φ f := by
    intro c f
    apply Subtype.ext
    show CartierDualFunctional hb (RepartitionDualSmul ((c ^ 2) • (f : F)) ω₀) = c • CartierDualFunctional hb (RepartitionDualSmul (f : F) ω₀)
    obtain ⟨-, hmul, -, -, -, -, -⟩ :=
      functional_action_module k F (algebraMap k F (c ^ 2)) (f : F) c ω₀ ω₀
    obtain ⟨-, -, -, -, halg, -, -⟩ :=
      functional_action_module k F 1 1 (c ^ 2) (RepartitionDualSmul (f : F) ω₀) ω₀
    rw [Algebra.smul_def, hmul, halg, cartierDualFunctional_smul]
  by_contra hno
  push Not at hno
  have hi : ∀ v, φ v = 0 → v = 0 := by
    intro v hv
    by_contra hv0
    have hv0' : (v : F) ≠ 0 := fun h => hv0 (Subtype.ext h)
    obtain ⟨a, ha⟩ := hno v hv0'
    apply ha
    have h := congrArg (fun x : WeilDifferentialsOfDivisor (-P) => (x : Module.Dual k (RepartitionSpace k F)) a) hv
    have h' : PerfectSqrtCharTwo (RepartitionDualSmul (v : F) ω₀ (RepartitionSquare hb a)) = 0 := by
      simpa [φ, cartierDualFunctional_apply] using h
    exact (map_eq_zero_iff _ PerfectSqrtCharTwo.injective).1 h'
  have hle := finrank_le_of_semilinear_ker_eq_zero φ hs hi
  have : (Module.finrank k (LSp B0) : ℤ) ≤ Module.finrank k (WeilDifferentialsOfDivisor (-P)) := by exact_mod_cast hle
  linarith

end PadicSections.G
