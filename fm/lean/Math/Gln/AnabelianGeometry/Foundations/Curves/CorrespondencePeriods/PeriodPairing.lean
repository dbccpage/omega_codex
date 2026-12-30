import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.Invariance
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PicardSystems
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
def PeriodPairingDetectsGapPart : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (s : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (V : Submodule ℚ_[l] S.Z)
    (g n : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S) (J : Fin n → CoverHom E S) (J' : Fin n → E.toSv.Z →ₗ[ℚ_[l]] S'.Z), M.ActsWithinComponentClasses k τ → OnK s 1 → s.σ M.t = M.t →
  (∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s.σ = s.σ * (τ σ).σ) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) → V = Submodule.span ℚ_[l] {x | ∃ z, S.at z 0 = 0 ∧ x = s' z - z} →
  FiniteDimensional ℚ_[l] V → Module.finrank ℚ_[l] V = 2 * g → (∀ σ, IsIsometryFixingField k σ → (∀ z, (gV σ z).1 = S.V.g σ z) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ g) →
  (∀ i, (∃ T : Tm E S E.toSv, T.ComputesComposite (j i) LinearMap.id) ∧ ∀ σ, IsIsometryFixingField k σ → j i ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j i) → (LinearIndependent ℚ_[l] fun i => j i ∘ₗ V.subtype) →
  (∀ i, ∃ T : Tm E S S', T.ComputesComposite (J i) (J' i)) → (∀ z ∈ V, S'.V.L (S'.at (∑ i, J' i (J i z)) 0) = 0) →
  ∀ (ζ : S.K ≃+* S.K) (s'' : Module.End ℚ_[l] S.Z), AutomorphismActsOnCover S ζ s'' → (∀ x, X.ex (s.σ x) = ζ (X.ex x)) → (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s'' z)) →
  (∀ (T : Tm E S S') (W : DoubleSeries S S') (α w : W.K) (K : CoverHom E S) (K' : E.toSv.Z →ₗ[ℚ_[l]] S'.Z), T.ComparesIdealsNearOne W α w → T.ComputesComposite K K' →
    ∃ (T' : Tm E S S') (α' w' : W.K), T'.ComparesIdealsNearOne W α' w' ∧ T'.ComputesComposite (K ∘ₗ s'') K' ∧ ∀ γ, W.la w' γ = ζ.symm (W.la w γ)) →
  ∀ ω : S.Z → S.K, CoverSeriesMapCondition S ω → (∀ z z', S.at z 0 = 0 → S.at z' 0 = 0 → ω (z + z') = ω z + ω z' ∧
    (∀ c : ℚ_[l], ‖c‖ ≤ 1 → ω (c • z) = S.C.c (algebraMap _ _ c) * ω z) ∧ ∀ x, S.C.re (x * ω z) = S.C.re (S.C.h x * ω z)) →
  ∀ x : S.K, (∀ u, S.at u 0 = 0 → S.C.re (S.C.h (ζ.symm x - x) * ω u) = 0) → S.C.h (ζ.symm x - x) = 0

theorem bundledCover_levelComponent_sub {r : ℕ} {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) (a c : S.Z) (m : ℕ) : S.at (a - c) m = S.at a m - S.at c m := rfl

theorem bundledCover_residue_add {r : ℕ} {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) (x y : S.K) : S.C.re (x + y) = S.C.re x + S.C.re y := by
  simp [Lr.re, map_add, Finset.sum_add_distrib]

theorem bundledCover_residue_sub {r : ℕ} {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) (x y : S.K) : S.C.re (x - y) = S.C.re x - S.C.re y := by
  simp [Lr.re, map_sub, Finset.sum_sub_distrib]

theorem bundledCover_residue_sum {r : ℕ} {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) {n : ℕ} (x : Fin n → S.K) : S.C.re (∑ i, x i) = ∑ i, S.C.re (x i) := by
  simp only [Lr.re, map_sum, Finset.sum_apply]
  rw [Finset.sum_comm]

theorem levelComponent_zero_of_push_compatible {r : ℕ} {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r} {b : ConstantFieldWithResidueMap l Ω κ} {F : Type} [Field F] [Algebra Ω F] {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
    (hD2 : D2) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (t : Module.End ℚ_[l] S.Z) (ht : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (t z))
    (u : S.Z) (hu : S.at u 0 = 0) : S.at (t u) 0 = 0 := by
  obtain ⟨y, hy⟩ := exists_picardSystem_of_levelComponent_zero hD2 X u hu
  obtain ⟨h0, e0⟩ := hy 0
  have hy0 : y 0 = 0 := by
    have : X.io ⟨y 0, h0⟩ = X.io 0 := by rw [← e0, hu, map_zero]
    have := congrArg Subtype.val (X.cls.1 this); simpa using this
  obtain ⟨h1, e1⟩ := ht y u hy 0
  rw [e1]
  have : (⟨(Pic.push s ∘ y) 0, h1⟩ : M.SameDiscClasses) = 0 := by apply Subtype.ext; simp [hy0]
  rw [this, map_zero]

theorem LtL_OPl_C_of (hO3 : O3) (hO4 : O4) (hD2 : D2) (hP : PeriodPairingDetectsGapPart) : TermSumInvariance := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    ζ s'' hZ hex hIn hcl W T α w hA hI γ
  obtain ⟨ω, hOm, hω⟩ := hO3 l f r r' k ρ R Ω κ P b a ε E S S'
  have key := hP l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    ζ s'' hZ hex hIn hcl ω hOm hω (∑ i, W.la (w i) γ)
  rw [← map_sum, ← sub_eq_zero, ← map_sub]
  apply key
  intro u hu
  have hsu : S.at (s'' u) 0 = 0 := levelComponent_zero_of_push_compatible hD2 X s s'' hIn u hu
  have hv : S.at (s'' u - u) 0 = 0 := by rw [bundledCover_levelComponent_sub, hsu, hu, sub_zero]
  rw [← (hω u u hu hu).2.2 (ζ.symm (∑ i, W.la (w i) γ) - ∑ i, W.la (w i) γ)]
  obtain ⟨v, hvdef⟩ : ∃ v, v = s'' u - u := ⟨_, rfl⟩
  have hv' : S.at v 0 = 0 := by rw [hvdef]; exact hv
  have hvV : v ∈ V := by
    obtain ⟨y, hy⟩ := exists_picardSystem_of_levelComponent_zero hD2 X u hu
    have hs : s'' u = s' u := picardSystem_image_unique X (hIn y u hy) (h5 y u hy)
    rw [h6]; exact Submodule.subset_span ⟨u, hu, by rw [hvdef, hs]⟩
  have per : ∀ i, S.C.re (ζ.symm (W.la (w i) γ) * ω u) - S.C.re (W.la (w i) γ * ω u) =
      po (S'.C.co (S'.V.L (S'.at (J' i (J i v)) 0))) γ := by
    intro i
    obtain ⟨T1, α1, w1, hA1, hI1, hl1⟩ := hcl (T i) W (α i) (w i) (J i) (J' i) (hA i) (hI i)
    have e1 : po (S'.C.co (S'.V.L (S'.at (J' i ((J i ∘ₗ s'') u)) 0))) γ = S.C.re (W.la w1 γ * ω u) :=
      hO4 l f r r' k ρ R Ω κ P b a ε E S S' T1 W α1 w1 ω (J i ∘ₗ s'') (J' i) hA1 hOm hI1 u γ hu
    have e2 := hO4 l f r r' k ρ R Ω κ P b a ε E S S' (T i) W (α i) (w i) ω (J i) (J' i) (hA i) hOm (hI i) (s'' u) γ hsu
    have e4 := hO4 l f r r' k ρ R Ω κ P b a ε E S S' (T i) W (α i) (w i) ω (J i) (J' i) (hA i) hOm (hI i) v γ hv'
    have q : S.C.re (ζ.symm (W.la (w i) γ) * ω u) = S.C.re (W.la (w i) γ * ω (s'' u)) := by
      rw [← hl1 γ, ← e1]; exact e2
    have hsplit : ω (s'' u) = ω v + ω u := by
      have := (hω v u hv' hu).1; rw [hvdef, sub_add_cancel] at this; rw [hvdef]; exact this
    rw [q, hsplit, mul_add, bundledCover_residue_add, e4]; abel
  rw [sub_mul, bundledCover_residue_sub, map_sum, Finset.sum_mul, Finset.sum_mul, bundledCover_residue_sum, bundledCover_residue_sum,
    ← Finset.sum_sub_distrib]
  simp only [per]
  have hθ : ∀ x, P.θ (S'.V.lg γ x) = po (S'.C.co (S'.V.L (S'.at x 0))) γ := fun x => ((S'.V.pe γ).2 x).2.1
  simp only [← hθ, ← map_sum]
  rw [hθ, h13 v hvV]
  simp [po]

end PadicSections.G.LocalCurveModels
