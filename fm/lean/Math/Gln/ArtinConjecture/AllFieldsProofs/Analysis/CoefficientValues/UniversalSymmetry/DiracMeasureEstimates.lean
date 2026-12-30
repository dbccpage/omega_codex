import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UnitMeasures
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

theorem mu₂_mul {s : Bool} {f g : GL (Fin N) K → E.𝔸 Λ} (hf : ArtinAllFields.EF.Op.IsCont (Edge.𝕀 Λ E) f)
    (hg : ArtinAllFields.EF.Op.IsCont (Edge.𝕀 Λ E) g) (α β : Pole p (F.Idx N)) :
    mu₂ F S s (fun k => f k.1 * g k.2) α β = mu F (!s) S Λ g β * mu F s S Λ f α := by
  unfold mu₂
  have h1 : ∀ k, (fun k' => f k * g k') = f k • g := fun k => funext fun k' => by
    simp only [Pi.smul_apply, smul_eq_mul]
  simp only [h1, mu_smul hg, Pi.smul_apply]
  have h2 : (fun k => f k • mu F (!s) S Λ g β) = mu F (!s) S Λ g β • f := funext fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h2, mu_smul hf, Pi.smul_apply, smul_eq_mul]

theorem mu₂_coef [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}
    {s : Bool} {φ : GL (Fin N) K → Iwasawa Λ G} (hφ : P.IsCoef φ) (h : ℕ) (α β : Pole p (F.Idx N)) :
    mu₂ F S s (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ fun k => φ k.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) k.2) α β =
      mu F (!s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) β *
        mu F s S Λ (algebraMap _ _ ∘ φ) α := by
  have e : (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ fun k : GL (Fin N) K × GL (Fin N) K =>
      φ k.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) k.2) =
      fun k => (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ φ) k.1 *
        (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) k.2 :=
    funext fun k => by simp only [Function.comp_apply, map_mul]
  rw [e]
  exact mu₂_mul (ArtinAllFieldsProofs.AnalyticCoefficientValues.coef_isCont hφ) (ArtinAllFieldsProofs.AnalyticCoefficientValues.near_isCont h) α β

theorem ev_bdd {A : Type} [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [CompleteSpace A] [IsUltrametricDist A]
    {ι : Λ →+* A} (hι : IsPoint ι) : ∃ M : ℝ, ∀ (x : Iwasawa Λ G) (χ : Chars G ℂ_[p]), ‖ev ι x χ‖ ≤ M := by
  obtain ⟨M, hM⟩ := hι.bdd
  exact ⟨M, fun x χ => norm_ev_le hM x χ⟩

theorem tendsto_prod_ev {A : Type} [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [CompleteSpace A] [IsUltrametricDist A]
    {ι : Λ →+* A} (hι : IsPoint ι) {X Y : Type} {χ : Chars G ℂ_[p]} {d : ℕ → (X →₀ ℂ_[p])} {e : ℕ → (Y →₀ ℂ_[p])}
    {Ω : X → Iwasawa Λ G} {ψ : Y → Iwasawa Λ G} {L₁ L₂ : A}
    (hd : Tendsto (fun n => (d n).sum fun k z => z • ev ι (Ω k) χ) atTop (𝓝 L₁))
    (he : Tendsto (fun n => (e n).sum fun x z => z • ev ι (ψ x) χ) atTop (𝓝 L₂)) :
    Tendsto (fun n => ∑ q ∈ (d n).support ×ˢ (e n).support, (d n q.1 * e n q.2) • ev ι (Ω q.1 * ψ q.2) χ) atTop
      (𝓝 (L₁ * L₂)) := by
  refine (hd.mul he).congr fun n => ?_
  have hm : ∀ q : X × Y, ev ι (Ω q.1 * ψ q.2) χ = ev ι (Ω q.1) χ * ev ι (ψ q.2) χ := fun q => hι.ev_mul _ _ _
  simp only [hm]
  exact (sum_prod_smul (d n).support (e n).support (fun k => d n k) (fun x => e n x) (fun k => ev ι (Ω k) χ)
    (fun x => ev ι (ψ x) χ)).symm

theorem ev_dvd_le {A : Type} [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [CompleteSpace A] [IsUltrametricDist A]
    {ι : Λ →+* A} (hι : IsPoint ι) (χ : Chars G ℂ_[p]) {M : ℝ} (hM : ∀ x : Iwasawa Λ G, ‖ev ι x χ‖ ≤ M) {e : ℕ}
    {z : Iwasawa Λ G} (hz : (p : Iwasawa Λ G) ^ e ∣ z) : ‖ev ι z χ‖ ≤ (p : ℝ)⁻¹ ^ e * ‖(1 : A)‖ * M := by
  obtain ⟨r, rfl⟩ := hz
  have h1 : ev ι ((p : Iwasawa Λ G) ^ e) χ = algebraMap ℂ_[p] A ((p : ℂ_[p]) ^ e) := by
    rw [← hι.evHom_apply, map_pow, map_pow, map_natCast, map_natCast]
  rw [hι.ev_mul, h1]
  calc ‖algebraMap ℂ_[p] A ((p : ℂ_[p]) ^ e) * ev ι r χ‖
      ≤ ‖algebraMap ℂ_[p] A ((p : ℂ_[p]) ^ e)‖ * ‖ev ι r χ‖ := norm_mul_le _ _
    _ ≤ ((p : ℝ)⁻¹ ^ e * ‖(1 : A)‖) * M := by
      refine mul_le_mul ?_ (hM r) (norm_nonneg _) (by positivity)
      rw [norm_algebraMap, norm_pow, Std.np]

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
