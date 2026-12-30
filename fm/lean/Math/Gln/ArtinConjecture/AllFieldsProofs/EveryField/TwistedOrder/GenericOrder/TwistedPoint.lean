import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}

theorem spreadA_dir_hom (δ : Dir 𝒯 t) :
    (Continuous fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (δ.κ g).1)) ∧
      ∀ g g', algebraMap ℂ_[p] C.C (P.padicLogarithm (δ.κ (g * g')).1) = algebraMap ℂ_[p] C.C (P.padicLogarithm (δ.κ g).1) + algebraMap ℂ_[p] C.C (P.padicLogarithm (δ.κ g').1) :=
  ⟨(continuous_algebraMap ℂ_[p] C.C).comp (ArtinSoluble.L.Chars.continuous_padicLog_char p δ.κ), fun g g' => (congrArg (algebraMap ℂ_[p] C.C) (ArtinSoluble.L.Chars.padicLog_char_apply_mul p δ.κ g g')).trans ((algebraMap ℂ_[p] C.C).map_add _ _)⟩

theorem spreadA_pt_continuousAt {m' : Emb p u.K → ℤ} (γ' : Path 𝒯 t C m')
    (hc : Continuous fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1))
    (hd : ∀ g g', algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ (g * g')).1) = algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1) + algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g').1))
    (g : 𝒯.G) : ContinuousAt (fun x : C.C => (γ'.pt x g : C.C)) 0 := by
  have : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  have h0 := An.Runge.exp_spec hc hd (x := (0 : C.C)) (fun g => by simp [Pow.inv_p_pos p]) g
  have hev : ∀ᶠ x : C.C in 𝓝 0, ∀ g, ‖x * algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1)‖ < (p : ℝ)⁻¹ :=
    An.Runge.ev_small hc (Pow.inv_p_pos p)
  have he1 : Tendsto (fun x : C.C => (An.expChar (x • fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1)) g : C.C)) (𝓝 0) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (Tendsto.congr' (hev.mono fun x hx => ((An.Runge.exp_spec hc hd hx g).1).symm) ?_)
    exact ((continuous_id.mul continuous_const).norm.tendsto' _ _ (by simp))
  have he0 : (An.expChar ((0 : C.C) • fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1)) g : C.C) = 1 :=
    sub_eq_zero.1 (norm_eq_zero.1 (h0.1.trans (by simp)))
  simp only [ContinuousAt, Path.pt, ContinuousMonoidHom.mul_apply, Units.val_mul, he0]
  exact he1.const_mul _

theorem spreadA_pt_comp {m' : Emb p u.K → ℤ} (γ' : Path 𝒯 t C m') {G₂ : Type} [CommGroup G₂] [TopologicalSpace G₂] [IsFiniteZpModule p G₂]
    (hc : Continuous fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1))
    (hd : ∀ g g', algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ (g * g')).1) = algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1) + algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g').1))
    {x : C.C} (hx : ∀ g, ‖x * algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1)‖ < (p : ℝ)⁻¹) (Q : G₂ →ₜ* 𝒯.G) (A : Chars G₂ C.C) :
    (γ'.pt x).comp Q * A = γ'.χ.comp Q * A * An.expChar (x • fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ (Q g)).1)) := by
  have : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  have h2 : (An.expChar (x • fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ g).1))).comp Q = An.expChar (x • fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (γ'.κ (Q g)).1)) :=
    Chars.ext_val fun g => ((An.Runge.exp_spec hc hd hx (Q g)).2.2).trans
      (An.Runge.exp_spec (hc.comp Q.continuous) (fun a b => (congrArg _ (congrArg _ (congrArg Units.val (congrArg _ (map_mul Q a b))))).trans (hd _ _)) (fun g => hx (Q g)) g).2.2.symm
  rw [← h2]
  exact Chars.ext_val fun g => mul_right_comm _ _ _

theorem spreadA_site_eq {e : ℤ} {γ : Path 𝒯 t C m} {γ' : Path 𝒯 t C (m · - e)} (dir : γ'.toDir = γ.toDir)
    {a : F.G →* Rˣ} (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g))
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    {T' : F.Lev} {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (Pd : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g))
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (x : C.C) (y : (↥u.K)ˣ) :
    γ'.pt x (q r₀ (𝒯₂.S.π y)) * A (𝒯₂.S.π y) = γ.pt x (𝒯.S.π y) := by
  obtain ⟨s, rfl⟩ := Blk.recip_surjective (K := u.K) y
  have hκ : γ'.κ = γ.κ := congrArg Dir.κ dir
  have h := eq (weilToGalois s)
  rw [loc u, if_pos rfl, ← Pd.local_ s] at h
  refine Units.ext ?_
  simp only [Pd.site, Units.val_mul, hA, Torus.an, 𝒯.π₀, 𝒯.π_recip, Path.pt, ContinuousMonoidHom.mul_apply, hκ]
  linear_combination ((An.expChar (x • fun g => algebraMap ℂ_[p] C.C (P.padicLogarithm (γ.κ g).1))) (𝒯.π (weilToGalois s)) : C.C) * h

end ArtinAllFieldsProofs.RetractionTameTwist
