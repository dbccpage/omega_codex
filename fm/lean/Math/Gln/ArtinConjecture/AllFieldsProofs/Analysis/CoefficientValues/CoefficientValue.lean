import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.Symmetry
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.CoefficientOverconvergence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem coef_value (h : IsScal C F S P.s b ι l c (P.hiIn Λ)) (hι : IsPointWithWeightVariable K ι) (hb : P.big ≤ b) :
    ∀ᶠ y in farOn C 𝔈 S P.s b, ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α,
      tn F P.s (fun x => ev ι (φ x) y.2) y.1 α = c y.1 * E.val ι (l * mu F P.s S Λ (algebraMap _ _ ∘ φ) α) y.2 := by
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  let _ : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨k, a, H⟩ := P.holder F (by have := Fact.out (p := 7 ≤ p); omega)
  set ψ : GL (Fin N) K → Iwasawa Λ G := (nearCen N F k).indicator (P.hiIn (Iwasawa Λ G)) with hψ
  have hiE : algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ P.hiIn (K := K) (Iwasawa Λ G) =
      algebraMap Λ (E.𝔸 Λ) ∘ P.hiIn Λ := funext fun x => by
    simp only [Function.comp_apply, ← hiIn_iwasawa x, ← IsScalarTower.algebraMap_apply]
  have nearE : algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ ψ = algebraMap Λ (E.𝔸 Λ) ∘ (nearCen N F k).indicator (P.hiIn Λ) :=
    funext fun x => by
      have := congrFun hiE x
      by_cases m : x ∈ nearCen N F k <;> simp_all [Function.comp_apply]
  obtain ⟨β, uβ⟩ := exists_unit_near (P := P) (Λ := Λ) F S (!P.s) k
  obtain ⟨γ, uγ⟩ := exists_unit_hi (P := P) (Λ := Λ) F S P.s
  rw [← nearE] at uβ
  rw [← hiE] at uγ
  set L := mu F (!P.s) S Λ (algebraMap _ _ ∘ ψ) β with hL
  obtain ⟨r₀, hr₀⟩ := holder_over N F P.s Λ S k a
  obtain ⟨r, hr⟩ := coef_over h
  have hX : ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α,
      (L * mu F P.s S Λ (algebraMap _ _ ∘ φ) α).Over r₀ r₀ := fun φ hφ α => by
    have e : algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ (fun x : GL (Fin N) K × GL (Fin N) K => φ x.1 * ψ x.2) =
        fun x => (algebraMap _ (E.𝔸 Λ) ∘ φ) x.1 * (algebraMap _ (E.𝔸 Λ) ∘ ψ) x.2 := funext fun x => map_mul _ _ _
    have := hr₀ _ (hφ.holder H) α β
    rw [e, mu₂_mul F P.s S (coef_isCont hφ) (near_isCont k), mul_comm] at this
    exact this
  set Y := L * mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (Iwasawa Λ G)) γ with hY
  have oY : Y.Over r₀ r₀ := hX _ Par.isCoef_hi γ
  have uY : IsUnit Y := uβ.mul uγ
  obtain ⟨c₁, m₁, oI⟩ := isOver_inv ⟨r₀, r₀, oY⟩ uY
  have pt : IsPoint ι := hι.point
  have le : farOn C 𝔈 S P.s b ≤ farOn C 𝔈 S P.s P.big :=
    inf_le_inf_left _ (principal_mono.2 fun y hy => ⟨hy.1, fun σ hσ => hb.trans (hy.2 σ hσ)⟩)
  have near : ∀ {Q : Chars G C → Prop}, (∀ᶠ χ in E.near C, Q χ) → ∀ᶠ y in farOn C 𝔈 S P.s b, Q y.2 := fun q =>
    MeasureScalarRules.of_near q
  filter_upwards [h.value, (sym_coef hι H).filter_mono le,
    near (E.eventually_conv pt (max (max r r₀) c₁))] with y hv sym cv φ hφ α
  have oV := hr φ hφ α
  have oU := hr _ (Par.isCoef_hi (P := P) (R := Iwasawa Λ G)) γ
  have oX := hX φ hφ α
  have c₀ : max r r₀ ≤ max (max r r₀) c₁ := le_max_left _ _
  have vmul : ∀ {u v : E.𝔸 Λ} {c c' m m' : ℕ}, c ≤ max (max r r₀) c₁ → c' ≤ max (max r r₀) c₁ → u.Over c m → v.Over c' m' →
      E.val ι (u * v) y.2 = E.val ι u y.2 * E.val ι v y.2 := fun hc hc' hu hv =>
    Bdry.Conv.val_mul cv (hu.mono hc le_rfl) (hv.mono hc' le_rfl)
  have lr : r ≤ max (max r r₀) c₁ := (le_max_left _ _).trans c₀
  have l₀ : r₀ ≤ max (max r r₀) c₁ := (le_max_right _ _).trans c₀
  have u : IsUnit (E.val ι Y y.2) := .of_mul_eq_one _ ((vmul l₀ (le_max_right _ _) oY oI).symm.trans
    (by rw [uY.mul_val_inv]; exact Bdry.Conv.val_one cv))
  have ev_hi : (fun x => ev ι (P.hiIn (K := K) (Iwasawa Λ G) x) y.2) = ι ∘ P.hiIn (K := K) Λ := funext fun x => by
    rw [← hiIn_iwasawa x]; exact ev_algebraMap ι _ _
  have hγ := hv.2 γ
  rw [← hiE] at hγ
  have cross : E.val ι (l * mu F P.s S Λ (algebraMap _ _ ∘ φ) α) y.2 * E.val ι Y y.2 =
      E.val ι (l * mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (Iwasawa Λ G)) γ) y.2 *
        E.val ι (L * mu F P.s S Λ (algebraMap _ _ ∘ φ) α) y.2 := by
    rw [← vmul lr l₀ oV oY, ← vmul lr l₀ oU oX, hY]
    congr 1
    ring
  have s := sym φ hφ α β γ
  rw [ev_hi, hγ] at s
  refine u.mul_left_cancel (s.symm.trans ?_)
  linear_combination -(c y.1) * cross

end ArtinAllFieldsProofs.AnalyticCoefficientValues
