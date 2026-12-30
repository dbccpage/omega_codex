import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.Symmetry
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.HighestCoefficientUnit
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

variable (C F S P) in
theorem exists_scal (hι : IsPointWithWeightVariable K ι) (nil : IsNilpotent (algebraMap (NormalClosureIntegers K)[X] Λ .X)) :
    ∃ l c, IsScal C F S P.s P.big ι l c (P.hiIn Λ) := by
  classical
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨h, a, H⟩ := Par.holder F (by have := Fact.out (p := 7 ≤ p); omega) P
  have hI : algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ P.hiIn (K := K) (Iwasawa Λ G) = algebraMap Λ (E.𝔸 Λ) ∘ P.hiIn (K := K) Λ := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← hiIn_iwasawa x, ← IsScalarTower.algebraMap_apply]
  have hJ : algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ (nearCen N F h).indicator (P.hiIn (K := K) (Iwasawa Λ G)) =
      algebraMap Λ (E.𝔸 Λ) ∘ (nearCen N F h).indicator (P.hiIn (K := K) Λ) := by
    funext x
    by_cases hx : x ∈ nearCen N F h
    · simpa [Set.indicator_of_mem hx] using congrFun hI x
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨β, hβ⟩ := exists_unit_near F S (Λ := Λ) (P := P) (!P.s) h
  obtain ⟨γ₀, hγ₀⟩ := exists_unit_hi F S (Λ := Λ) (P := P) P.s
  rw [← hJ] at hβ
  rw [← hI] at hγ₀
  obtain ⟨r, hr⟩ := holder_over N F P.s Λ S h a
  have hΩ : IsHolder F h a fun x => P.hiIn (K := K) (Iwasawa Λ G) x.1 * (nearCen N F h).indicator (P.hiIn (K := K) (Iwasawa Λ G)) x.2 :=
    Par.IsCoef.holder Par.isCoef_hi H
  set L := mu F (!P.s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (K := K) (Iwasawa Λ G))) β with hL
  have hover : ∀ α, (L * mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (K := K) (Iwasawa Λ G)) α).Over r r := fun α => by
    have e := hr _ hΩ α β
    rw [hL, mul_comm, ← mu₂_mul F P.s S (coef_isCont Par.isCoef_hi) (near_isCont h) α β]
    simpa only [Function.comp_def, map_mul] using e
  obtain ⟨G₀, i₁, i₂, i₃, E₀, S₀, hU⟩ := Vec.exists_isUniv (p := p) K
  obtain ⟨π, hπ, he⟩ := hU.exists_hom S
  obtain ⟨r₀, hr₀⟩ := holder_over N F P.s Λ S₀ h a
  have hΩ₀ : IsHolder F h a fun x => P.hiIn (K := K) (Iwasawa Λ G₀) x.1 * (nearCen N F h).indicator (P.hiIn (K := K) (Iwasawa Λ G₀)) x.2 :=
    Par.IsCoef.holder Par.isCoef_hi H
  set x₀ := mu F (!P.s) S₀ Λ (algebraMap _ (E₀.𝔸 Λ) ∘ (nearCen N F h).indicator (P.hiIn (K := K) (Iwasawa Λ G₀))) β *
      mu F P.s S₀ Λ (algebraMap _ (E₀.𝔸 Λ) ∘ P.hiIn (K := K) (Iwasawa Λ G₀)) γ₀ with hx₀
  have hover₀ : x₀.IsOver := by
    have e := hr₀ _ hΩ₀ γ₀ β
    refine ⟨r₀, r₀, ?_⟩
    rw [hx₀, mul_comm, ← mu₂_mul F P.s S₀ (coef_isCont Par.isCoef_hi) (near_isCont h) γ₀ β]
    simpa only [Function.comp_def, map_mul] using e
  have hsupp : ∀ {φ : GL (Fin N) K → Iwasawa Λ G₀}, φ.support ⊆ Vec.cpt K N →
      (algebraMap (Iwasawa Λ G₀) (E₀.𝔸 Λ) ∘ φ).support ⊆ Vec.cpt K N := fun hφ =>
    (Function.support_comp_subset (map_zero _) _).trans hφ
  have hcoef : (P.hiIn (K := K) (Iwasawa Λ G₀) : GL (Fin N) K → _).support ⊆ Vec.cpt K N := coef_support Par.isCoef_hi
  have hpush : Edge.map hπ (RingHom.id Λ) x₀ = L * mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (K := K) (Iwasawa Λ G)) γ₀ := by
    have e₁ : ∀ x, Edge.map hπ (RingHom.id Λ) (algebraMap _ (E₀.𝔸 Λ) (P.hiIn (K := K) (Iwasawa Λ G₀) x)) =
        algebraMap _ (E.𝔸 Λ) (P.hiIn (K := K) (Iwasawa Λ G) x) := fun x => by
      rw [Edge.map_algebraMap, ← hiIn_iwasawa x, ← hiIn_iwasawa x]
      simp
    have e₂ : Edge.map hπ (RingHom.id Λ) ∘ algebraMap _ (E₀.𝔸 Λ) ∘ (nearCen N F h).indicator (P.hiIn (K := K) (Iwasawa Λ G₀)) =
        algebraMap _ (E.𝔸 Λ) ∘ (nearCen N F h).indicator (P.hiIn (K := K) (Iwasawa Λ G)) := by
      funext x
      by_cases hx : x ∈ nearCen N F h
      · simpa [Set.indicator_of_mem hx] using e₁ x
      · simp [Set.indicator_of_notMem hx]
    rw [hx₀, map_mul, map_mu hπ he (RingHom.id Λ) (fun _ => rfl) (near_isCont h)
        (hsupp ((Set.support_indicator.subset.trans Set.inter_subset_right).trans hcoef)),
      map_mu hπ he (RingHom.id Λ) (fun _ => rfl) (coef_isCont Par.isCoef_hi) (hsupp hcoef), e₂, hL]
    congr 2
    exact funext e₁
  have huniq : ∀ (δ δ' : Chars G₀ C) (χ : (↥K)ˣ →ₜ* ℂ_[p]ˣ), S₀.Lifts δ χ → S₀.Lifts δ' χ → δ = δ' := by
    intro δ δ' χ h₁ h₂
    ext g
    obtain ⟨u, hu, rfl⟩ := hU.surj g
    have hu1 : ‖(u : K)‖ = 1 := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (u : K) - 1) (y := 1) (by simpa using hu.ne)
      rw [sub_add_cancel, norm_one, max_eq_right hu.le] at this
      exact this
    rw [h₁ u hu1, h₂ u hu1]
  let c : Vec.Pt K → A := fun y => if hy : ∃ δ : Chars G₀ C, S₀.Lifts δ y.χ then
    tn F P.s (ι ∘ P.hiIn (K := K) Λ) y γ₀ * Ring.inverse (E₀.val ι x₀ hy.choose) else 0
  refine ⟨L, c, hβ, ⟨r, fun α => hI ▸ hover α⟩, ?_⟩
  have hsnd : Tendsto Prod.snd (farOn C 𝔈 S P.s P.big) (Edge.near C E) :=
    tendsto_snd.mono_left (inf_le_left.trans inf_le_left)
  have hlift : ∀ᶠ y in farOn C 𝔈 S P.s P.big, S.Lifts y.2 y.1.χ :=
    Filter.mem_inf_of_left (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have hxu : IsUnit (L * mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (K := K) (Iwasawa Λ G)) γ₀) := hβ.mul hγ₀
  have hxo : (L * mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (K := K) (Iwasawa Λ G)) γ₀).IsOver := ⟨r, r, hover γ₀⟩
  have ev_unit : ∀ᶠ χ in Edge.near C E,
      IsUnit (E.val ι (L * mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (K := K) (Iwasawa Λ G)) γ₀) χ) := by
    filter_upwards [Edge.val_mul (C := C) E hι.point hxo (isOver_inv hxo hxu), Edge.val_one (C := C) (Λ := Λ) E hι.point]
      with χ h₁ h₂
    rw [hxu.mul_val_inv, h₂] at h₁
    exact IsUnit.of_mul_eq_one _ h₁.symm
  filter_upwards [sym_coef hι H, exists_isUnit_tn_hiIn F C S hι nil, hlift, hsnd.eventually ev_unit,
    hsnd.eventually (Edge.val_map (C := C) (ι := ι) E₀ hι.point hπ (RingHom.id Λ) hover₀)] with y hs ht hl hu hm
  have hev : (fun x => ev ι (P.hiIn (K := K) (Iwasawa Λ G) x) y.2) = ι ∘ P.hiIn (K := K) Λ := by
    funext x
    rw [← hiIn_iwasawa x, ev_algebraMap]
    rfl
  have hs' := fun α γ => hs _ Par.isCoef_hi α β γ
  simp only [hev, ← hL] at hs'
  have hδ : S₀.Lifts (y.2.comp π) y.1.χ := fun u hu => by
    simpa [he u hu] using hl u hu
  have hex : ∃ δ : Chars G₀ C, S₀.Lifts δ y.1.χ := ⟨_, hδ⟩
  have hc : c y.1 = tn F P.s (ι ∘ P.hiIn (K := K) Λ) y.1 γ₀ *
      Ring.inverse (E.val ι (L * mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (K := K) (Iwasawa Λ G)) γ₀) y.2) := by
    simp only [c, dif_pos hex]
    rw [huniq _ _ _ hex.choose_spec hδ, ← hpush, hm]
    rfl
  obtain ⟨γ₁, hγ₁⟩ := ht
  have htn : IsUnit (tn F P.s (ι ∘ P.hiIn (K := K) Λ) y.1 γ₀) :=
    isUnit_of_mul_isUnit_right (hs' γ₁ γ₀ ▸ hu.mul hγ₁)
  refine ⟨hc ▸ htn.mul (isUnit_ringInverse.2 hu), fun α => ?_⟩
  rw [← hI, hc, mul_right_comm, mul_comm (tn F P.s (ι ∘ P.hiIn (K := K) Λ) y.1 γ₀), hs' α γ₀, mul_right_comm,
    Ring.mul_inverse_cancel _ hu, one_mul]

end ArtinAllFieldsProofs.AnalyticCoefficientValues
