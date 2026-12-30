import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceDescent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open IntermediateField

namespace CurvePlace

section functionField
variable (κ M : Type) [Field κ] [Field M] [Algebra κ M]

theorem inAll_empty_iff (γ : GaloisGroup M) :
    AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.InAll (∅ : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M)) γ ↔ ∀ U : Subgroup (GaloisGroup M),
      U.Normal → IsOpen (U : Set (GaloisGroup M)) → (∀ V : ValuationSubring (AlgebraicClosure M),
        V ≠ ⊤ → (∀ c, algebraMap κ _ c ∈ V) → ∀ δ : GaloisGroup M, (∀ z, z ∈ V ↔ δ z ∈ V) → δ ∈ U) →
      γ ∈ U := by
  refine forall₃_congr fun U _ _ => imp_congr_left ⟨fun h V hV hκ δ hδ => ?_, ?_⟩
  · exact h ⟨V.comap (algebraMap M _), hκ,
      fun e => hV (valuationSubring_eq_top M fun m => e.ge (ValuationSubring.mem_top m))⟩
      V δ (Finset.notMem_empty _) ⟨rfl, hδ⟩
  · rintro h W V δ - ⟨e, hδ⟩
    refine h V ?_ (fun c => e.ge (W.2.1 c)) δ hδ
    rintro rfl
    exact W.2.2 e.symm

variable [Algebra (RatFunc κ) M] [IsScalarTower κ (RatFunc κ) M] [FiniteDimensional (RatFunc κ) M]

theorem fg_top_of_ratFunc : (⊤ : IntermediateField κ M).FG := by
  have : Algebra.EssFiniteType (Polynomial κ) (RatFunc κ) := .of_isLocalization _ (nonZeroDivisors _)
  have := Algebra.EssFiniteType.comp κ (Polynomial κ) (RatFunc κ)
  exact fg_top_iff.2 (.comp κ (RatFunc κ) M)

theorem trdeg_algebraicClosure : Algebra.trdeg κ (AlgebraicClosure M) = 1 := by
  have := IsLocalization.isAlgebraic (RatFunc κ) (nonZeroDivisors (Polynomial κ))
  rw [← trdeg_add_eq κ M, ← trdeg_add_eq κ (RatFunc κ), ← trdeg_add_eq κ (Polynomial κ),
    Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero, trdeg_eq_zero]
  simp

end functionField

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {X : Extension K}
  {ι : AlgebraicClosure K →+* PadicAlgCl ℓ}

theorem nonempty_model (k : Type) [Field k] [Algebra K k] [Algebra k (PadicAlgCl ℓ)]
    [Algebra.IsAlgebraic k (PadicAlgCl ℓ)]
    (hk : ∀ x : K, ι (algebraMap K _ x) = algebraMap k _ (algebraMap K k x))
    (r : localGroup X ι → PadicAlgCl ℓ ≃ₐ[k] PadicAlgCl ℓ) (hr : ∀ e c, r e c = e.1.2 c)
    (hs : Function.Surjective r) (hc : X.cuspGroups = ∅) {g : ℕ} (h : IsSmoothAt X ι g) :
    Nonempty (X.Model k) := by
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ,
    ⟨-, -, hS, -, hρ, hunr, ha, hinj, hopen, hΦρ, hΦa, hΦ, -⟩, -, hfull⟩ := h
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => ((hS V).1 hV).choose.elim0
  have : CharZero k := (algebraMap k (PadicAlgCl ℓ)).charZero
  let _ : Algebra k M := ((algebraMap (PadicAlgCl ℓ) M).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (PadicAlgCl ℓ) M := .of_algebraMap_eq' rfl
  have hρ1 (γ) : (ρ γ).1.1.2 = 1 := congrArg Subtype.val (ρ γ).2
  have hρ2 (e : localGroup X ι) (he : e.1.2 = 1) : ∃ γ, (ρ γ).1 = e :=
    (hρ ⟨e, Subtype.ext he⟩).imp fun _ => congrArg Subtype.val
  obtain ⟨D, rfl, hD⟩ : ∃ D : DescentDatum k (PadicAlgCl ℓ) M (AlgebraicClosure M) (localGroup X ι),
      D.proj = r ∧ ∀ γ, D.restrict γ = ρ γ :=
    ⟨{ fg := fg_top_of_ratFunc _ M
       trdeg := trdeg_algebraicClosure _ M
       N := AbsoluteGrothendieck.CrossedProductExtension.Fx ρ
       act := Φ
       injective := hinj
       isOpen := hopen
       exists_act := fun T hT => hΦ T fun z hz => hT _ fun e => by rw [hΦa, hz]
       proj := r
       surjective := hs
       act_constant := fun e c z hz => by
         obtain rfl : z = algebraMap M _ (algebraMap _ M c) := Subtype.ext hz
         rw [hΦa, (ha _).1, hr]
         rfl
       restrict := fun γ => ρ γ
       act_restrict := hΦρ
       exists_restrict := fun e he => hρ2 e (AlgEquiv.ext fun c => (hr e c).symm.trans (he c)) },
      rfl, fun _ => rfl⟩
  have hker := D.ker_hom fun γ => by
    rw [hD, OneMemClass.coe_eq_one]
    exact .trans ⟨hfull trivial γ, hunr γ⟩ (inAll_empty_iff _ M γ)
  have hγ (γ) : D.hom (D.inclusion γ) = ρ γ := (D.hom_inclusion γ).trans (hD γ)
  refine ⟨⟨D.curve, (algebraMap (PadicAlgCl ℓ) (AlgebraicClosure M)).comp ι,
    fun x => congrArg (algebraMap (PadicAlgCl ℓ) (AlgebraicClosure M)) (hk x),
    ((MonoidHom.fst _ _).comp (localGroup X ι).subtype).comp D.hom,
    D.continuous_hom.subtype_val.fst, fun s y => ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_⟩⟩
  · refine Eq.trans ?_ (D.proj_hom s (ι y))
    rw [hr, ← (D.hom s).2 y]
    rfl
  · rintro s ⟨h1, h2⟩
    obtain ⟨γ, rfl⟩ := (D.mem_geometric s).1 h2
    exact hker.le (Subtype.ext (Prod.ext h1 (by rw [hγ]; exact hρ1 γ)))
  · exact le_inf (fun s h => congrArg (fun e : localGroup X ι => e.1.1) (hker.ge h))
      D.curve.kernel_le_geometric
  · rintro _ ⟨s, h, rfl⟩
    obtain ⟨γ, rfl⟩ := (D.mem_geometric s).1 h
    refine AlgEquiv.ext fun y => ι.injective (((D.hom (D.inclusion γ)).2 y).trans ?_)
    rw [hγ, hρ1]
    rfl
  · intro x hx
    obtain ⟨γ, h⟩ := hρ2 ⟨(x, 1), fun y => by simp [MonoidHom.mem_ker.1 hx]⟩ rfl
    exact ⟨D.inclusion γ, (D.mem_geometric _).2 ⟨γ, rfl⟩,
      congrArg (fun e : localGroup X ι => e.1.1) ((hγ γ).trans h)⟩
  · simp [hc]

end CurvePlace

theorem curveOfSmooth : CurveOfSmooth := by
  intro K _ _ X ℓ _ ι v g hg hX _ hv h
  obtain ⟨j, hj⟩ := CurvePlace.exists_completion_equiv v (ι.comp (algebraMap K _)) hv
  let _ : Algebra (v.adicCompletion K) (PadicAlgCl ℓ) :=
    ((algebraMap _ (PadicAlgCl ℓ)).comp j.toRingHom).toAlgebra
  have hQ (c : ℚ_[ℓ]) : algebraMap (v.adicCompletion K) (PadicAlgCl ℓ) (j.symm (algebraMap _ _ c)) =
      algebraMap _ _ c := congrArg Subtype.val (j.apply_symm_apply _)
  have : Algebra.IsAlgebraic (v.adicCompletion K) (PadicAlgCl ℓ) :=
    CurvePlace.isAlgebraic_of_range ℚ_[ℓ] fun c => hQ c ▸ isAlgebraic_algebraMap _
  have hle : adjoin ℚ_[ℓ] (Set.range (ι.comp (algebraMap K _))) ≤ fixedField (decomposition ι) :=
    adjoin_le_iff.2 fun x hx σ => σ.2 ⟨x, hx⟩
  refine CurvePlace.nonempty_model (v.adicCompletion K) (fun x => (hj x).symm)
    (fun e => .ofRingEquiv (f := e.1.2.toRingEquiv) fun x => hle (j x).2 (localProj X ι e))
    (fun _ _ => rfl) (fun σ => ?_) (Extension.IsClosedSurface.cuspGroups ⟨g, hg, hX⟩) h
  obtain ⟨e, he⟩ := localProj_surjective X ι
    ⟨.ofRingEquiv (f := σ.toRingEquiv) fun c => hQ c ▸ σ.commutes _, by
      rintro ⟨_, x, rfl⟩
      exact (congrArg σ (hj x).symm).trans ((σ.commutes _).trans (hj x))⟩
  exact ⟨e, AlgEquiv.ext fun c => congrArg (fun τ : decomposition ι => τ.1 c) he⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
