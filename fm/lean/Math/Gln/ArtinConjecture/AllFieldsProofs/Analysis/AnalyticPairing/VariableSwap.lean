import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.VariableSwapTranspose
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

theorem swap (hS : S.IsUniv) (𝔉 : Vec.Frame N F) (h : ∀ 𝔉' : Vec.Frame N F, ∀ᶠ j in atTop, LocBody F S true 𝔉' j) :
    ∀ᶠ j in atTop, LocBody F S false 𝔉 j := by
  filter_upwards [h (frameTr 𝔉), exists_hasFibreRectangles (frameTr 𝔉)] with j ⟨r, ov, val⟩ ⟨le, cl, cp, ⟨h₀, st⟩, n, A, B, hAB, hW⟩
  have inv {V : Type} (f : GL (Fin N) K × GL (Fin N) K → V) : pairTr (pairTr f) = f :=
    funext fun k => congrArg f (Prod.ext (ori_false_inv_involutive k.1) (ori_false_inv_involutive k.2))
  have prep {a b : GL (Fin N) K} (ha : a ∈ Vec.cpt K N) (hb : b ∈ Vec.cpt K N) {m D} {Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K}
      (e : ⇑(algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ Ω = stdFn 𝔉 j a b m D) :
      ⇑(algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ pairTr Ω = stdFn (frameTr 𝔉) j (idOrInverseTranspose false b⁻¹) (idOrInverseTranspose false a⁻¹) (fun σ i j => m σ j i) D ∧
        ∀ α β, PairMeasure F S false (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β = PairMeasure F S true (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ pairTr Ω)
          (subPole (Prod.map id Prod.swap) β) (subPole (Prod.map id Prod.swap) α) := by
    have e' : ⇑(algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ pairTr Ω = pairTr (stdFn 𝔉 j a b m D) := congrArg pairTr e
    rw [pairTr_std] at e'
    refine ⟨e', fun α β => ?_⟩
    have c := cont_std (E := E) le cl cp st (orient_mem_cpt hb) (orient_mem_cpt ha) e'
    have q := pairMeasure_pairTranspose (F := F) (S := S) c α β
    rwa [show pairTr (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ pairTr Ω) = algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ Ω from
      funext fun k => congrArg (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K))) (congrFun (inv Ω) k)] at q
  refine ⟨r, fun a ha b hb m D Ω e α β => ?_, ?_⟩
  · obtain ⟨e', q⟩ := prep ha hb e
    rw [q]
    exact ov _ (orient_mem_cpt hb) _ (orient_mem_cpt ha) _ D _ e' _ _
  have isAlg : ∀ᶠ y in S.far 𝔈 ℂ_[p], IsAlg y.1.χ :=
    S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩)
  filter_upwards [val, isAlg] with y v alg η
  obtain ⟨u, hu⟩ := v η
  refine ⟨u, fun a ha b hb m D big Ω e α β => ?_⟩
  obtain ⟨e', q⟩ := prep ha hb e
  rw [q, hu _ (orient_mem_cpt hb) _ (orient_mem_cpt ha) _ D big _ e', deg_transpose]
  congr 1
  obtain ⟨T, hT⟩ := BoundaryVector.exists_form F true y.1 (subPole (Prod.map id Prod.swap) β)
  obtain ⟨U, hU⟩ := BoundaryVector.exists_form F false y.1 (subPole (Prod.map id Prod.swap) α)
  obtain ⟨d₂, d₁, d₃, d₄, fub⟩ := sep_fubini (s := true) F hAB hW alg big (fun σ i j => m σ j i) (idOrInverseTranspose false b⁻¹) (idOrInverseTranspose false a⁻¹) e' T U
  simp only [Bool.not_true, Bool.not_false, Function.comp_apply] at d₁ d₂ d₃ d₄ fub ⊢
  let f : GL (Fin N) K → GL (Fin N) K → ℂ_[p] := fun x z => algebraMap (NormalClosureIntegers K) ℂ_[p] (pairTr Ω (x, z))
  have inner : (fun k => tn F true (fun k' => algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω (k, k'))) y.1 β) = fun k => T fun x => f x (idOrInverseTranspose false k⁻¹) := by
    funext k
    rw [← hT _ (d₁ (idOrInverseTranspose false k⁻¹)), ← tn_comp_transpose_inv_eq_tn_swap F (d₁ (idOrInverseTranspose false k⁻¹)) β]
    exact congrArg (tn F true · y.1 β) (funext fun k' => congrArg (algebraMap (NormalClosureIntegers K) ℂ_[p]) (congrFun (inv Ω) (k, k')).symm)
  calc _ = T fun x => U fun z => f x z := by
        rw [← hT _ d₃]
        exact congrArg (tn F true · y.1 _) (funext fun x => hU _ (d₂ x))
    _ = U fun z => T fun x => f x z := fub
    _ = tn F false (fun z => T fun x => f x z) y.1 (subPole (Prod.map id Prod.swap) α) := (hU _ d₄).symm
    _ = tn F false (fun k => T fun x => f x (idOrInverseTranspose false k⁻¹)) y.1 α := (tn_comp_transpose_inv_eq_tn_swap F d₄ α).symm
    _ = _ := by rw [inner]

end ArtinAllFieldsProofs.AnalyticPairing
