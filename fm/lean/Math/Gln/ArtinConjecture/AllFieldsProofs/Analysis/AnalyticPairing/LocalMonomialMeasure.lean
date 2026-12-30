import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalApproximation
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

theorem eqA (hS : S.IsUniv) (𝔉 : Vec.Frame N F) {W : Vec.Pt K → ℤ → ℂ_[p]ˣ} {ε : ℕ → (NormalClosureIntegers K)ˣ}
    (hW0 : ∀ᶠ x in Vec.far 𝔈 K, (W x 0 : ℂ_[p]) = Vec.fac F (ArtinAllFields.EF.Op.triv N) x)
    (hV : ∀ᶠ j in atTop, ∃ c, ValAt F S 𝔉 W ε j c) : ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c →
    ∀ a ∈ Vec.cpt K N, ∀ b' ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
      (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b' m D → ∀ α β,
      PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β =
        algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β :=
  approx' F hS 𝔉 hV (measure_indicator_eq_unit_mul_polePairVec F hS 𝔉 hW0 hV)


theorem eq (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop,
    (∃ b : (Emb p K → Fin N → Fin N → ℕ) → (Emb p K → ℤ) → E.𝔸 (NormalClosureIntegers K), (∃ r₀, ∀ m D, (b m D).Over r₀ r₀) ∧
      ∀ a ∈ Vec.cpt K N, ∀ b' ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
        (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b' m D → ∀ α β,
        PairMeasure F S true (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β = b m D * polePairVec F S 𝔉 j Ω α β) ∧
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → ∃ u : ℤ → ℂ_[p]ˣ, StdValue F S true 𝔉 j y u := by
  obtain ⟨W, ε, hW0, hV⟩ := value F hS 𝔉
  have hV' : ∀ᶠ j in atTop, ∃ c, ValAt F S 𝔉 W ε j c := hV
  filter_upwards [hV', eqA F hS 𝔉 hW0 hV', exists_isVecA F hS 𝔉, small F 𝔉] with j ⟨c, hc⟩ hE hX hsm
  have hB : ∀ r : ℕ, (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K)).Over r r := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Vec.CoefficientExtension₂.over_smul _ (by simpa using Bdry.over_algebraMap (R := Iwasawa (NormalClosureIntegers K) G) (I := E.I (NormalClosureIntegers K)) (T := E.T (NormalClosureIntegers K)) (c := r) (m := r) 1)
  refine ⟨⟨fun _ _ => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K), ⟨0, fun _ _ => hB 0⟩, hE c hc⟩, ?_⟩
  obtain ⟨c1, m1, ho⟩ := over_one F hX
  have hΓ0 := 𝔉.isUnit_change (-(j : ℤ))
  have hΓ : IsUnit (𝔉.change (-(j : ℤ)))⁻¹ := Matrix.isUnit_nonsing_inv_iff.2 hΓ0
  obtain ⟨⟨r, hr⟩, hpv⟩ := pull F (E := E) hΓ c1 m1
  filter_upwards [hc _ hX, S.of_near hpv, S.of_near (E.eventually_conv (C := ℂ_[p]) (isPoint_algebraMap_integers (K := K)) r)] with y hy hpv' hconv hη
  refine ⟨W y.1, fun a ha b hb m D hpos Ω hΩ α β => ?_⟩
  obtain ⟨V, hVpp, hVval⟩ := hy hη a ha b hb m D hpos Ω hΩ
  have hg := ho _ (hsm a ha b hb m D Ω hΩ)
  obtain ⟨v, hv, hvp⟩ := hpv' _ hg.1 hg.2
  have hpp : E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (polePairVec F S 𝔉 j Ω α β) y.2 = Vec.inc c.1 * V (pp F α β) := by
    have ev : v = Vec.inc c.1 • 𝔈.pull (𝔉.change (-(j : ℤ))) V := by
      ext a'
      rw [hv a', hVval a']
      rfl
    have h1 : 𝔉.change (-(j : ℤ)) * (𝔉.change (-(j : ℤ)))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hΓ0)
    have h2 : 𝔈.pull (𝔉.change (-(j : ℤ)))⁻¹ (𝔈.pull (𝔉.change (-(j : ℤ))) V) = V := by
      rw [← ContinuousLinearMap.mul_apply, ← 𝔈.pull_mul hΓ0 hΓ, h1, 𝔈.pull_one]
      rfl
    show E.val _ (familyPullback _ _ _) _ = _
    rw [hvp, ev, map_smul, h2]
    rfl
  have hX' : (polePairVec F S 𝔉 j Ω α β).Over r r := hr _ hg.1 hg.2 _
  have hm : E.val (algebraMap (NormalClosureIntegers K) ℂ_[p])
      (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β) y.2 =
      E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K)) y.2 *
        E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (polePairVec F S 𝔉 j Ω α β) y.2 := hconv.val_mul (hB r) hX'
  have hk (z : NormalClosureIntegers K) : E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) z) y.2 = algebraMap (NormalClosureIntegers K) ℂ_[p] z := by
    rw [IsScalarTower.algebraMap_apply (NormalClosureIntegers K) (Iwasawa (NormalClosureIntegers K) G) (E.𝔸 (NormalClosureIntegers K))]
    exact (hconv.val_algebraMap _).trans (ev_algebraMap _ _ _)
  rw [hE c hc a ha b hb m D Ω hΩ α β, hm, hk, hpp, hVpp]
  have hTN : TensorOperatorValue F true (stdFn 𝔉 j a b m D) y.1 α β =
      tn F true (fun k => tn F (!true) (fun k' => algebraMap _ ℂ_[p] (Ω (k, k'))) y.1 β) y.1 α := by
    unfold TensorOperatorValue stdFn; rw [← hΩ]; rfl
  rw [hTN]
  have he : algebraMap (NormalClosureIntegers K) ℂ_[p] (eqUnit ε j c : NormalClosureIntegers K) * (Vec.inc c.1 * algebraMap (NormalClosureIntegers K) ℂ_[p] (ε j : NormalClosureIntegers K)) = 1 := by
    rw [show Vec.inc c.1 = algebraMap (NormalClosureIntegers K) ℂ_[p] (algebraMap (Z2 p) (NormalClosureIntegers K) c.1) from rfl, ← map_mul, ← map_mul]
    rw [show (eqUnit ε j c : NormalClosureIntegers K) * (algebraMap (Z2 p) (NormalClosureIntegers K) c.1 * (ε j : NormalClosureIntegers K)) = 1 by
      simpa [eqUnit] using Units.inv_mul (Units.map (algebraMap (Z2 p) (NormalClosureIntegers K)).toMonoidHom c * ε j), map_one]
  linear_combination (W y.1 (deg m D) * tn F true (fun k => tn F (!true) (fun k' => algebraMap _ ℂ_[p] (Ω (k, k'))) y.1 β) y.1 α : ℂ_[p]) * he

end ArtinAllFieldsProofs.AnalyticPairing
