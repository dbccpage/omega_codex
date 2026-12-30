import Gln.ArtinConjecture.AllFields.EveryField.Analysis.SplitVector.RiemannSum
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalIndicatorMeasure
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.An.SplitVector
open ArtinAllFieldsProofs.AnalyticPairing ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (HasAdicSumModPowers)
open scoped ArtinAllFields.EF.Op.Weak
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}

theorem fine (𝔉 : Vec.Frame N F) (e : ℕ) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ m D Ω,
    (algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ Ω = ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j a b m D → Fine e (gOf 𝔉 j Ω) := by
  filter_upwards [algebraMap_gOf F 𝔉, mahler_fine_inv F 𝔉 e, ArtinAllFieldsProofs.AnalyticPairing.Frame.eventually_norm_det_latPt 𝔉] with j hg hj hdet a ha b hb m D Ω hΩ n
  have hab : ‖a.val.det * b.val.det‖ = 1 := by rw [norm_mul, show ‖a.val.det‖ = 1 from ha.2, show ‖b.val.det‖ = 1 from hb.2, one_mul]
  have eq (k : Vec.Two N F →₀ ℕ) : (algebraMap (NormalClosureIntegers K) ℂ_[p]) (gOf 𝔉 j Ω k) = MahlerMonomialBounds.psi (fun _ => -(N : ℤ)) (a.val.det * b.val.det) *
      ext0 (fun x => monom m (fun σ => D σ + N) (a * x⁻¹ * b)) (Vec.latPt (𝔉.b j) k) := by
    refine (congrFun (hg a b m D Ω hΩ) k).trans ?_
    have hk := hdet k
    obtain ⟨x, hx⟩ : IsUnit (Vec.latPt (𝔉.b j) k : Vec.Mat K N) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← norm_ne_zero_iff, hk]; exact one_ne_zero
    rw [← hx] at hk ⊢
    rw [Vec.Val.extendZero_val, Vec.Val.extendZero_val, algebraMap_nrmInv x hk]
    exact SmallNrm.monom_twist m D a x b
  rw [funext eq, SmallNrm.mahlerCoeff_const_mul, norm_mul, MahlerMonomialBounds.norm_psi _ hab, one_mul]
  exact hj a ha b hb m (fun σ => D σ + N) n

theorem gOf_zero (𝔉 : Vec.Frame N F) (j Ω) : gOf 𝔉 j Ω 0 = Ω (1, 1) * nrmInv (1 : GL (Fin N) K) := by
  rw [gOf, show Vec.latPt (𝔉.b j) ⇑(0 : Vec.Two N F →₀ ℕ) = (1 : GL (Fin N) K).1 from Vec.Smooth.latPt_zero, Vec.Val.extendZero_val, inv_one]

theorem has_polePairVec (hS : S.IsUniv) (𝔉 : Vec.Frame N F) (W : Vec.Pt K → ℤ → ℂ_[p]ˣ) (ε : ℕ → (NormalClosureIntegers K)ˣ) : ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c →
    ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ m D Ω, (algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ Ω = ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j a b m D →
      Has S (fun α β => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β) (fun σ => N + D σ)
        (fun x => W x (ArtinAllFieldsProofs.AnalyticPairing.deg m D)) (ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j a b m D) := by
  filter_upwards [val_polePairVec_monomial F hS 𝔉 (W := W) (ε := ε)] with j h c hc a ha b hb m D Ω hΩ
  obtain ⟨r, o, v⟩ := h c hc
  exact ⟨⟨r, fun α β => ((ShVal.over_coef _ r 0).mul (o a ha b hb m D Ω hΩ α β)).mono le_rfl (zero_add r).le⟩,
    v.mono fun y h η big => h η a ha b hb m D big Ω hΩ⟩

theorem split_vec (hS : S.IsUniv) (𝔉 : Vec.Frame N F) (W : Vec.Pt K → ℤ → ℂ_[p]ˣ) (ε : ℕ → (NormalClosureIntegers K)ˣ) (R : ℕ → ℕ → Finset (GL (Fin N) K))
    (hR : ∀ᶠ j in atTop, ∀ᶠ j' in atTop,
      (∀ r ∈ R j j', r ∈ Vec.cpt K N ∧ (r, 1) ∈ 𝔉.U j ∧ {k : GL (Fin N) K × GL (Fin N) K | (r⁻¹ * k.1, k.2) ∈ 𝔉.U j'} ⊆ 𝔉.U j) ∧
      ∀ k ∈ 𝔉.U j, ∃! r, r ∈ R j j' ∧ (r⁻¹ * k.1, k.2) ∈ 𝔉.U j') :
    ∀ᶠ j in atTop, ∀ c, ValAt F S 𝔉 W ε j c → ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ m D Ω,
    (algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ Ω = ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j a b m D → ∀ e : ℕ, ∀ᶠ j' in atTop, ∀ c', ValAt F S 𝔉 W ε j' c' → ∀ α β,
      algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (eqUnit ε j c : NormalClosureIntegers K) * polePairVec F S 𝔉 j Ω α β - ∑ r ∈ R j j',
        algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (Ω (r, 1)) * translateFirstVariable S r (fun α β => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K))
          (eqUnit ε j' c' : NormalClosureIntegers K) * polePairVec F S 𝔉 j' ((𝔉.U j').indicator 1) α β) α β ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
  filter_upwards [hR, has_polePairVec hS 𝔉 W ε] with j hR H c hc a ha b hb m D Ω hΩ e
  filter_upwards [hR, has_polePairVec hS 𝔉 W ε, fine 𝔉 e, std_prods 𝔉, exists_isVecA F hS 𝔉, 𝔉.eventually_subgroup] with j' hR H' fi P hA ⟨U, hU, _⟩ c' hc'
  exact core hS hR.1 hR.2 (by simpa using (hU 1).1 (one_mem _)) ha hb hΩ (H c hc a ha b hb m D Ω hΩ) (fun a ha => H' c' hc' a ha b hb m D)
    (fun a => P a b m D) hA fi (gOf_zero 𝔉 j')

end ArtinAllFields.EF.An.SplitVector
