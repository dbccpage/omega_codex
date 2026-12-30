import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.TermwiseTraceStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem np_of_radius_le {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    {la : ℂ_[l]} {Q : HPlace Ω F} {x y : F} {δ δ' : ℝ} {p : Pt la} (h : IsNearValues b Q x y δ p) (hd : δ ≤ δ') : IsNearValues b Q x y δ' p := by
  obtain ⟨c, c', x', y', h1, h2, h3, h4, h5⟩ := h
  exact ⟨c, c', x', y', h1, h2, h3, h4.trans hd, h5.trans hd⟩
theorem tracesUniformPrimePower_of (ha : TracesTermwisePrimePower) (hn : TermMulPrimePower) : TracesUniformPrimePower := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M r E _ _ p q i v c₀ c M' x y xc yc hA hS hc₀ hff hL hMod
  obtain ⟨u, x', y', mm, p₀, δ, T₀, hδ, hT₀, hL', hR⟩ := ha l Ω κ F b k τ a ε M r E p q i v c₀ c M' x y xc yc hA hS hc₀ hff hL hMod
  subst hc₀
  set Mx := Finset.univ.sup (fun σ : Fin r × Fin M.n => mm σ.1 σ.2) with hMx
  have hk : ∀ ι i₀, mm ι i₀ ≤ Mx := fun ι i₀ => Finset.le_sup (f := fun σ : Fin r × Fin M.n => mm σ.1 σ.2) (Finset.mem_univ (ι, i₀))
  let Rr : Fin r → Fin M.n → HPlace Ω F → Pt (b.j c₀) → Prop := fun ι i₀ Q P => ∃ (D' : HDiv Ω (E ι)) (pt : HPlace Ω (E ι) → Pt (b.j c₀)), ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' ∧
    (∀ Q' ∈ D'.support, IsNearValues b Q' (q ι x) (q ι y) δ (pt Q')) ∧ P = l ^ mm ι i₀ • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀ ∧
    IsNearValues b Q (x' ι i₀) (y' ι i₀) δ P
  have H := fun ι i₀ => hn l Ω κ F b M c₀ i₀ (u ι i₀) (x' ι i₀) (y' ι i₀) δ (Rr ι i₀) {W | (⟨i₀, W⟩ : M.SpecialFibrePlace) ∈ T₀} (Mx - mm ι i₀)
    hS.1 hδ (hT₀.preimage fun _ _ _ _ h => by simpa using h) (hL' ι i₀) (fun W _ Q _ P hP => by obtain ⟨-, -, -, -, -, hP⟩ := hP; exact hP)
  choose u₂ x₂ y₂ p₁ δ₂ T₂ hδ₂ hT₂ hL₂ hR₂ using H
  let δm : NNReal := Finset.univ.sup fun σ : Fin r × Fin M.n => (⟨max (δ₂ σ.1 σ.2) 0, le_max_right _ _⟩ : NNReal)
  have hδm : (δm : ℝ) < 1 := by
    have : δm < 1 := by
      refine (Finset.sup_lt_iff (by exact zero_lt_one)).2 fun σ _ => ?_
      exact NNReal.coe_lt_coe.1 (by exact max_lt (hδ₂ σ.1 σ.2) zero_lt_one)
    exact_mod_cast this
  have hδle : ∀ ι i₀, δ₂ ι i₀ ≤ δm := fun ι i₀ => by
    have : (⟨max (δ₂ ι i₀) 0, le_max_right _ _⟩ : NNReal) ≤ δm :=
      Finset.le_sup (f := fun σ : Fin r × Fin M.n => (⟨max (δ₂ σ.1 σ.2) 0, le_max_right _ _⟩ : NNReal)) (Finset.mem_univ (ι, i₀))
    exact (le_max_left _ _).trans (by exact_mod_cast this)
  refine ⟨u₂, x₂, y₂, Mx, fun ι i₀ => l ^ (Mx - mm ι i₀) • p₀ ι i₀ + p₁ ι i₀, max δ δm,
    T₀ ∪ ⋃ σ : Fin r × Fin M.n, (fun W => (⟨σ.2, W⟩ : M.SpecialFibrePlace)) '' T₂ σ.1 σ.2, max_lt hδ hδm,
    hT₀.union (Set.finite_iUnion fun σ => (hT₂ σ.1 σ.2).image _), hL₂, ?_⟩
  intro i₀ W hW Q hQ ι D' hD'
  have hW₀ : (⟨i₀, W⟩ : M.SpecialFibrePlace) ∉ T₀ := fun h => hW (Or.inl h)
  have hW₂ : W ∉ T₂ ι i₀ := fun h => hW (Or.inr (Set.mem_iUnion.2 ⟨(ι, i₀), W, h, rfl⟩))
  obtain ⟨pt, hsupp, hnp⟩ := hR i₀ W hW₀ Q hQ ι D' hD'
  have hnp2 := hR₂ ι i₀ W hW₂ Q hQ _ ⟨D', pt, hD', hsupp, rfl, hnp⟩
  refine ⟨pt, fun Q' hQ' => np_of_radius_le (hsupp Q' hQ') (le_max_left _ _), ?_⟩
  have e : l ^ (Mx - mm ι i₀) • (l ^ mm ι i₀ • (D'.sum fun Q' n => n • pt Q') + p₀ ι i₀) + p₁ ι i₀ =
      l ^ Mx • (D'.sum fun Q' n => n • pt Q') + (l ^ (Mx - mm ι i₀) • p₀ ι i₀ + p₁ ι i₀) := by
    rw [smul_add, smul_smul, ← pow_add, Nat.sub_add_cancel (hk ι i₀), add_assoc]
  rw [← e]
  exact np_of_radius_le hnp2 ((hδle ι i₀).trans (le_max_right _ _))
end PadicSections.G.LocalCurveModels
