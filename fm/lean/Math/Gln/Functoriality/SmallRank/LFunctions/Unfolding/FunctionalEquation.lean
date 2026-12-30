import Gln.Functoriality.SmallRank.LFunctions.Unfolding.FunctionalEquationOnLine
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedVariables false
namespace SymplecticTransfer
open AdelicSymplecticBasics E8
theorem t32 : GammaRatioObligation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn P I L a b c d => gammaRatioProductOne_of_nonvanishing hn P I L a b c d
theorem tEq : TEq := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I L hL hU h31 h32 σ 𝒲 σ' 𝒲' h1 h2 h1' h2'
  classical
  have : Infinite (Pf F S0) := (S0.finite_toSet.infinite_compl).to_subtype
  have ev := (SphericalLaurentFactors.odd_ev ψ).and (h2.2.1.and h2'.2.1)
  let S := (eventually_cofinite.1 ev).toFinset
  have hS : ∀ v, v ∉ S ↔ OddUnram v.1 (ψ.loc v) ∧ (∃ W ∈ 𝒲 v, IsNormalizedSphericalSp W) ∧ ∃ W ∈ 𝒲' v, IsNormalizedSphericalSp W := fun v => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not]
  have sep := fun T (hT : S ⊆ T) => sep P I h1 h2 h1' h2' h31 h32 T fun v hv => (hS v).1 fun h => hv (hT h)
  have dat := fun v 𝔣 => exists_dat P L h1 h2 h1' h2' (v := v) 𝔣
  have hb : ∀ v, ∃ d : Dat n v, (d.Ok M 𝒲 𝒲' ∧ d.f.IsSupercuspidalFamily₂) ∧ d.f.β.r = 1 := fun v => by
    obtain ⟨𝔤, g1, g2⟩ := (I.loc v).2.2.2.1.2.2.2
    obtain ⟨d, rfl, hd⟩ := dat v 𝔤
    exact ⟨d, ⟨hd, g1⟩, g2⟩
  choose b b1 b2 using hb
  have ex : ∀ v (d : Dat n v), d.Ok M 𝒲 𝒲' ∧ d.f.IsSupercuspidalFamily₂ → ∃ c, ∀ z, d.A ℒ 𝒲 𝒲' z = c * d.B ℒ 𝒲 𝒲' z := fun v d hd => by
    obtain ⟨u, hu⟩ := exists_ne v
    obtain ⟨c, hc, -⟩ := sep (insert v (insert u S)) (fun _ h => by simp [h]) (Function.update b v d)
      (fun w => by
        by_cases h : w = v
        · subst h; rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact b1 w)
      ⟨u, by simp, by rw [Function.update_of_ne hu]; exact b2 u⟩
    have := hc v (by simp)
    rw [Function.update_self] at this
    exact ⟨_, this⟩
  have sc : ∀ v 𝒱, IrrAdmFn 𝒱 → IsWhittakerSpace (ψ.loc v) 𝒱 → ∃ d : Dat n v, (d.Ok M 𝒲 𝒲' ∧ d.f.IsSupercuspidalFamily₂) ∧
      ∃ z, 𝒱 ≤ d.f.FamilyWhittakerModel (ψ.loc v) z := fun v 𝒱 a a' => by
    obtain ⟨𝔤, g, z, hz⟩ := (I.loc v).2.2.2.1.1 _ a
    obtain ⟨d, rfl, hd⟩ := dat v 𝔤
    exact ⟨d, ⟨hd, g⟩, z, (I.loc v).2.2.1 _ _ _ a a' hz⟩
  have mt : ∀ {v : Pf F S0} {𝒱 A B : Submodule ℂ (FnL n v.1)}, IrrAdmFn 𝒱 → 𝒱 ≤ A → 𝒱 ≤ B → A ⊓ B ≠ ⊥ :=
    fun h a b e => h.2.1 (le_bot_iff.1 (e ▸ le_inf a b))
  obtain ⟨c, c1, c2, c3⟩ := LocalFactorsTheory.compIndep (Pf F S0) (fun v => {x : ℂ × Prop // ∃ d : Dat n v,
      (d.Ok M 𝒲 𝒲' ∧ d.f.IsSupercuspidalFamily₂) ∧ (∀ z, d.A ℒ 𝒲 𝒲' z = x.1 * d.B ℒ 𝒲 𝒲' z) ∧ (x.2 → d.f.β.r = 1)})
    (fun _ x => x.1.2) (fun _ x => x.1.1) S
    (fun v => by
      obtain ⟨c, hc⟩ := ex v _ (b1 v)
      exact ⟨⟨(c, True), b v, b1 v, hc, fun _ => b2 v⟩, trivial⟩)
    (fun v hv => by
      obtain ⟨u, hu⟩ := exists_ne v
      have hv' : v ∉ insert u S := by simp [hv, hu.symm]
      obtain ⟨y, ρ, 𝒰, -, h𝒰, -, hs⟩ : (LocalParameterPoints ψ l (insert u S) fun w => (b w).f).Nonempty := by
        by_contra h
        exact one_ne_zero (h31 (insert u S) (fun w => (b w).f)
          (fun w hw => ((hS w).1 fun h => hw (Finset.mem_insert_of_mem h)).1) (fun w => (b1 w).2)
          ⟨⟨u, by simp⟩, b2 u⟩ 1 fun y hy => absurd ⟨y, hy⟩ h)
      obtain ⟨W, hW, w1, w2⟩ := hs v hv'
      obtain ⟨𝔤, g, z, hz⟩ := (I.loc v).2.2.2.1.2.1 _ (h𝒰.1 v).1 ⟨W, hW, fun e => by simp [e] at w1, w2⟩
      obtain ⟨e, rfl, he⟩ := dat v 𝔤
      obtain ⟨d, hd, z', hz'⟩ := sc v _ (h𝒰.1 v).1 (h𝒰.1 v).2
      obtain ⟨c, hc⟩ := ex v d hd
      have g' := (hS v).1 hv
      exact ⟨⟨(c, False), d, hd, hc, False.elim⟩, uniq P I hL h1 h2 h1' h2' he hd.1
        (mt (h𝒰.1 v).1 ((I.loc v).2.2.1 _ _ _ (h𝒰.1 v).1 (h𝒰.1 v).2 hz) hz') hc
        (unr_one P L h1 h2 h1' h2' hU he ⟨g'.1, g⟩ g'.2.1 g'.2.2)⟩)
    (fun T hT x ⟨u, hu, hx⟩ => by
      choose d d1 d2 d3 using fun v => (x v).2
      obtain ⟨c, e1, e2⟩ := sep T hT d d1 ⟨u, hu, d3 u hx⟩
      rw [← e2]
      refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨𝒱, a, a'⟩ := (I.loc v).2.2.2.1.2.2.1 (d v).f 0
      exact uniq P I hL h1 h2 h1' h2' (d1 v).1 (d1 v).1 (mt a a' a') (d2 v) (e1 v hv))
  refine ⟨c, fun v => ?_, fun v a b b' => c2 v ((hS v).2 ⟨a, b, b'⟩), ?_, fun v 𝔣 Λ a b a' b' hΛ hG hG' z => ?_⟩
  · by_cases hv : v ∈ S
    · exact Finset.prod_ne_zero_iff.1 (c3 ▸ one_ne_zero) v hv
    · rw [c2 v hv]; exact one_ne_zero
  · rw [← c3]
    exact finprod_eq_prod_of_mulSupport_subset _ fun v hv => by_contra fun h => hv (c2 v h)
  · obtain ⟨𝒱, v1, v2⟩ := (I.loc v).2.2.2.1.2.2.1 𝔣 z
    obtain ⟨d, hd, z', hz'⟩ := sc v 𝒱 v1 fun W hW => Fam.isWhittakerFunctionGL_of_mem_WM (v2 hW)
    obtain ⟨c', hc⟩ := ex v d hd
    have := transfer P I hL h1 h2 h1' h2' (d := ⟨𝔣, Λ, a, b, a', b'⟩) ⟨hΛ, hG, hG'⟩ hd.1 (mt v1 v2 hz') hc 0
    rw [← c1 v ⟨(c', False), d, hd, hc, False.elim⟩, mul_assoc c']
    simp only [add_zero] at this
    exact this
end SymplecticTransfer
