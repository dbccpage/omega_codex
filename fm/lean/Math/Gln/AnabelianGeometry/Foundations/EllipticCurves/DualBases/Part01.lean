import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.Nonvanishing
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Evaluation
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem U3_of (h0 : M0) (h3 : M3) (hB1 : B1) (h2 : E2) (hx : M3x) : U3 := by
  intro l _ Ω κ F _ _ _ _ b M k τ a ε T hAc hS hT
  have hl : l.Prime := Fact.out
  have hκ : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨hch, hfb, -⟩ := (h0 l Ω F).2 κ b
  obtain ⟨m, hm⟩ := hx l Ω κ F b M
  have hbad := (h3 l Ω κ F b M).1
  have hTi : ∀ i, {W : HPlace κ (M.Fb i) | (⟨i, W⟩ : M.SpecialFibrePlace) ∈ T ∪ {w | ¬ M.Gd w}}.Finite := fun i =>
    Set.Finite.preimage (f := Sigma.mk (β := fun j => HPlace κ (M.Fb j)) i) (Set.injOn_of_injective sigma_mk_injective) (hT.union hbad)
  have hX : ∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) κ (M.Fb i) := by
    intro i
    refine ⟨hl, hch, hκ, hfb, hκ, (M.rd i).1, (M.rd i).1, ⟨?_, ?_⟩, fun c => rfl⟩
    · rw [eq_top_iff]
      intro x _
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
    · intro s hs
      exact hs
  have hB : ∀ i, ∃ (n : ℕ) (u u' : Fin n → PtL a (M.Fb i)) (N : ℕ), IsDualBasisOfMaps a Set.univ Set.univ u u' N ∧
      ∀ s, ∃ x y : M.Fb i, HasAffineCoordinates₂ (u s) (x ^ l ^ m) (y ^ l ^ m) ∧ ∀ W ∈ (hTi i).toFinset, ArtinSchreierPicard.Val W x 0 ∧ ArtinSchreierPicard.Val W y 0 := by
    intro i
    obtain ⟨n, u, u', N, hD, hc⟩ := hB1 l κ (M.Fb i) κ (M.Fb i) (hX i) a ε hS (hTi i).toFinset m
      (fun W _ h => W.2.2 (eq_top_iff.2 fun z _ => by
        have hz : z ∈ W.1.comap (algebraMap (M.Fb i) (M.Fb i)) := by rw [h]; exact ValuationSubring.mem_top z
        simpa using hz))
    have e1 : Set.range (algebraMap κ κ) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
    have e2 : Set.range (algebraMap (M.Fb i) (M.Fb i)) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
    rw [e1, e2] at hD
    exact ⟨n, u, u', N, hD, fun s => by obtain ⟨x, y, hc, -, -, hv⟩ := hc s; exact ⟨x, y, hc, hv⟩⟩
  choose n u u' N hD hc using hB
  choose X Y hco hval using hc
  have hF : ∀ i, IsFunField κ (M.Fb i) := fun i => (M.rd i).1
  set T' : Set M.SpecialFibrePlace := {w | ∃ s, X w.1 s ^ l ^ m ∉ w.2.1 ∨ Y w.1 s ^ l ^ m ∉ w.2.1} with hT'
  have hT'f : T'.Finite := by
    refine Set.Finite.subset (Set.finite_iUnion fun i => Set.finite_iUnion fun s =>
      ((APEv.pole_fin (hF i) (X i s ^ l ^ m)).union (APEv.pole_fin (hF i) (Y i s ^ l ^ m))).image
        (Sigma.mk (β := fun j => HPlace κ (M.Fb j)) i)) ?_
    rintro ⟨i, W⟩ ⟨s, hs⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨s, ⟨W, hs, rfl⟩⟩⟩
  have hmem : ∀ i W, (⟨i, W⟩ : M.SpecialFibrePlace) ∈ T ∪ {w | ¬ M.Gd w} → ∀ s, W.1.valuation (X i s) < 1 ∧ W.1.valuation (Y i s) < 1 := by
    intro i W hW s
    have hv := hval i s W ((hTi i).mem_toFinset.2 hW)
    simp only [ArtinSchreierPicard.Val, PadicSections.V.IsValueAtPlace, map_zero, sub_zero] at hv
    exact hv
  refine ⟨T', hT'f, Set.disjoint_left.2 ?_, ?_⟩
  · rintro ⟨i, W⟩ hw ⟨s, hs⟩
    obtain ⟨h1, h2'⟩ := hmem i W (Or.inl hw) s
    rcases hs with hs | hs
    · exact hs (W.1.pow_mem ((W.1.valuation_le_one_iff _).1 h1.le) _)
    · exact hs (W.1.pow_mem ((W.1.valuation_le_one_iff _).1 h2'.le) _)
  intro t h ht
  have key : ∀ i (z : M.Fb i), (∀ W : HPlace κ (M.Fb i), M.red i t ∈ W.1 → z ^ l ^ m ∈ W.1) →
      (∀ W : HPlace κ (M.Fb i), ¬ M.Gd ⟨i, W⟩ → W.1.valuation z < 1) →
      ∃ x ∈ IntegralOverChart b t, ∀ j, M.red j x = Pi.single i (z ^ l ^ m) j := by
    intro i z hz1 hz2
    apply hm t h.2.2.2
    rintro ⟨j, W⟩ hred
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same]
      refine ⟨hz1 W hred, fun hg s' hs' => ?_⟩
      have hzs : W.1.valuation z ≤ W.1.valuation s' := hs'.2 z (hz2 W hg)
      calc W.1.valuation (z ^ l ^ m) = W.1.valuation z ^ l ^ m := map_pow _ _ _
        _ ≤ W.1.valuation s' ^ l ^ m := pow_le_pow_left' hzs _
        _ ≤ W.1.valuation s' ^ m := pow_le_pow_right_of_le_one' hs'.1.le (Nat.lt_pow_self hl.one_lt).le
    · simp only [Pi.single_eq_of_ne hj]
      exact ⟨W.1.zero_mem, fun _ _ _ => by simp⟩
  set Nt := ∏ j, N j with hNt
  set c : Fin M.n → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, N j with hcdef
  have hcN : ∀ i, c i * N i = Nt := fun i => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hcpos : ∀ i, 0 < c i := fun i => Finset.prod_pos fun j _ => (hD j).1
  have hDs : ∀ i, IsDualBasisOfMaps a Set.univ Set.univ (u i) (fun s => c i • u' i s) Nt := fun i => by
    rw [← hcN i]; exact isDualBasisOfMaps_smul h2 (hF i) hS.1 (hD i) (c i) (hcpos i)
  have hx4 : ∀ i (s : Fin (n i)), ∃ x : Fin 4 → F, x 0 ∈ IntegralOverChart b t ∧ x 1 ∈ IntegralOverChart b t ∧ HasAffineCoordinates₂ (u i s) (M.red i (x 0)) (M.red i (x 1)) ∧
      HasAffineCoordinates₂ (c i • u' i s) (M.red i (x 2)) (M.red i (x 3)) ∧ ∀ i' ≠ i, M.red i' (x 0) = 0 ∧ M.red i' (x 1) = 0 := by
    intro i s
    have p1 : ∀ W : HPlace κ (M.Fb i), M.red i t ∈ W.1 → X i s ^ l ^ m ∈ W.1 ∧ Y i s ^ l ^ m ∈ W.1 := fun W hr => by
      by_contra hn
      rw [not_and_or] at hn
      exact ht ⟨i, W⟩ ⟨s, hn⟩ hr
    obtain ⟨x0, hx0, hr0⟩ := key i (X i s) (fun W hr => (p1 W hr).1) (fun W hg => (hmem i W (Or.inr hg) s).1)
    obtain ⟨x1, hx1, hr1⟩ := key i (Y i s) (fun W hr => (p1 W hr).2) (fun W hg => (hmem i W (Or.inr hg) s).2)
    obtain ⟨p, q, hpq⟩ := exists_coords_of_ne_zero (isDualBasisOfMaps_dual_ne_zero hl hS h2 (hF i) (hDs i) s)
    obtain ⟨⟨z2, hz2⟩, e2⟩ := (M.rd i).2.2.1 p
    obtain ⟨⟨z3, hz3⟩, e3⟩ := (M.rd i).2.2.1 q
    have r2 : M.red i z2 = p := by simp only [GaussModel.red, dif_pos hz2]; exact e2
    have r3 : M.red i z3 = q := by simp only [GaussModel.red, dif_pos hz3]; exact e3
    refine ⟨![x0, x1, z2, z3], hx0, hx1, ?_, ?_, fun i' hi' => ⟨?_, ?_⟩⟩
    · show HasAffineCoordinates₂ (u i s) (M.red i x0) (M.red i x1)
      rw [hr0, hr1]; simp only [Pi.single_eq_same]; exact hco i s
    · show HasAffineCoordinates₂ (c i • u' i s) (M.red i z2) (M.red i z3)
      rw [r2, r3]; exact hpq
    · show M.red i' x0 = 0
      rw [hr0, Pi.single_eq_of_ne hi']
    · show M.red i' x1 = 0
      rw [hr1, Pi.single_eq_of_ne hi']
  choose x hxI0 hxI1 hxc hxc' hxz using hx4
  obtain ⟨k₀, hk₀⟩ := exists_field_forall_of_eventually (ι := (Σ i, Fin (n i)) × Fin 4)
    (fun p σ => (τ σ).σ (x p.1.1 p.1.2 p.2) = x p.1.1 p.1.2 p.2) (fun p => hAc.smooth₅ _)
  exact ⟨n, u, fun i s => c i • u' i s, Nt, k₀, fun k' hk' i => ⟨hDs i, fun s => ⟨x i s, hxI0 i s, hxI1 i s,
    fun σ hσ q => hk₀ k' hk' σ hσ ⟨⟨i, s⟩, q⟩, hxc i s, hxc' i s, hxz i s⟩⟩⟩
end PadicSections.G.LocalCurveModels
