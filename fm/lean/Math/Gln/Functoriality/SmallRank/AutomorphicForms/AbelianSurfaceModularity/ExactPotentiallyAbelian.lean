import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.RankTwoSystems
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open PotentiallyAbelianModularity ExactModularityIrreducibleCase

theorem pacc (hJ : T.JordanHolderCharpoly) (hC : T.CliffordInducedFromType) (hP : T.CMTypeCharacterExact) (hF : T.UnramifiedAtLFiniteOrder) (h1 : T.M1c) (hS : T.ModularSumInductionExact) (hT : T.MTc)
    (hA : T.MAc) (hL : T.RationalProjTraceSoluble) (hR : T.RationalProjectiveTraces₂) (hI' : T.InducedUnipotentInertia) : T.PAc := by
  intro p l n _ ι
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r hr ho hw hp hc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hS p l 0 0 ι 1 ⊥ r r).1 rfl
  rcases hJ l n ⊥ r hr hn with hI | ⟨n₁, n₂, r₁, r₂, p₁, p₂, e, R₁, R₂, hch, hab⟩
  · exact irr_all hC hP hF h1 hS hT hA hL hR hI' p ι r hn hr hI ho hw hp hc
  · have hn4 : n ≤ 4 := by rcases hc with h | ⟨h, -⟩ <;> omega
    have hch' : ∀ g ∈ Gal ⊥, (r g).val.charpoly = (r₂ g).val.charpoly * (r₁ g).val.charpoly :=
      fun g hg => by rw [hch g hg, mul_comm]
    exact (hS p l n n₁ ι 1 ⊥ r r₁).2.1 n₂ r₂
      (ih n₁ (by omega) r₁ R₁ (or_l hch ho) (wt_l hch hw) (hab hp).1 (Or.inl (by omega)))
      (ih n₂ (by omega) r₂ R₂ (or_l hch' ho) (wt_l hch' hw) (hab hp).2 (Or.inl (by omega))) hch

theorem i3c (hO : T.SystemConsequencesHold) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) (hc : T.PotentiallyAbelianCriterion) (hP : T.PAc) : T.I3c := by
  rintro S p ok ⟨N, hN, hcm⟩
  have o2 := hO S ok
  obtain ⟨c, hc'⟩ := hs S N ∅ o2 hN
  obtain ⟨l, hl, hpl, -, -, hord, -⟩ := hc' p
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨⟨R, W⟩, hor⟩ := hd S l o2
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  refine ⟨l, inferInstance, ι, hpl.ne', hP p l 4 ι _ R (hor hord).1 W
    ((hc l 4 ⊥ _ R inferInstance).1 ⟨N, hN, fun g hg h hh => ?_⟩)
    (Or.inr ⟨rfl, insert l S.B, fun P hP hO φ hφ => ?_⟩)⟩
  · have := hcm l g hg.1 h hh.1
    simp only [up, ← map_mul, this]
  · have hlP : (l : Zb) ∉ P := hO l (Finset.mem_insert_self _ _) hl
    have off : Off S.B P := fun p hp => hO p (Finset.mem_insert_of_mem hp)
    have e := (ok.frob l P hP off hlP).2 φ hφ
    have u : (up (S.ρ l) φ).val = (S.ρ l φ).val.map (zq l) := rfl
    refine ⟨S.Q P, ?_⟩
    rw [u, Matrix.charpoly_map, e, Polynomial.map_map]
    congr 1

theorem fontaineMazur_ordinary_exact_zero (h : T.OrdinaryFontaineMazurDescent) : T.OrdinaryFontaineMazurAtPrime 0 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun l _ k k' _ ι s a b c d e f g hh i _ => ?_⟩
  obtain ⟨π, w, B, hB⟩ := hC l k k' ι s a b c d e f g hh i
  exact ⟨π, w, B, fun P hP o => hB P hP (o.resolve_right fun x => Nat.not_prime_zero x.1)⟩

open RankTwoSystemDeterminantField in
theorem exactModularityRankTwoSystem_of_hypotheses {p : ℕ} (hB : T.SystemBigImage) (hM : T.OrdinaryFontaineMazurAtPrime p) (hW : T.MWc) (hF : T.UnramifiedAtLFiniteOrder) (hC : T.PotentiallyAbelianCriterion) : T.ExactModularityRankTwoSystem p := by
  intro k M _ a d B hk hCf
  by_cases hex : ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l]), M2 k M a d B lam s
  swap
  · exact ⟨⊥, inferInstance, fun c => ⟨0, fun l _ lam s ι _ _ _ h _ => absurd ⟨l, _, lam, s, h⟩ hex⟩⟩
  obtain ⟨l₁, _, lam₁, s₁, h₁⟩ := hex
  obtain ⟨k', le, tr, sol, hd₁⟩ := cut hF hk h₁
  have : NumberField k' := { to_finiteDimensional := tr.1 }
  refine ⟨k', tr.1, fun c => ?_⟩
  by_cases dih : ∃ K, IsQuadraticExtensionFld k' K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k' P ≤ Gal K → ap k k' a d P = 0
  · obtain ⟨K, hK, B', h0⟩ := dih
    refine ⟨0, fun l _ lam s ι _ _ _ h _ => Or.inl ?_⟩
    refine (hC l 2 k (up s) (rp h) hk.1).2 rfl k' K (insert l (B ∪ B')) le hK fun P hP off nl φ f => ?_
    have m := (mb h le (det_all h₁ hd₁ h le)).frob P hP (fun p h h' => off p (by simp [h]) h') (off l (by simp) Fact.out)
    have e := m.2 φ f
    rw [h0 P hP (fun p h h' => off p (by simp [h]) h') nl, map_zero] at e
    rw [tr_up, show (s φ).val.trace = 0 from Subtype.ext e, map_zero]
  · obtain ⟨b, hb⟩ := hB k' M (ap k k' a d) B c tr (cf hCf le) dih
    obtain ⟨C, hC'⟩ := hM
    refine ⟨max b C, fun l _ lam s ι lb sp bd h hU => Or.inr ?_⟩
    have m := mb h le (det_all h₁ hd₁ h le)
    exact hW p l k ι s hk h.hom (wt hCf h) (hC' l k k' ι s (lt_of_le_of_lt (le_max_right _ _) lb) hk tr sol sp (rp h) m.det h.od
      (hb l lam s (lt_of_le_of_lt (le_max_left _ _) lb) sp bd m) hU)
end AbelianSurfaceModularity
