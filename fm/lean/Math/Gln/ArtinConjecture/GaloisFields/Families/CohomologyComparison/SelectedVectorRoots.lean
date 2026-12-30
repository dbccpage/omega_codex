import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Line
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped Classical Matrix
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SelectedLineOperators
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f43
variable {x : LocalCorrespondence.LF} {n : ℕ} {p : ℕ} [Fact p.Prime]

theorem genEigenvalue_unique {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) {a b : ℂ} {v : V} (hv : v ≠ 0)
    (ha : GEv (⇑T) a v) (hb : GEv (⇑T) b v) : a = b := by
  by_contra h
  have hm : ∀ c, GEv (⇑T) c v → v ∈ T.maxGenEigenspace c := by
    rintro c ⟨m, hm⟩
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩
    rw [Module.End.pow_apply]
    exact hm
  have hd : Disjoint (T.maxGenEigenspace a) (T.maxGenEigenspace b) := T.disjoint_genEigenspace h ⊤ ⊤
  exact hv (Submodule.disjoint_def.1 hd v (hm a ha) (hm b hb))

theorem selectedVector_eigenvalues_eq_esymm {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (h4 : L4) (h41 : InvertiblePartIsoJacquet)
    {σ : LocalCorrespondence.Irr x n} (hg : σ.Generic) {ι : Ql p ≃+* ℂ} {i : ℕ} (hi : i = n - i + 1) (hin : i ≤ n) {ϖ : x.Kˣ}
    {χ : x.K →*₀ ℂ} (hχ : IsChi 1 ϖ χ) {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ) {v : σ.V} (hv0 : v ≠ 0)
    (hv : v ∈ SelectedSpanningSet σ ι i ϖ χ) :
    ∃ (cp cm : ℕ → ℂ) (α : Fin i → ℂ) (β : Fin (n - i) → ℂ), cp 0 = 1 ∧ cm 0 = 1 ∧
      (∀ j, 1 ≤ j → j ≤ i → GEv (hkJ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) (cp j) v) ∧
      GEv (centralBlockOperator σ i ϖ) (cp i) v ∧ cp i ≠ 0 ∧
      (∀ j, 1 ≤ j → j ≤ n - i → GEv (hkJ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ * ArtinGalois.CyclicBaseChangeInputs.lm i j ϖ)) (cp i * cm j) v) ∧
      (∀ k, ‖ι.symm (α k) - 1‖ < 1) ∧ (∀ k, ‖ι.symm (β k) + 1‖ < 1) ∧
      (∀ j ≤ i, (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eP (n - i) j : ℝ) : ℂ) * cp j = (-1 : ℂ) ^ j * (Finset.univ.val.map α).esymm j) ∧
      (∀ j ≤ n - i, (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eM j : ℝ) : ℂ) * cm j = (-1 : ℂ) ^ j * (Finset.univ.val.map β).esymm j) ∧
      ((r x n σ).ρ Φ).charpoly.roots = Finset.univ.val.map α + Finset.univ.val.map β := by
  obtain ⟨F1, F2, F3⟩ := h41 x n i 1 σ hg hin le_rfl ϖ χ hχ
  obtain ⟨hE, cp, cm, ⟨α, hα, hα'⟩, ⟨β, hβ, hβ'⟩, hp, ⟨cz, hz, hG, hm⟩, h0, h0'⟩ := hv
  have hα0 : ∀ k, ‖ι.symm (α k) - 1‖ < 1 := fun k => by simpa using hα k
  have hβ0 : ∀ k, ‖ι.symm (β k) + 1‖ < 1 := fun k => by simpa using hβ k
  let A : Fin i → x.K →*₀ ℂ := fun k => unr (Units.mk0 (α k) (cong_ne_zero ι (hα0 k)))
  let B : Fin (n - i) → x.K →*₀ ℂ := fun k => ram χ (Units.mk0 (β k) (cong_ne_zero' ι (hβ0 k)))
  have hA : ∀ k, A k (ϖ : x.K) = α k := fun k => unr_unif _ hχ.1
  have hB : ∀ k, B k (ϖ : x.K) = β k := fun k => ram_unif _ hχ.1 hχ.2.1
  have vA : uniformizerValueMultiset ϖ A = Finset.univ.val.map α := Multiset.map_congr rfl fun k _ => hA k
  have vB : uniformizerValueMultiset ϖ B = Finset.univ.val.map β := Multiset.map_congr rfl fun k _ => hB k
  have hiz : idx i (dg (n := n) ϖ (pz i)) = x.q ^ (i * (n - i)) := idx_lp le_rfl hin hχ.1
  have hidx : (idx i (dg (n := n) ϖ (pz i)) : ℂ) ≠ 0 := by
    rw [hiz, Nat.cast_pow]; exact pow_ne_zero _ (q_ne x)
  have hzi : cz = cp i := by
    have hM : IsBlockPositivePredicate (n := n) i (pz i) := isBlockPositivePredicate_central i
    have e : GEv (hkJ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) cz v := by
      rw [lp_eq, ← mul_div_cancel₀ cz hidx, J1 hχ le_rfl F1 F3 hE hM, ← (J2 hχ le_rfl F1 F3 hE _).2,
        mul_div_cancel₀ cz hidx]
      exact hG
    have hi1 : 1 ≤ i := by omega
    have e' := hp i hi1 le_rfl
    rw [lp_eq, show hkJ σ i χ (dg ϖ (pz i)) = ⇑(LeviHeckeOnRepresentation σ i χ hχ.1 (pz i)) from funext (heckeOperator_eq_leviHeckeOnRepresentation hχ.1 hM)] at e e'
    exact genEigenvalue_unique _ hv0 e e'
  subst hzi
  have hP : IsPair χ i A B := ⟨fun k u hu => unr_unit _ hu, fun k u hu => ram_unit χ _ hu⟩
  have hy : (Submodule.Quotient.mk v : Jac σ i) ∈ JacquetGenEigenspace σ ϖ χ i A B := by
    refine Submodule.subset_span ⟨?_, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← F2]; exact ⟨v, hE, rfl⟩
    · intro j hj1 hj
      have hM : IsBlockPositivePredicate (n := n) i (pz j) := fun a b ha hb hp' => by simp only [pz] at hp' ⊢; omega
      have := hp j hj1 hj
      rw [(eq_esymm_uniformizerValues_iff hi hj ϖ A (cp j)).1 (by rw [vA]; exact hα' j hj), lp_eq, ← Nat.cast_pow, ← idx_lp hj hin hχ.1,
        J1 hχ le_rfl F1 F3 hE hM] at this
      rw [lp_eq, show hkQ σ i χ (dg ϖ (pz j)) = ⇑(LeviHeckeOnJacquet σ i χ hχ.1 (pz j)) from funext (heckeOnJacquet_eq_leviHeckeOnJacquet hχ.1 _)]
      exact this
    · intro j hj1 hj
      rw [← (cm_iff hi hj ϖ B (cm j)).1 (by rw [vB]; exact hβ' j hj)]
      exact (J3 hχ le_rfl F1 F2 F3 hE (by omega) hz hG (cm j)).1 (hm j hj1 hj)
  have hne : JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hy
    exact hv0 (F1 hE (InvertibleEigenSubmodule σ i 1 ϖ χ hχ.1).zero_mem (by simpa using hy))
  have hS := (h4 a ε r hL x n i 1 σ hg hin le_rfl ϖ χ hχ A B hP).1 hne
  refine ⟨cp, cm, α, β, h0, h0', hp, hG, hz, hm, hα0, hβ0, hα', hβ', ?_⟩
  rw [supp_roots hΦ hS, vA, vB]

theorem filter_near_one_add_near_neg_one (hp : p ≠ 2) {ι : Ql p ≃+* ℂ} {M N : Multiset ℂ} (hM : ∀ z ∈ M, ‖ι.symm z - 1‖ < 1)
    (hN : ∀ z ∈ N, ‖ι.symm z + 1‖ < 1) :
    (M + N).filter (fun z => ‖ι.symm z - 1‖ < 1) = M ∧ (M + N).filter (fun z => ¬ ‖ι.symm z - 1‖ < 1) = N := by
  have h1 : M.filter (fun z => ‖ι.symm z - 1‖ < 1) = M := Multiset.filter_eq_self.2 hM
  have h2 : N.filter (fun z => ‖ι.symm z - 1‖ < 1) = 0 :=
    Multiset.filter_eq_nil.2 fun z hz h => cong_apart hp h (hN z hz) rfl
  have h3 : N.filter (fun z => ¬ ‖ι.symm z - 1‖ < 1) = N :=
    Multiset.filter_eq_self.2 fun z hz h => cong_apart hp h (hN z hz) rfl
  have h4 : M.filter (fun z => ¬ ‖ι.symm z - 1‖ < 1) = 0 :=
    Multiset.filter_eq_nil.2 fun z hz h => h (hM z hz)
  constructor
  · rw [Multiset.filter_add, h1, h2, add_zero]
  · rw [Multiset.filter_add, h3, h4, zero_add]

theorem prod_poly {R ι : Type} [CommRing R] (s : Finset ι) (a : ι → R) :
    (∑ j ∈ Finset.range (s.card + 1), monomial j ((-1) ^ j * (s.val.map a).esymm j)) =
      ∏ k ∈ s, (1 - Polynomial.C (a k) * X) := by
  have e : ∀ k ∈ s, 1 - Polynomial.C (a k) * X = Polynomial.C (-a k) * X + 1 := fun k _ => by rw [map_neg]; ring
  rw [Finset.prod_congr rfl e, Finset.prod_add, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.esymm_map_val, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_neg,
    (Finset.mem_powersetCard.1 ht).2, C_mul_X_pow_eq_monomial]

theorem selectedVector_set_eq {b : ℕ} (σ : LocalCorrespondence.Irr x (2 * b + 1)) (ι : Ql p ≃+* ℂ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) :
    SelectedSpanningSet σ ι (b + 1) ϖ χ = {v | v ∈ InvertiblePartEigenspace σ (b + 1) 1 ϖ χ ∧ ∃ cp cm : ℕ → ℂ,
      RootsCong ι (x.q : ℝ) (b + 1) (fun j => ((j : ℝ) * (j - 1) / 2 - j * b)) cp 1 ∧
      RootsCong ι (x.q : ℝ) b (fun j => ((j : ℝ) * (j + 1) / 2)) cm (-1) ∧
      (∀ j, 1 ≤ j → j ≤ b + 1 → GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) (cp j) v) ∧
      (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ (b + 1) ϖ) cz v ∧ ∀ j, 1 ≤ j → j ≤ b →
        GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp (b + 1) ϖ * ArtinGalois.CyclicBaseChangeInputs.lm (b + 1) j ϖ)) (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1} := by
  have hb : 2 * b + 1 - (b + 1) = b := by omega
  unfold SelectedSpanningSet
  rw [hb]
  rfl

theorem selectedVector_eigenvalues_two_blocks {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (h4 : L4) (h41 : InvertiblePartIsoJacquet) {b : ℕ}
    {σ : LocalCorrespondence.Irr x (2 * b + 1)} (hg : σ.Generic) {ι : Ql p ≃+* ℂ} (Φ : x.W) {χ : x.K →*₀ ℂ}
    (hχ : IsChi 1 (a x Φ) χ) {v : σ.V} (hv0 : v ≠ 0) (hv : v ∈ SelectedSpanningSet σ ι (b + 1) (a x Φ) χ) :
    ∃ (cp cm : ℕ → ℂ) (α : Fin (b + 1) → ℂ) (β : Fin b → ℂ), cp 0 = 1 ∧ cm 0 = 1 ∧
      (∀ j, 1 ≤ j → j ≤ b + 1 → GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp j (a x Φ))) (cp j) v) ∧
      GEv (centralBlockOperator σ (b + 1) (a x Φ)) (cp (b + 1)) v ∧ cp (b + 1) ≠ 0 ∧
      (∀ j, 1 ≤ j → j ≤ b →
        GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp (b + 1) (a x Φ) * ArtinGalois.CyclicBaseChangeInputs.lm (b + 1) j (a x Φ))) (cp (b + 1) * cm j) v) ∧
      (∀ k, ‖ι.symm (α k) - 1‖ < 1) ∧ (∀ k, ‖ι.symm (β k) + 1‖ < 1) ∧
      (∀ j ≤ b + 1, (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eP b j : ℝ) : ℂ) * cp j = (-1 : ℂ) ^ j * (Finset.univ.val.map α).esymm j) ∧
      (∀ j ≤ b, (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eM j : ℝ) : ℂ) * cm j = (-1 : ℂ) ^ j * (Finset.univ.val.map β).esymm j) ∧
      ((r x (2 * b + 1) σ).ρ Φ).charpoly.roots = Finset.univ.val.map α + Finset.univ.val.map β := by
  have h := selectedVector_eigenvalues_eq_esymm (n := 2 * b + 1) (i := b + 1) (ϖ := a x Φ) (Φ := Φ) hL h4 h41 hg (by omega) (by omega) hχ rfl hv0 hv
  rw [show 2 * b + 1 - (b + 1) = b by omega] at h
  exact h

theorem esymm_map {κ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : Finset κ) (g : κ → R) (j : ℕ) :
    φ ((s.val.map g).esymm j) = (s.val.map (fun k => φ (g k))).esymm j := by
  simp only [Finset.esymm_map_val, map_sum, map_prod]

theorem split_polys (hp : p ≠ 2) (ι : Ql p ≃+* ℂ) {N b : ℕ} (g : Fin N → ℂ)
    (hgood : ∀ j : Fin N, ‖ι.symm (g j) - (if j.val < b + 1 then 1 else -1)‖ < 1)
    {α : Fin (b + 1) → ℂ} {β : Fin b → ℂ} (hα : ∀ k, ‖ι.symm (α k) - 1‖ < 1) (hβ : ∀ k, ‖ι.symm (β k) + 1‖ < 1)
    (hr : Finset.univ.val.map g = Finset.univ.val.map α + Finset.univ.val.map β) :
    (∑ j ∈ Finset.range (b + 2), monomial j (ι.symm ((-1) ^ j * (Finset.univ.val.map α).esymm j))) =
      (∏ j : Fin N with j.val < b + 1, (1 - Polynomial.C (ι.symm (g j)) * X)) ∧
    (∑ j ∈ Finset.range (b + 1), monomial j (ι.symm ((-1) ^ j * (Finset.univ.val.map β).esymm j))) =
      (∏ j : Fin N with b + 1 ≤ j.val, (1 - Polynomial.C (ι.symm (g j)) * X)) := by
  have hiff : ∀ j : Fin N, (‖ι.symm (g j) - 1‖ < 1) ↔ j.val < b + 1 := by
    intro j
    have h := hgood j
    refine ⟨fun h1 => ?_, fun hj => by rwa [if_pos hj] at h⟩
    by_contra hj
    rw [if_neg hj, sub_neg_eq_add] at h
    exact cong_apart hp h1 h rfl
  obtain ⟨f1, f2⟩ := filter_near_one_add_near_neg_one hp (ι := ι) (M := Finset.univ.val.map α) (N := Finset.univ.val.map β)
    (by intro z hz; obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz; exact hα k)
    (by intro z hz; obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz; exact hβ k)
  rw [← hr, Multiset.filter_map] at f1 f2
  have e1 : (Finset.univ.filter fun j : Fin N => j.val < b + 1).val.map g = Finset.univ.val.map α := by
    rw [← f1, Finset.filter_val]
    exact congrArg _ (Multiset.filter_congr fun j _ => (hiff j).symm)
  have e2 : (Finset.univ.filter fun j : Fin N => b + 1 ≤ j.val).val.map g = Finset.univ.val.map β := by
    rw [← f2, Finset.filter_val]
    exact congrArg _ (Multiset.filter_congr fun j _ => (not_lt.symm.trans (not_congr (hiff j).symm)))
  have c1 : (Finset.univ.filter fun j : Fin N => j.val < b + 1).card = b + 1 := by
    rw [Finset.card_def, ← Multiset.card_map g, e1, Multiset.card_map]; exact Finset.card_fin _
  have c2 : (Finset.univ.filter fun j : Fin N => b + 1 ≤ j.val).card = b := by
    rw [Finset.card_def, ← Multiset.card_map g, e2, Multiset.card_map]; exact Finset.card_fin _
  constructor
  · rw [← prod_poly, c1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e1, map_mul, map_pow, map_neg, map_one]
    exact congrArg _ (congrArg _ (esymm_map ι.symm.toRingHom _ g j))
  · rw [← prod_poly, c2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e2, map_mul, map_pow, map_neg, map_one]
    exact congrArg _ (congrArg _ (esymm_map ι.symm.toRingHom _ g j))

end ArtinGaloisProofs.SelectedLineOperators
end
