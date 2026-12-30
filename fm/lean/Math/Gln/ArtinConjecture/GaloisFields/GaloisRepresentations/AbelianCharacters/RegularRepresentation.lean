import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.GaloisCharacters
set_option autoImplicit false
open NumberField
open scoped Classical Matrix
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.CyclicStepCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat Qb)

theorem charpoly_roots_of_involution {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (h : M * M = 1) :
    M.charpoly.roots.card = d ∧ M.charpoly.roots.sum = M.trace ∧ ∀ z ∈ M.charpoly.roots, z = 1 ∨ z = -1 := by
  refine ⟨?_, (Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)).symm, fun z hz => ?_⟩
  · rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · rw [Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly] at hz
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
    have hMv : M *ᵥ v = z • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      rw [← hv, Matrix.scalar_apply]
      funext i; rw [Matrix.mulVec_diagonal]; rfl
    have h2 : (z * z) • v = v := by
      have e : M *ᵥ (M *ᵥ v) = M *ᵥ (z • v) := by rw [hMv]
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.mulVec_smul, hMv, smul_smul] at e
      exact e.symm
    have h3 : (z * z - 1) • v = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact mul_self_eq_one_iff.1 (sub_eq_zero.1 h4)
    · exact absurd h4 hv0

theorem eq_replicate_count_add_replicate (s : Multiset ℂ) (hs : ∀ z ∈ s, z = 1 ∨ z = -1) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.filter (fun z => ¬ z = 1)).card (-1) := by
  conv_lhs => rw [← Multiset.filter_add_not (fun z => z = 1) s]
  rw [Multiset.filter_eq']
  congr 1
  refine Multiset.eq_replicate.2 ⟨rfl, fun b hb => ?_⟩
  obtain ⟨hb1, hb2⟩ := Multiset.mem_filter.1 hb
  exact (hs b hb1).resolve_left hb2

theorem multiset_sign_eq_of_card_eq_of_sum_eq {s t : Multiset ℂ} (hs : ∀ z ∈ s, z = 1 ∨ z = -1) (ht : ∀ z ∈ t, z = 1 ∨ z = -1)
    (hc : s.card = t.card) (hsum : s.sum = t.sum) : s = t := by
  rw [eq_replicate_count_add_replicate s hs, eq_replicate_count_add_replicate t ht] at hc hsum ⊢
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul,
    mul_one, mul_neg] at hc hsum
  have e1 : ((s.count 1 : ℕ) : ℂ) = (t.count 1 : ℕ) := by
    have hc' : ((s.count 1 : ℕ) : ℂ) + ((s.filter fun z => ¬ z = 1).card : ℕ) =
        ((t.count 1 : ℕ) : ℂ) + ((t.filter fun z => ¬ z = 1).card : ℕ) := by exact_mod_cast hc
    linear_combination (hc' + hsum) / 2
  have e1' : s.count 1 = t.count 1 := by exact_mod_cast e1
  rw [e1'] at hc ⊢
  rw [Nat.add_left_cancel hc]

theorem img_gal {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) {w : (lf v).W}
    {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsWeilGroupImage i w g) : g ∈ F.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply i.injective
  rw [hg x]
  have e : i x = _ := hi ⟨x, hx⟩
  rw [e]
  exact w.1.1.commutes _

theorem cc_one {c : AbsGaloisRat} {j : Qb →+* ℂ} (hjc : ∀ z, j (c z) = star (j z)) : c * c = 1 := by
  refine AlgEquiv.ext fun z => j.injective ?_
  show j (c (c z)) = j z
  rw [hjc, hjc, star_star]

theorem rep_one {F : Fld} {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) : ρ 1 = 1 := by
  have h := hρ.1 1 (DworkFamily.St.Gal F).one_mem 1 (DworkFamily.St.Gal F).one_mem
  rw [one_mul] at h
  exact mul_left_cancel (a := ρ 1) (by rw [mul_one]; exact h.symm)

theorem rep_sq {F : Fld} {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) {c : AbsGaloisRat} (hc : c ∈ DworkFamily.St.Gal F)
    (h2 : c * c = 1) : (ρ c).val * (ρ c).val = 1 := by
  rw [← Units.val_mul, ← hρ.1 c hc c hc, h2, rep_one hρ, Units.val_one]

theorem sum_artin {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hC : Comp) (hX : OpsEx)
    (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {F : Fld} [NumberField F] {d : ℕ} (α : Fin d → RamanujanSelberg.Form F) (ρ : Fin d → AbsGaloisRat → GL (Fin 1) ℂ)
    (B : Fin d → Fam F) (hρ : ∀ j, ArtinRep F (ρ j)) (hB : ∀ j, OfArtin F (ρ j) (B j))
    (hα : ∀ j, OfForm r (α j) (B j)) {n : ℕ} (ρ₀ : AbsGaloisRat → GL (Fin n) ℂ) (hnd : n = d) (hρ₀ : ArtinRep F ρ₀)
    (htr : ∀ g ∈ DworkFamily.St.Gal F, (ρ₀ g).val.trace = ∑ j, (ρ j g).val.trace)
    {X : Fam F} (hXS : OfSum r ⟨d, α, fun _ => 0⟩ X) : OfArtin F ρ₀ X := by
  obtain ⟨-, -, hX3, -, -, hX6⟩ := hX a ε r hL F F
  have hsph : ∀ j, Sph (α j).φ := fun j => ArtinGaloisProofs.InducedCharacterIsobaricSum.sph_of (hα j)
  have hS : (⟨d, α, fun _ => 0⟩ : RamanujanSelberg.RealIsobaricSum F).Unitary := fun _ => rfl
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.sum_form hL hC hX hR hS hXS B hα
  have hn1 : ∀ j, (α j).n = 1 := fun j => by
    obtain ⟨h, -⟩ := hα j
    exact h.trans (hB j).1
  have hXn : X.n = n := by
    rw [((hC a ε r hL F _ hsph).2 X hXS).1, hnd]
    show ∑ j, (α j).n = d
    simp [hn1]
  obtain ⟨θ, hθ, hf, -, -⟩ := hXS
  refine ⟨hXn, fun v i hi => ⟨?_, fun w g hg => ?_⟩, fun w hw c j hcF hjc hjw => ?_, fun w hw => ?_⟩
  · refine ArtinGaloisProofs.CyclicStepCharacters.sum_N (hf v) fun k => ?_
    have hBS : OfSum r (single (α k)) (B k) := (hX6 (α k) (B k)).2 (hα k)
    have hθS : OfSum r (single (α k)) (θ k) := (hX6 (α k) (θ k)).2 (hθ k)
    obtain ⟨-, hh, hiso⟩ := ((hC a ε r hL F (single (α k)) fun _ => hsph k).2 (B k) hBS).2.2.2 (θ k) hθS
    exact (iso_cast_N hh _ _ (hiso v) ((hB k).2.1 v i hi).1).1
  · rw [h1 v, Finset.sum_apply, htr g (img_gal hi hg)]
    exact Finset.sum_congr rfl fun k _ => ((hB k).2.1 v i hi).2 w g hg
  · rw [h2 w hw]
    have e1 : ∀ k, (B k).re w hw = ((ρ k c).val.charpoly.roots).map
        (fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))) := fun k => (hB k).2.2.1 w hw c j hcF hjc hjw
    simp only [e1]
    have e2 : ∀ (s : Fin d → Multiset ℂ) (f : ℂ → SymmetricPowerDeduction.RI × ℝ), ∑ k, (s k).map f = (∑ k, s k).map f :=
      fun s f => (map_sum (Multiset.mapAddMonoidHom f) s Finset.univ).symm
    rw [e2]
    congr 1
    have hcc := cc_one hjc
    have P0 := charpoly_roots_of_involution _ (rep_sq hρ₀ hcF hcc)
    have Pk := fun k => charpoly_roots_of_involution _ (rep_sq (hρ k) hcF hcc)
    refine multiset_sign_eq_of_card_eq_of_sum_eq (fun z hz => ?_) P0.2.2 ?_ ?_
    · obtain ⟨k, -, hk⟩ := Multiset.mem_sum.1 hz
      exact (Pk k).2.2 z hk
    · rw [Multiset.card_sum, P0.1, hnd]
      simp [fun k => (Pk k).1]
    · rw [P0.2.1, htr c hcF, Multiset.sum_sum]
      exact Finset.sum_congr rfl fun k _ => (Pk k).2.1
  · rw [h3 w hw]
    simp only [fun k => (hB k).2.2.2 w hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Multiset.nsmul_replicate,
      mul_one, hnd]

end ArtinGaloisProofs.CyclicStepCharacters
