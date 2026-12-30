import Gln.Functoriality.Statements.NumberFields.Places.GaloisAction
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.InducedFamilyMackeyFormula
set_option linter.unusedSectionVars false
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem induction_iso_of_isGaloisConjugate (L1 : BaseChangeSatakeIdentities F K) (σ : Gal(K/F)) (b b' : Fam K) (h : IsGaloisConjugate σ b b') : Iso (automorphicInductionSatake F b) (automorphicInductionSatake F b') := by
  rw [conj_iff] at h
  have hd := L1.down _ h
  unfold Iso
  filter_upwards [hd] with v hv
  unfold automorphicInductionSatake
  symm
  apply finsum_mem_eq_of_bijOn (act σ)
  · refine ⟨fun w hw => ?_, (act_inj σ).injOn, fun w hw => ⟨act σ⁻¹ w, ?_, act_act_inv σ w⟩⟩
    · simp only [Set.mem_ofPred_eq] at hw ⊢; rw [under_act, hw]
    · simp only [Set.mem_ofPred_eq] at hw ⊢; rw [under_act, hw]
  · intro w hw
    rw [← hv w hw, deg_act]

theorem nth_map (f : ℕ) (hf : 0 < f) (z : ℂ) :
    (Polynomial.nthRoots f z).map (· ^ f) = Multiset.replicate f z := by
  rw [Multiset.eq_replicate]
  constructor
  · rw [Multiset.card_map, Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree,
      Polynomial.natDegree_X_pow_sub_C]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact (Polynomial.mem_nthRoots hf).1 hy

theorem bind_nth (m : Multiset ℂ) (f : ℕ) (hf : 0 < f) :
    (m.bind (Polynomial.nthRoots f)).map (· ^ f) = f • m := by
  rw [Multiset.map_bind]
  simp only [nth_map f hf]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, ih, ← Multiset.singleton_add, nsmul_add, Multiset.nsmul_singleton]


theorem stab_card (hG : IsGalois F K) (w : Pl K) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    (Finset.univ.filter fun τ : Gal(K/F) => act τ w = w).card = w.asIdeal.inertiaDeg (𝓞 F) := by
  have := hG
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have h1 := Ideal.card_stabilizer_eq (G := Gal(K/F)) (w.under (𝓞 F)).asIdeal w.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(K/F),
    Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K/F), he, one_mul] at h1
  rw [← h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff,
    HeightOneSpectrum.ext_iff, act_asIdeal]

theorem fib_card (σ0 : Gal(K/F)) (w : Pl K) :
    (Finset.univ.filter fun σ : Gal(K/F) => act σ w = act σ0 w).card =
    (Finset.univ.filter fun τ : Gal(K/F) => act τ w = w).card := by
  apply Finset.card_bij' (fun σ _ => σ0⁻¹ * σ) (fun τ _ => σ0 * τ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [act_mul, hσ, act_inv_act]
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [act_mul, hτ]
  · intro σ _; simp
  · intro τ _; simp

theorem map_sum_places (s : Finset (Pl K)) (G : Pl K → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ x ∈ s, G x).map g = ∑ x ∈ s, (G x).map g :=
  map_sum (Multiset.mapAddMonoidHom g) G s

theorem key (L1 : BaseChangeSatakeIdentities F K) (hG : IsGalois F K) (b : Fam K) (w : Pl K)
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    bc K (automorphicInductionSatake F b) w = ∑ σ : Gal(K/F), b (act σ w) := by
  set T := Finset.univ.image (fun σ : Gal(K/F) => act σ w) with hT
  have hS : {w' : Pl K | w'.under (𝓞 F) = w.under (𝓞 F)} = (T : Set (Pl K)) := by
    ext w'
    simp only [Set.mem_ofPred_eq, hT, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    constructor
    · intro h
      have := hG
      have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
      have : w'.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨by rw [← h]; rfl⟩
      obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (w.under (𝓞 F)).asIdeal w.asIdeal
        w'.asIdeal Gal(K/F)
      exact ⟨σ, ((act_eq_iff σ w w').1 hσ.symm).symm⟩
    · rintro ⟨σ, rfl⟩
      exact under_act σ w
  have hdeg : ∀ w' ∈ T, w'.asIdeal.inertiaDeg (𝓞 F) = w.asIdeal.inertiaDeg (𝓞 F) := by
    intro w' hw'
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hw'
    exact deg_act σ w
  have hf : 0 < w.asIdeal.inertiaDeg (𝓞 F) := (L1.deg w).1
  unfold bc automorphicInductionSatake
  rw [hS, finsum_mem_coe_finset, map_sum_places, Finset.sum_comp (f := b) (g := fun σ => act σ w)]
  apply Finset.sum_congr hT.symm
  intro w' hw'
  obtain ⟨σ0, -, rfl⟩ := Finset.mem_image.1 hw'
  rw [hdeg _ hw', bind_nth _ _ hf, fib_card, stab_card hG w he]

theorem c_mackey (L1 : BaseChangeSatakeIdentities F K) (hG : IsGalois F K) (b : Fam K) (c : Gal(K/F) → Fam K)
    (hc : ∀ σ, IsGaloisConjugate σ b (c σ)) : Iso (bc K (automorphicInductionSatake F b)) (∑ σ, c σ) := by
  have h1 : ∀ᶠ w in cofinite, ∀ σ : Gal(K/F), b (act σ w) = c σ w :=
    Filter.eventually_all.2 fun σ => (conj_iff σ b (c σ)).1 (hc σ)
  have h2 := L1.up _ L1.unr
  unfold Iso
  filter_upwards [h1, h2] with w e1 e2
  rw [key L1 hG b w (e2 w rfl), Finset.sum_apply]
  exact Finset.sum_congr rfl fun σ _ => e1 σ

end TransferCuspidality.InducedFamilyMackeyFormula
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality

theorem loc2 : Ext BaseChangeSatakeIdentities → Ext GaloisConjugateSatakeIdentities := by
  intro h F K _ _ _ _ _
  have L1 := h F K
  exact
    { ex := InducedFamilyMackeyFormula.c_ex
      one := InducedFamilyMackeyFormula.c_one
      uniq := InducedFamilyMackeyFormula.c_uniq
      isoL := InducedFamilyMackeyFormula.isGaloisConjugate_of_iso_left
      mul := InducedFamilyMackeyFormula.c_mul
      inv := InducedFamilyMackeyFormula.c_inv
      add := InducedFamilyMackeyFormula.c_add
      zero := InducedFamilyMackeyFormula.c_zero
      tens := InducedFamilyMackeyFormula.c_tens
      bcC := InducedFamilyMackeyFormula.isGaloisConjugate_baseChange_self
      aiC := InducedFamilyMackeyFormula.induction_iso_of_isGaloisConjugate L1
      rank := InducedFamilyMackeyFormula.c_rank
      mackey := InducedFamilyMackeyFormula.c_mackey L1 }

end TransferCuspidality

end
end
