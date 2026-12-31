import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part21
import Gln.ForMathlib.Compatibility.MemLp
namespace ComplementsTheory
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
theorem lexicographic_lt_asymm {a b u v : Γ} (h1 : ord u < ord v ∨ (u = v ∧ ord a < ord b))
    (h2 : ord v < ord u ∨ (v = u ∧ ord b < ord a)) : False := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · omega
  · rw [e2] at h1; omega
  · rw [e1] at h2; omega
  · omega
theorem lexicographic_lt_total_of_ne {a b u v : Γ} (hab : a ≠ b) (h1 : ¬(ord u < ord v ∨ (u = v ∧ ord a < ord b)))
    (h2 : ¬(ord v < ord u ∨ (v = u ∧ ord b < ord a))) : False := by
  push Not at h1 h2
  have e : u = v := ord_inj (by omega)
  have h3 := h1.2 e
  have h4 := h2.2 e.symm
  exact hab (ord_inj (by omega))
def IsPreferredCosetRep (γ₀ δ γ : Γ) : Prop := ord (uu γ₀ γ) < ord (uu γ₀ (γ * δ)) ∨ (uu γ₀ γ = uu γ₀ (γ * δ) ∧ ord γ < ord (γ * δ))
section
variable (hp : Function.Surjective p) {γ₀ : Γ} (hγ0 : γ₀ * γ₀ = 1)
  (χ : (Subgroup.zpowers γ₀).comap p →* ℤˣ)
variable (c T) in
def al (γ : Γ) (s : T ⊕ R) : Additive ℤˣ :=
  Sum.elim (fun _ => 0) (fun j => if IsPreferredCosetRep γ₀ (p (c j)) γ then 0 else xx hp hγ0 χ (γ * p (c j)) (c j)) s
variable (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1)
include hc2 hne
theorem characterCocycle_realPlace_eq_coboundary (γ : Γ) (j : R) :
    xx hp hγ0 χ γ (c j) = al c T hp hγ0 χ (γ * p (c j)) (Sum.inr j) - al c T hp hγ0 χ γ (Sum.inr j) := by
  have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
  have e : γ * p (c j) * p (c j) = γ := mul_d_d hδ γ
  have hcc := characterCocycle_mul_of_mul_self_eq_one hp hγ0 χ γ (hc2 j)
  simp only [al, Sum.elim_inr]
  rw [e, hcc]
  by_cases h1 : IsPreferredCosetRep γ₀ (p (c j)) γ <;> by_cases h2 : IsPreferredCosetRep γ₀ (p (c j)) (γ * p (c j))
  · exfalso; unfold IsPreferredCosetRep at h1 h2; rw [e] at h2; exact lexicographic_lt_asymm h1 h2
  · rw [if_pos h1, if_neg h2, sub_zero]
  · rw [if_neg h1, if_pos h2, zero_sub, neg_neg]
  · exfalso; unfold IsPreferredCosetRep at h1 h2; rw [e] at h2; exact lexicographic_lt_total_of_ne (ne_d hδ (hne j) γ) h1 h2
theorem realPlaceCochain_involution_mul (γ : Γ) (j : R) (hf : γ₀ * γ ≠ γ * p (c j)) :
    al c T hp hγ0 χ (γ₀ * γ) (Sum.inr j) = al c T hp hγ0 χ γ (Sum.inr j) := by
  have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
  simp only [al, Sum.elim_inr]
  have hR : IsPreferredCosetRep γ₀ (p (c j)) (γ₀ * γ) ↔ IsPreferredCosetRep γ₀ (p (c j)) γ := by
    unfold IsPreferredCosetRep
    rw [involutionCosetRep_mul_left hγ0, mul_assoc γ₀ γ (p (c j)), involutionCosetRep_mul_left hγ0]
    have hno : uu γ₀ γ ≠ uu γ₀ (γ * p (c j)) := fun h => by
      rcases eq_or_eq_mul_of_involutionCosetRep_eq hγ0 h with e | e
      · exact ne_d hδ (hne j) γ e.symm
      · exact hf e.symm
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact absurd h hno
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact absurd h hno
  by_cases h : IsPreferredCosetRep γ₀ (p (c j)) γ
  · rw [if_pos (hR.2 h), if_pos h]
  · rw [if_neg (mt hR.1 h), if_neg h, mul_assoc, characterCocycle_involution_mul]
end
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
theorem even_of_units {n : ℤ} (h : n • Additive.ofMul (-1 : ℤˣ) = 0) : (2 : ℤ) ∣ n := by
  rw [← ofMul_zpow, ← ofMul_one] at h
  have h' := Additive.ofMul.injective h
  rcases Int.even_or_odd n with he | ho
  · exact even_iff_two_dvd.1 he
  · rw [ho.neg_one_zpow] at h'; exact absurd h' (by decide)
theorem two_dvd_coeff_realPlaceCoordinate_of_fixed (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
    (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1) (j₀ : R) (h₀ : H)
    (χ : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p →* ℤˣ)
    (hχ1 : ∀ n : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p, p n.1 = 1 → r n.1 = 0 → χ n = 1)
    (hχ2 : ∀ (x : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p) j h, x.1 = h * c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (p h = p h₀ ∨ p h = p (h₀ * c j₀)))))
    (b : BB p r c T) (hb : o (p (h₀ * c j₀ * h₀⁻¹)) • b = b) :
    (2 : ℤ) ∣ (qj p r c T hc2 j₀ b).coeff (p h₀) := by
  have hγ0 : p (h₀ * c j₀ * h₀⁻¹) * p (h₀ * c j₀ * h₀⁻¹) = 1 := by
    rw [← map_mul, show h₀ * c j₀ * h₀⁻¹ * (h₀ * c j₀ * h₀⁻¹) = h₀ * (c j₀ * c j₀) * h₀⁻¹ by group, hc2,
      mul_one, mul_inv_cancel, map_one]
  have hg0 : p (h₀ * c j₀ * h₀⁻¹) = p h₀ * p (c j₀) * (p h₀)⁻¹ := by rw [map_mul, map_mul, map_inv]
  obtain ⟨F, hF0, hF1, hF2⟩ := exists_addHom_from_boundaryModule (c := c) (T := T)
    (AddMonoidHom.mk' (f0 χ hrs) (f0_add χ hrs hr hχ1)) (xx hp hγ0 χ) (al c T hp hγ0 χ)
    (characterCocycle_mul hp hγ0 χ) (fun γ n hn => characterCocycle_of_mem_ker hp hγ0 χ hrs hr hχ1 (h₁ := h₀ * c j₀ * h₀⁻¹) rfl γ hn)
    (characterCocycle_realPlace_eq_coboundary hp hγ0 χ hc2 hne)
  let e : Additive ℤˣ := Additive.ofMul (-1)
  let Ψ1 : BB p r c T →+ Additive ℤˣ := F.comp (DistribSMul.toAddMonoidHom _ (o (p (h₀ * c j₀ * h₀⁻¹)))) - F
  let Ψ2 : BB p r c T →+ Additive ℤˣ := AddMonoidHom.mk' (fun z => (qj p r c T hc2 j₀ z).coeff (p h₀) • e)
    (fun a b => by rw [map_add, coeff_add', add_smul])
  have hΨ1 : ∀ z, Ψ1 z = F (o (p (h₀ * c j₀ * h₀⁻¹)) • z) - F z := fun z => rfl
  have hΨ2 : ∀ z, Ψ2 z = (qj p r c T hc2 j₀ z).coeff (p h₀) • e := fun z => rfl
  have hcond : ∀ γ j, (j = j₀ ∧ (uu (p (h₀ * c j₀ * h₀⁻¹)) γ = p h₀ ∨ uu (p (h₀ * c j₀ * h₀⁻¹)) γ = p h₀ * p (c j₀)))
      ∧ p (h₀ * c j₀ * h₀⁻¹) * γ = γ * p (c j) ↔
      (j = j₀ ∧ (γ = p h₀ ∨ γ * p (c j) = p h₀)) ∧ p (h₀ * c j₀ * h₀⁻¹) * γ = γ * p (c j) := by
    intro γ j
    by_cases hj : j = j₀
    · subst hj
      have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
      have a1 : ∀ x y : Γ, x = y * p (c j) ↔ x * p (c j) = y :=
        fun x y => ⟨fun h => by rw [h, mul_d_d hδ], fun h => by rw [← h, mul_d_d hδ]⟩
      simp only [true_and]
      constructor
      · rintro ⟨h, hf⟩
        refine ⟨?_, hf⟩
        rcases involutionCosetRep_eq_or_eq_mul (γ₀ := p (h₀ * c j * h₀⁻¹)) γ with hu | hu <;> rw [hu] at h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ((a1 _ _).1 h)
        · rw [hf] at h
          rcases h with h | h
          · exact Or.inr h
          · exact Or.inl (mul_right_cancel h)
      · rintro ⟨h, hf⟩
        refine ⟨?_, hf⟩
        rcases involutionCosetRep_eq_or_eq_mul (γ₀ := p (h₀ * c j * h₀⁻¹)) γ with hu | hu <;> rw [hu]
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ((a1 _ _).2 h)
        · rw [hf]
          rcases h with h | h
          · exact Or.inr (by rw [h])
          · exact Or.inl h
    · constructor
      · rintro ⟨⟨h, _⟩, _⟩; exact absurd h hj
      · rintro ⟨⟨h, _⟩, _⟩; exact absurd h hj
  have hR : ∀ γ j, al c T hp hγ0 χ (p (h₀ * c j₀ * h₀⁻¹) * γ) (Sum.inr j) - al c T hp hγ0 χ γ (Sum.inr j) =
      if (j = j₀ ∧ (γ = p h₀ ∨ γ * p (c j) = p h₀)) then e else 0 := by
    intro γ j
    by_cases hf : p (h₀ * c j₀ * h₀⁻¹) * γ = γ * p (c j)
    · rw [hf, ← characterCocycle_realPlace_eq_coboundary hp hγ0 χ hc2 hne γ j]
      have hk : kk hp (p (h₀ * c j₀ * h₀⁻¹)) γ (c j) = tau hp (p (h₀ * c j₀ * h₀⁻¹)) γ * c j * (tau hp (p (h₀ * c j₀ * h₀⁻¹)) γ)⁻¹ := by
        unfold kk; rw [← hf]; unfold tau; rw [involutionCosetRep_mul_left hγ0]
      have hχ := hχ2 ⟨kk hp (p (h₀ * c j₀ * h₀⁻¹)) γ (c j), transversalCocycle_mem_comap_zpowers hγ0 γ (c j)⟩ j _ hk
      rw [p_tau, map_mul p h₀ (c j₀)] at hχ
      have hc' := hcond γ j
      unfold xx
      by_cases hC : j = j₀ ∧ (γ = p h₀ ∨ γ * p (c j) = p h₀)
      · rw [if_pos hC]
        have h1 := (hc'.2 ⟨hC, hf⟩).1
        rcases Int.units_eq_one_or (χ ⟨kk hp (p (h₀ * c j₀ * h₀⁻¹)) γ (c j), transversalCocycle_mem_comap_zpowers hγ0 γ (c j)⟩) with h | h
        · exact absurd h1 (hχ.1 h)
        · rw [h]
      · rw [if_neg hC]
        have h1 : ¬(j = j₀ ∧ (uu (p (h₀ * c j₀ * h₀⁻¹)) γ = p h₀ ∨ uu (p (h₀ * c j₀ * h₀⁻¹)) γ = p h₀ * p (c j₀))) := fun h => hC (hc'.1 ⟨h, hf⟩).1
        rw [hχ.2 h1, ofMul_one]
    · rw [realPlaceCochain_involution_mul hp hγ0 χ hc2 hne γ j hf, sub_self, if_neg]
      rintro ⟨hj, h | h⟩ <;> apply hf <;> rw [hg0, hj]
      · rw [h]; group
      · rw [hj] at h; rw [← h]; group
  have key : ∀ z, Ψ1 z = Ψ2 z := by
    refine boundaryModule_addHom_ext (fun a => ?_) (fun γ g => ?_) (fun γ s => ?_)
    · rw [hΨ1, hΨ2, ← map_smul, hF0, hF0, realPlaceCoordinate_inclusion, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_smul]
      simp only [AddMonoidHom.mk'_apply]
      rw [kernelCharacter_involution_smul χ hrs hr hχ1 (h₁ := h₀ * c j₀ * h₀⁻¹) rfl, sub_self]
    · rw [hΨ1, hΨ2, o_smul_smul, hF1, hF1, characterCocycle_involution_mul, sub_self, map_smul, realPlaceCoordinate_cocycle, smul_zero,
        MonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_smul]
    · rw [hΨ1, hΨ2, o_smul_smul, hF2, hF2, map_smul, realPlaceCoordinate_generator]
      rcases s with i | j
      · rw [if_neg (fun h => Sum.inl_ne_inr h), smul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          zero_smul]
        simp [al]
      · rw [hR γ j]
        symm
        by_cases hj : j = j₀
        · rw [if_pos (by rw [hj])]
          rw [← hj]
          have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
          have a1 : γ = p h₀ * p (c j) ↔ γ * p (c j) = p h₀ :=
            ⟨fun h => by rw [h, mul_d_d hδ], fun h => by rw [← h, mul_d_d hδ]⟩
          rw [smul_eq_mul, mul_add, mul_one, coeff_add', coeff_o, coeff_mul_o, coeff_o, inv_d hδ]
          by_cases h1 : γ = p h₀ <;> by_cases h2 : γ * p (c j) = p h₀
          · exfalso; apply hne j; rw [h1] at h2; simpa using h2
          · rw [if_pos h1, if_neg (mt a1.1 h2), if_pos ⟨rfl, Or.inl h1⟩, add_zero, one_smul]
          · rw [if_neg h1, if_pos (a1.2 h2), if_pos ⟨rfl, Or.inr h2⟩, zero_add, one_smul]
          · rw [if_neg h1, if_neg (mt a1.1 h2), if_neg (by rintro ⟨_, h | h⟩ <;> contradiction), add_zero,
              zero_smul]
        · rw [if_neg (fun h => hj (Sum.inr_injective h)), smul_zero, MonoidAlgebra.coeff_zero,
            Finsupp.zero_apply, zero_smul, if_neg (fun h => hj h.1)]
  have h0 := key b
  rw [hΨ1, hΨ2, hb, sub_self] at h0
  exact even_of_units h0.symm
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
def eps : IntGroupRing Γ →+ ℤ := AddMonoidHom.mk' (fun x => ∑ γ, x.coeff γ) (fun x y => by
  simp only [coeff_add', sum_add_distrib])
theorem eps_apply (x : IntGroupRing Γ) : eps x = ∑ γ, x.coeff γ := rfl
theorem eps_o_mul (g : Γ) (x : IntGroupRing Γ) : eps (o g * x) = eps x := by
  simp only [eps_apply, coeff_o_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun γ => x.coeff γ)
theorem eps_o (g : Γ) : eps (o g) = 1 := by
  simp only [eps_apply, coeff_o]; rw [sum_ite_eq]; simp
theorem augmentation_zero_of_normElement_smul_zero (P : Subgroup Γ) {x : IntGroupRing Γ} (h : eps (SubgroupNormElement P • x) = 0) : eps x = 0 := by
  rw [SubgroupNormElement, Finset.sum_smul, map_sum] at h
  simp only [smul_eq_mul, eps_o_mul, sum_const, smul_eq_mul] at h
  rcases (by simpa using h : (∀ ⦃x : Γ⦄, x ∉ P) ∨ eps x = 0) with h' | h'
  · exact absurd (one_mem P) (@h' 1)
  · exact h'
theorem eps_aug (s : SpG p r) : eps (aug s) = 0 := by
  have := Sp.extA (f := eps.comp (aug (p := p) (r := r)).toAddMonoidHom) (g := 0)
    (fun a => by simp [augmentation_globalSplittingInclusion]) (fun γ i g => by
      change eps (aug (o γ • dG p r g.1)) = 0
      rw [map_smul, augmentation_globalCocycle_eq_sub_one, smul_eq_mul, mul_sub, mul_one, map_sub, ← map_mul, eps_o, eps_o, sub_self]) s
  simpa using this
theorem groupRing_eq_sum_coeff_smul_of (x : IntGroupRing Γ) : x = ∑ γ ∈ univ, x.coeff γ • o γ :=
  groupRing_ext_coeff fun γ => by rw [coeff_sum_o, if_pos (mem_univ γ)]
theorem sp0 (hp : Function.Surjective p) (hinj : Function.Injective (bX p r c T)) (P : Subgroup Γ)
    (gloSP : ∀ x : X, (∀ g ∈ P, o g • x = x) → ∃ g ∈ P.comap p, IsTransferImage p r (P.comap p) g x)
    (s : SpG p r) (hz : ∀ g ∈ P, o g • ιB p r c T s = ιB p r c T s) : ∃ w, ιB p r c T s = SubgroupNormElement P • w := by
  have hmap : (P.comap p).map p = P := Subgroup.map_comap_eq_self_of_surjective hp P
  obtain ⟨lam, hlam⟩ := (GroupRingTracePairing.nb_of_higmanCondition P TateCohomologyVanishing.higmanCondition_intGroupRing).1 (boundaryAugmentation p r c T (ιB p r c T s))
    (fun g hg => by rw [← map_smul, hz g hg])
  have he : eps lam = 0 := augmentation_zero_of_normElement_smul_zero P (by rw [← hlam, boundaryAugmentation_splittingToBoundary, eps_aug])
  let s₀ : SpG p r := ∑ γ ∈ univ, lam.coeff γ • dG p r (sec hp γ)
  have haw : boundaryAugmentation p r c T (ιB p r c T s₀) = lam := by
    rw [boundaryAugmentation_splittingToBoundary]
    simp only [s₀, map_sum, map_zsmul, augmentation_globalCocycle_eq_sub_one, p_sec]
    refine groupRing_ext_coeff fun γ' => ?_
    rw [groupRing_coeff_finset_sum]
    simp only [coeff_zsmul, coeff_sub', coeff_o, coeff_one', mul_sub, mul_ite, mul_one, mul_zero,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    have : ∑ x : Γ, lam.coeff x = 0 := he
    split_ifs
    · rw [this, sub_zero]
    · simp
  obtain ⟨a, ha⟩ := exists_eq_boundaryInclusion_of_augmentation_zero (c := c) (T := T) hp (s - SubgroupNormElement P • s₀) (by
    rw [map_sub, map_smul, map_sub, map_smul, haw, ← hlam, sub_self])
  have hai : ∀ g ∈ P, o g • a = a := fun g hg => hinj (by
    rw [map_smul, ← ha, map_sub, map_smul, smul_sub, hz g hg, TateCohomologyVanishing.of_smul_normElement_smul hg])
  obtain ⟨g, hg, hv⟩ := gloSP a hai
  have h1 := normElement_smul_boundaryCocycle_eq_transfer (c := c) (T := T) _ hg hv
  rw [hmap] at h1
  refine ⟨ιB p r c T s₀ + bd p r c T g, ?_⟩
  rw [smul_add, h1, ← ha, map_sub, map_smul]; abel
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
theorem exists_norm_eq_of_invariant (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
    (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1) (hinj : Function.Injective (bX p r c T))
    (P : Subgroup Γ)
    (gloSP : ∀ x : X, (∀ g ∈ P, o g • x = x) → ∃ g ∈ P.comap p, IsTransferImage p r (P.comap p) g x)
    (ind : ∀ (j₀ : R) (h₀ : H), ∃ χ : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p →* ℤˣ,
      (∀ n, p n.1 = 1 → r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * c j * h⁻¹ →
        (χ x = 1 ↔ ¬ (j = j₀ ∧ (p h = p h₀ ∨ p h = p (h₀ * c j₀)))))
    (b : BB p r c T) (hb : ∀ g ∈ P, o g • b = b) : ∃ b', b = SubgroupNormElement P • b' := by
  have nbL := GroupRingTracePairing.nb_of_higmanCondition (X := IntGroupRing Γ) P TateCohomologyVanishing.higmanCondition_intGroupRing
  have hu : ∀ i, ∃ u, qT p r c T i b = SubgroupNormElement P • u := fun i =>
    nbL.1 _ (fun g hg => by rw [← map_smul, hb g hg])
  choose u hu using hu
  set b1 := b - SubgroupNormElement P • ∑ i, u i • bb p r c T (Sum.inl i) with hyp366
  have hb1 : ∀ g ∈ P, o g • b1 = b1 := fun g hg => by rw [hyp366, smul_sub, hb g hg, TateCohomologyVanishing.of_smul_normElement_smul hg]
  have hT1 : ∀ i, qT p r c T i b1 = 0 := fun i => by
    rw [hyp366, map_sub, map_smul, map_sum]
    simp [finitePlaceCoordinate_generator, hu i]
  have hν : ∀ j, ∃ ν, qj p r c T hc2 j b1 = SubgroupNormElement P • (ν * (1 + o (p (c j)))) := fun j => by
    have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
    refine R0 hδ (hne j) P (realPlaceCoordinate_mem_rightFixedSubmodule hc2 j b1) (fun g hg => by rw [← map_smul, hb1 g hg]) (fun γ hγ => ?_)
    obtain ⟨χ, h1, h2⟩ := ind j (sec hp γ)
    have hγ' : p (sec hp γ * c j * (sec hp γ)⁻¹) ∈ P := by
      rw [map_mul, map_mul, map_inv, p_sec]; exact hγ
    have := two_dvd_coeff_realPlaceCoordinate_of_fixed hp hr hrs hc2 hne j (sec hp γ) χ h1 h2 b1 (hb1 _ hγ')
    rwa [p_sec] at this
  choose ν hν using hν
  set b2 := b1 - SubgroupNormElement P • ∑ j, ν j • bb p r c T (Sum.inr j) with hyp367
  have hb2 : ∀ g ∈ P, o g • b2 = b2 := fun g hg => by rw [hyp367, smul_sub, hb1 g hg, TateCohomologyVanishing.of_smul_normElement_smul hg]
  have hT2 : ∀ i, qT p r c T i b2 = 0 := fun i => by
    rw [hyp367, map_sub, map_smul, map_sum, hT1]
    simp [finitePlaceCoordinate_generator]
  have hR2 : ∀ j, qj p r c T hc2 j b2 = 0 := fun j => by
    rw [hyp367, map_sub, map_smul, map_sum, hν j]
    simp [realPlaceCoordinate_generator]
  obtain ⟨s, hs⟩ := mem_range_of_projections_eq_zero hc2 hne b2 hT2 hR2
  obtain ⟨w, hw⟩ := sp0 hp hinj P gloSP s (by rw [hs]; exact hb2)
  refine ⟨∑ i, u i • bb p r c T (Sum.inl i) + ∑ j, ν j • bb p r c T (Sum.inr j) + w, ?_⟩
  have e1 : b = b2 + SubgroupNormElement P • ∑ j, ν j • bb p r c T (Sum.inr j) + SubgroupNormElement P • ∑ i, u i • bb p r c T (Sum.inl i) := by
    rw [hyp367, hyp366]; abel
  rw [e1, ← hs, hw, smul_add, smul_add]; abel
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
def AugmentationSubgroup (P : Subgroup Γ) (M : Type) [AddCommGroup M] [Module (IntGroupRing Γ) M] : AddSubgroup M :=
  AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : M, x = o g • b - b}
section
variable {M N : Type} [AddCommGroup M] [Module (IntGroupRing Γ) M] [AddCommGroup N] [Module (IntGroupRing Γ) N]
  {P : Subgroup Γ}
theorem smul_sub_mem_augmentationSubgroup {g : Γ} (hg : g ∈ P) (b : M) : o g • b - b ∈ AugmentationSubgroup P M :=
  AddSubgroup.subset_closure ⟨g, hg, b, rfl⟩
theorem map_mem_augmentationSubgroup (f : M →ₗ[IntGroupRing Γ] N) {z : M} (hz : z ∈ AugmentationSubgroup P M) : f z ∈ AugmentationSubgroup P N := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, rfl⟩ := hx
    rw [map_sub, map_smul]; exact smul_sub_mem_augmentationSubgroup hg _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
theorem normElement_smul_zero_of_mem_augmentationSubgroup {z : M} (hz : z ∈ AugmentationSubgroup P M) : SubgroupNormElement P • z = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, rfl⟩ := hx
    rw [smul_sub, TateCohomologyVanishing.normElement_smul_of_smul hg, sub_self]
  | zero => rw [smul_zero]
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | neg x _ hx => rw [smul_neg, hx, neg_zero]
end
theorem bd_one' : bd p r c T 1 = 0 := by
  have := bd_mul (p := p) (r := r) (c := c) (T := T) 1 1
  rw [mul_one, map_one, o_one_smul] at this
  simpa using this
theorem boundaryCocycle_mul_sub_mem_augmentationSubgroup {P : Subgroup Γ} {g : H} (hg : p g ∈ P) (h : H) :
    bd p r c T (g * h) - bd p r c T g - bd p r c T h ∈ AugmentationSubgroup P (BB p r c T) := by
  rw [bd_mul, add_sub_cancel_left]; exact smul_sub_mem_augmentationSubgroup hg _
variable (p r c T) in
def phi (P : Subgroup Γ) : P.comap p →* Multiplicative (BB p r c T ⧸ AugmentationSubgroup P (BB p r c T)) where
  toFun x := Multiplicative.ofAdd (QuotientAddGroup.mk (bd p r c T x.1))
  map_one' := by simp [bd_one']
  map_mul' x y := by
    rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
    congr 1
    rw [QuotientAddGroup.eq]
    have := boundaryCocycle_mul_sub_mem_augmentationSubgroup (r := r) (c := c) (T := T) (P := P) x.2 y.1
    have e : -bd p r c T (x.1 * y.1) + (bd p r c T x.1 + bd p r c T y.1) =
      -(bd p r c T (x.1 * y.1) - bd p r c T x.1 - bd p r c T y.1) := by abel
    rw [Subgroup.coe_mul, e]; exact neg_mem this
theorem phi_eq_one {P : Subgroup Γ} {x : P.comap p} (h : phi p r c T P x = 1) : bd p r c T x.1 ∈ AugmentationSubgroup P (BB p r c T) := by
  have : (QuotientAddGroup.mk (bd p r c T x.1) : BB p r c T ⧸ AugmentationSubgroup P (BB p r c T)) = 0 := h
  exact (QuotientAddGroup.eq_zero_iff _).1 this
theorem boundaryCocycle_conj_mem_augmentationSubgroup {P : Subgroup Γ} (j : R) (h : H) (hx : p (h * c j * h⁻¹) ∈ P) :
    bd p r c T (h * c j * h⁻¹) ∈ AugmentationSubgroup P (BB p r c T) := by
  have e3 := bd_mul (p := p) (r := r) (c := c) (T := T) h h⁻¹
  rw [mul_inv_cancel, bd_one'] at e3
  have e4 : o (p (h * c j)) • bd p r c T h⁻¹ = -(o (p (h * c j * h⁻¹)) • bd p r c T h) := by
    have : o (p (h * c j)) • bd p r c T h⁻¹ = o (p (h * c j * h⁻¹)) • o (p h) • bd p r c T h⁻¹ := by
      rw [o_smul_smul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    rw [this, ← smul_neg]
    congr 1
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e3.symm
  have e5 : o (p h) • bd p r c T (c j) = o (p (h * c j * h⁻¹)) • (o (p h) • bb p r c T (Sum.inr j)) -
      o (p h) • bb p r c T (Sum.inr j) := by
    rw [bd_c, sub_smul, one_smul, smul_sub, o_smul_smul, o_smul_smul, ← map_mul p, ← map_mul p,
      show h * c j * h⁻¹ * h = h * c j by group]
  rw [bd_mul, bd_mul, e4, e5]
  have : bd p r c T h + (o (p (h * c j * h⁻¹)) • (o (p h) • bb p r c T (Sum.inr j)) -
      o (p h) • bb p r c T (Sum.inr j)) + -(o (p (h * c j * h⁻¹)) • bd p r c T h) =
      (o (p (h * c j * h⁻¹)) • (o (p h) • bb p r c T (Sum.inr j)) - o (p h) • bb p r c T (Sum.inr j)) -
      (o (p (h * c j * h⁻¹)) • bd p r c T h - bd p r c T h) := by abel
  rw [this]
  exact sub_mem (smul_sub_mem_augmentationSubgroup hx _) (smul_sub_mem_augmentationSubgroup hx _)
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
theorem sum_reidx {M : Type} [AddCommMonoid M] (P : Subgroup Γ) {q : Γ} (hq : q ∈ P) (f : Γ → M) :
    ∑ π ∈ univ.filter (· ∈ P), f (π * q) = ∑ π ∈ univ.filter (· ∈ P), f π := by
  refine Finset.sum_nbij' (· * q) (· * q⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro π hπ; exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hπ).2 hq⟩
  · intro π hπ; exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hπ).2 (inv_mem hq)⟩
  · intro π _; simp
  · intro π _; simp
  · intro π _; rfl
theorem boundaryCocycle_mem_augmentation_of_mem_closure (P : Subgroup Γ) (w : H)
    (hw : w ∈ Subgroup.closure (CommutatorSet₂ (P.comap p) ∪ {n | p n = 1 ∧ r n = 0} ∪
      {x | x ∈ P.comap p ∧ ∃ j h, x = h * c j * h⁻¹})) : bd p r c T w ∈ AugmentationSubgroup P (BB p r c T) := by
  have key : ∃ hw' : w ∈ P.comap p, phi p r c T P ⟨w, hw'⟩ = 1 := by
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with (hx | hx) | hx
      · obtain ⟨a, ha, b, hb, rfl⟩ := hx
        refine ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), ?_⟩
        have : (⟨a * b * a⁻¹ * b⁻¹, mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩ :
            P.comap p) = ⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩)⁻¹ * (⟨b, hb⟩)⁻¹ := rfl
        rw [this, map_mul, map_mul, map_mul, map_inv, map_inv,
          mul_right_comm (phi p r c T P ⟨a, ha⟩), mul_inv_cancel, one_mul, mul_inv_cancel]
      · obtain ⟨h1, h2⟩ := hx
        refine ⟨by rw [Subgroup.mem_comap, h1]; exact one_mem _, ?_⟩
        change Multiplicative.ofAdd (QuotientAddGroup.mk (bd p r c T x)) = 1
        rw [bd_ker _ h1, h2, map_zero]; rfl
      · obtain ⟨hxS, j, h, rfl⟩ := hx
        refine ⟨hxS, ?_⟩
        change Multiplicative.ofAdd (QuotientAddGroup.mk (bd p r c T (h * c j * h⁻¹))) = 1
        rw [(QuotientAddGroup.eq_zero_iff _).2 (boundaryCocycle_conj_mem_augmentationSubgroup j h hxS)]; rfl
    | one => exact ⟨one_mem _, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hx', hx1⟩ := hx
      obtain ⟨hy', hy1⟩ := hy
      exact ⟨mul_mem hx' hy', by
        rw [show (⟨x * y, mul_mem hx' hy'⟩ : P.comap p) = ⟨x, hx'⟩ * ⟨y, hy'⟩ from rfl, map_mul, hx1, hy1,
          one_mul]⟩
    | inv x _ hx =>
      obtain ⟨hx', hx1⟩ := hx
      exact ⟨inv_mem hx', by
        rw [show (⟨x⁻¹, inv_mem hx'⟩ : P.comap p) = (⟨x, hx'⟩)⁻¹ from rfl, map_inv, hx1, inv_one]⟩
  obtain ⟨hw', h1⟩ := key
  exact phi_eq_one h1
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
variable (p r c T) in
def BoundaryModAugmentationSubgroup (P : Subgroup Γ) : AddSubgroup (BB p r c T) where
  carrier := {z | z ∈ LinearMap.range (ιB p r c T) ∧ ∃ g ∈ P.comap p, z - bd p r c T g ∈ AugmentationSubgroup P (BB p r c T)}
  add_mem' := by
    rintro z z' ⟨hz, g, hg, hzg⟩ ⟨hz', g', hg', hzg'⟩
    refine ⟨add_mem hz hz', g * g', mul_mem hg hg', ?_⟩
    have e : z + z' - bd p r c T (g * g') = (z - bd p r c T g) + (z' - bd p r c T g') -
      (bd p r c T (g * g') - bd p r c T g - bd p r c T g') := by abel
    rw [e]; exact sub_mem (add_mem hzg hzg') (boundaryCocycle_mul_sub_mem_augmentationSubgroup hg g')
  zero_mem' := ⟨zero_mem _, 1, one_mem _, by rw [bd_one', sub_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro z ⟨hz, g, hg, hzg⟩
    refine ⟨neg_mem hz, g⁻¹, inv_mem hg, ?_⟩
    have h3 := boundaryCocycle_mul_sub_mem_augmentationSubgroup (r := r) (c := c) (T := T) hg g⁻¹
    rw [mul_inv_cancel, bd_one'] at h3
    have e : -z - bd p r c T g⁻¹ = -(z - bd p r c T g) + (0 - bd p r c T g - bd p r c T g⁻¹) := by abel
    rw [e]; exact add_mem (neg_mem hzg) h3
theorem lift_aug (hp : Function.Surjective p) (P : Subgroup Γ) (a : IntGroupRing Γ) (ha : a ∈ AugmentationSubgroup P (IntGroupRing Γ)) :
    ∃ z ∈ BoundaryModAugmentationSubgroup p r c T P, boundaryAugmentation p r c T z = a := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨π, hπ, lam, rfl⟩ := hx
    have hgen : ∀ γ, o π • bd p r c T (sec hp γ) - bd p r c T (sec hp γ) + bd p r c T (sec hp π) ∈
        BoundaryModAugmentationSubgroup p r c T P := fun γ => by
      refine ⟨add_mem (sub_mem ?_ ⟨_, splittingToBoundary_globalCocycle _⟩) ⟨_, splittingToBoundary_globalCocycle _⟩, sec hp π,
        (show p (sec hp π) ∈ P by rw [p_sec]; exact hπ), ?_⟩
      · rw [← splittingToBoundary_globalCocycle, ← map_smul]; exact ⟨_, rfl⟩
      · rw [add_sub_cancel_right]; exact smul_sub_mem_augmentationSubgroup hπ _
    have e : ∀ γ, boundaryAugmentation p r c T (o π • bd p r c T (sec hp γ) - bd p r c T (sec hp γ) +
        bd p r c T (sec hp π)) = o π * o γ - o γ := fun γ => by
      rw [map_add, map_sub, map_smul, boundaryAugmentation_cocycle, boundaryAugmentation_cocycle, p_sec, p_sec, smul_eq_mul]; noncomm_ring
    refine ⟨∑ γ ∈ univ, lam.coeff γ • (o π • bd p r c T (sec hp γ) - bd p r c T (sec hp γ) +
      bd p r c T (sec hp π)), sum_mem fun γ _ => AddSubgroup.zsmul_mem _ (hgen γ) _, ?_⟩
    rw [map_sum]
    simp only [map_zsmul, e]
    conv_rhs => rw [groupRing_eq_sum_coeff_smul_of lam]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [smul_sub, smul_eq_mul, mul_smul_comm]
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨z', hz', hzy⟩ := hy
    exact ⟨z + z', add_mem hz hz', by rw [map_add, hzx, hzy]⟩
  | neg x _ hx =>
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨-z, neg_mem hz, by rw [map_neg, hzx]⟩
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
theorem mem_augmentationSubgroup_of_norm_zero (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
    (hinj : Function.Injective (bX p r c T)) (P : Subgroup Γ)
    (gloIP : ∀ g ∈ P.comap p, IsTransferImage p r (P.comap p) g 0 → g ∈ Subgroup.closure (CommutatorSet₂ (P.comap p) ∪
      {n | p n = 1 ∧ r n = 0} ∪ {x | x ∈ P.comap p ∧ ∃ j h, x = h * c j * h⁻¹}))
    (s : SpG p r) (hs : SubgroupNormElement P • ιB p r c T s = 0) : ιB p r c T s ∈ AugmentationSubgroup P (BB p r c T) := by
  have hmap : (P.comap p).map p = P := Subgroup.map_comap_eq_self_of_surjective hp P
  have nbL := GroupRingTracePairing.nb_of_higmanCondition (X := IntGroupRing Γ) P TateCohomologyVanishing.higmanCondition_intGroupRing
  have ha : boundaryAugmentation p r c T (ιB p r c T s) ∈ AugmentationSubgroup P (IntGroupRing Γ) := nbL.2 _ (by rw [← map_smul, hs, map_zero])
  obtain ⟨z, ⟨⟨sz, hsz⟩, g, hg, hzg⟩, haz⟩ := lift_aug (r := r) (c := c) (T := T) hp P _ ha
  obtain ⟨x, hx⟩ := exists_eq_boundaryInclusion_of_augmentation_zero (c := c) (T := T) hp (s - sz) (by rw [map_sub, map_sub, hsz, haz, sub_self])
  have hsx : ιB p r c T s = bX p r c T x + z := by rw [← hx, map_sub, hsz]; abel
  have hN : SubgroupNormElement P • (bX p r c T x + bd p r c T g) = 0 := by
    have h1 := normElement_smul_zero_of_mem_augmentationSubgroup hzg
    rw [hsx] at hs
    have : bX p r c T x + bd p r c T g = (bX p r c T x + z) - (z - bd p r c T g) := by abel
    rw [this, smul_sub, hs, h1, sub_zero]
  have ht : ∀ γ ∈ (P.comap p).map p, sec hp γ ∈ P.comap p ∧ p (sec hp γ) = γ := fun γ hγ =>
    ⟨by rw [Subgroup.mem_comap, p_sec]; rwa [hmap] at hγ, p_sec hp γ⟩
  have hv : IsTransferImage p r (P.comap p) g
      (∑ π ∈ univ.filter (· ∈ (P.comap p).map p), r (sec hp π * g * (sec hp (π * p g))⁻¹)) :=
    ⟨sec hp, ht, rfl⟩
  have hbd := normElement_smul_boundaryCocycle_eq_transfer (c := c) (T := T) (P.comap p) hg hv
  rw [show SubgroupNormElement ((P.comap p).map p) = SubgroupNormElement P by rw [hmap]] at hbd
  have hxv : SubgroupNormElement P • x + ∑ π ∈ univ.filter (· ∈ (P.comap p).map p),
      r (sec hp π * g * (sec hp (π * p g))⁻¹) = 0 :=
    hinj (by rw [map_add, map_smul, ← hbd, ← smul_add, hN, map_zero])
  obtain ⟨n, hn1, hn2⟩ := hrs x
  have hgn : p (g * n) = p g := by rw [map_mul, hn1, mul_one]
  have hpg : p g ∈ P := hg
  have hv0 : IsTransferImage p r (P.comap p) (g * n) 0 := by
    refine ⟨sec hp, ht, ?_⟩
    rw [hgn]
    have eterm : ∀ π ∈ univ.filter (· ∈ (P.comap p).map p),
        r (sec hp π * (g * n) * (sec hp (π * p g))⁻¹) =
        r (sec hp π * g * (sec hp (π * p g))⁻¹) + o (π * p g) • x := by
      intro π _
      have hA : p (sec hp π * g * (sec hp (π * p g))⁻¹) = 1 := by simp [p_sec]
      have hB : p (sec hp (π * p g) * n * (sec hp (π * p g))⁻¹) = 1 := by simp [p_sec, hn1]
      rw [show sec hp π * (g * n) * (sec hp (π * p g))⁻¹ = (sec hp π * g * (sec hp (π * p g))⁻¹) *
        (sec hp (π * p g) * n * (sec hp (π * p g))⁻¹) by group, r_mul hr hA hB, r_conj hr _ hn1, p_sec, hn2]
    have h2 : ∑ π ∈ univ.filter (· ∈ (P.comap p).map p), o (π * p g) • x = SubgroupNormElement P • x := by
      rw [hmap, sum_reidx P hpg (fun π => o π • x), SubgroupNormElement, Finset.sum_smul]
    rw [Finset.sum_congr rfl eterm, Finset.sum_add_distrib, h2, add_comm, hxv]
  have hcl := gloIP (g * n) (mul_mem hg (show n ∈ P.comap p by
    rw [Subgroup.mem_comap, hn1]; exact one_mem _)) hv0
  have hbdgn := boundaryCocycle_mem_augmentation_of_mem_closure (c := c) (T := T) P _ hcl
  rw [bd_mul, bd_ker _ hn1, hn2] at hbdgn
  rw [hsx]
  have e : bX p r c T x + z = (bd p r c T g + o (p g) • bX p r c T x) - (o (p g) • bX p r c T x -
      bX p r c T x) + (z - bd p r c T g) := by abel
  rw [e]; exact add_mem (sub_mem hbdgn (smul_sub_mem_augmentationSubgroup hpg _)) hzg
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
theorem exists_augmentation_lift_realPlaceCoordinate (hc2 : ∀ j, c j * c j = 1) (P : Subgroup Γ) (j : R) (x : IntGroupRing Γ)
    (hx : x ∈ AddSubgroup.closure {z | ∃ g ∈ P, ∃ ν : IntGroupRing Γ,
      z = o g • (ν * (1 + o (p (c j)))) - ν * (1 + o (p (c j)))}) :
    ∃ y ∈ AugmentationSubgroup P (BB p r c T), qj p r c T hc2 j y = x ∧ (∀ i, qT p r c T i y = 0) ∧
      ∀ j', j' ≠ j → qj p r c T hc2 j' y = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨g, hg, ν, rfl⟩ := hz
    refine ⟨o g • (ν • bb p r c T (Sum.inr j)) - ν • bb p r c T (Sum.inr j), smul_sub_mem_augmentationSubgroup hg _, ?_, ?_, ?_⟩
    · rw [map_sub, map_smul, map_smul, realPlaceCoordinate_generator, if_pos rfl]; simp only [smul_eq_mul]
    · intro i; simp [finitePlaceCoordinate_generator]
    · intro j' hj'
      rw [map_sub, map_smul, map_smul, realPlaceCoordinate_generator, if_neg (fun h => hj' (Sum.inr_injective h).symm)]
      simp
  | zero => exact ⟨0, zero_mem _, map_zero _, fun i => map_zero _, fun j' _ => map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨y1, h1, e1, t1, s1⟩ := hx
    obtain ⟨y2, h2, e2, t2, s2⟩ := hy
    exact ⟨y1 + y2, add_mem h1 h2, by rw [map_add, e1, e2], fun i => by rw [map_add, t1, t2, add_zero],
      fun j' hj' => by rw [map_add, s1 j' hj', s2 j' hj', add_zero]⟩
  | neg x _ hx =>
    obtain ⟨y1, h1, e1, t1, s1⟩ := hx
    exact ⟨-y1, neg_mem h1, by rw [map_neg, e1], fun i => by rw [map_neg, t1, neg_zero],
      fun j' hj' => by rw [map_neg, s1 j' hj', neg_zero]⟩
theorem mem_augmentation_of_norm_eq_zero (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
    (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1) (hinj : Function.Injective (bX p r c T))
    (P : Subgroup Γ)
    (gloIP : ∀ g ∈ P.comap p, IsTransferImage p r (P.comap p) g 0 → g ∈ Subgroup.closure (CommutatorSet₂ (P.comap p) ∪
      {n | p n = 1 ∧ r n = 0} ∪ {x | x ∈ P.comap p ∧ ∃ j h, x = h * c j * h⁻¹}))
    (b : BB p r c T) (hb : SubgroupNormElement P • b = 0) : b ∈ AugmentationSubgroup P (BB p r c T) := by
  have nbL := GroupRingTracePairing.nb_of_higmanCondition (X := IntGroupRing Γ) P TateCohomologyVanishing.higmanCondition_intGroupRing
  have hyT : ∀ i, qT p r c T i b • bb p r c T (Sum.inl i) ∈ AugmentationSubgroup P (BB p r c T) := fun i =>
    map_mem_augmentationSubgroup (LinearMap.toSpanSingleton (IntGroupRing Γ) (BB p r c T) (bb p r c T (Sum.inl i)))
      (nbL.2 (qT p r c T i b) (by rw [← map_smul, hb, map_zero]))
  set b1 := b - ∑ i, qT p r c T i b • bb p r c T (Sum.inl i) with hyp366
  have hT1 : ∀ i, qT p r c T i b1 = 0 := fun i => by
    rw [hyp366, map_sub, map_sum]
    simp [finitePlaceCoordinate_generator]
  have hN1 : SubgroupNormElement P • b1 = 0 := by
    rw [hyp366, smul_sub, hb, normElement_smul_zero_of_mem_augmentationSubgroup (sum_mem fun i _ => hyT i), sub_zero]
  have hyR : ∀ j, ∃ y ∈ AugmentationSubgroup P (BB p r c T), qj p r c T hc2 j y = qj p r c T hc2 j b1 ∧
      (∀ i, qT p r c T i y = 0) ∧ ∀ j', j' ≠ j → qj p r c T hc2 j' y = 0 := fun j => by
    have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
    exact exists_augmentation_lift_realPlaceCoordinate hc2 P j _ (R1 hδ (hne j) P (realPlaceCoordinate_mem_rightFixedSubmodule hc2 j b1) (by rw [← map_smul, hN1, map_zero]))
  choose y hyCP hyj hyT' hyj' using hyR
  set b2 := b1 - ∑ j, y j with hyp367
  have hT2 : ∀ i, qT p r c T i b2 = 0 := fun i => by
    rw [hyp367, map_sub, map_sum, hT1]
    simp [hyT']
  have hR2 : ∀ j, qj p r c T hc2 j b2 = 0 := fun j => by
    rw [hyp367, map_sub, map_sum, Finset.sum_eq_single j (fun j' _ hne' => hyj' j' j (fun h => hne' h.symm))
      (fun h => absurd (mem_univ j) h), hyj, sub_self]
  have hN2 : SubgroupNormElement P • b2 = 0 := by
    rw [hyp367, smul_sub, hN1, normElement_smul_zero_of_mem_augmentationSubgroup (sum_mem fun j _ => hyCP j), sub_zero]
  obtain ⟨s, hs⟩ := mem_range_of_projections_eq_zero hc2 hne b2 hT2 hR2
  have hsCP := mem_augmentationSubgroup_of_norm_zero hp hr hrs hinj P gloIP s (by rw [hs]; exact hN2)
  rw [hs] at hsCP
  have e : b = b2 + ∑ j, y j + ∑ i, qT p r c T i b • bb p r c T (Sum.inl i) := by
    rw [hyp367, hyp366]; abel
  rw [e]
  exact add_mem (add_mem hsCP (sum_mem fun j _ => hyCP j)) (sum_mem fun i _ => hyT i)
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
theorem nBB (h : T.SplittingQuotientExistence) : T.ClassFormationCriterion := by
  intro l Γ H _ _ _ p X J Kx Y T R _ _ _ _ _ _ _ _ _ r Φ κ pr U D y ρ c hF P
  have hp := hF.surj
  have hr := hF.eqv
  have hc2 := hF.c_sq
  have hne := hF.c_ne
  have hinj := (h Γ H X R T p r c (fun j => p (c j)) (fun _ => rfl) hp hr hc2 hne).1
  have hmap : ((P : Subgroup Γ).comap p).map p = P := Subgroup.map_comap_eq_self_of_surjective hp _
  have hker : p.ker ≤ (P : Subgroup Γ).comap p := fun n hn => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hn]; exact one_mem _
  have hpg : IsPGroup l (((P : Subgroup Γ).comap p).map p) := by rw [hmap]; exact P.isPGroup'
  exact ⟨fun b hb => GroupRingCoefficients.exists_norm_eq_of_invariant hp hr hF.r_surj hc2 hne hinj P
      (fun x hx => hF.globalRecSurjective _ hker hpg x fun s hs => hx _ hs) hF.ind b hb,
    fun b hb => GroupRingCoefficients.mem_augmentation_of_norm_eq_zero hp hr hF.r_surj hc2 hne hinj P
      (fun g hg hv => hF.globalRecInjective _ hker hpg g hg hv) b hb⟩
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
theorem build' : T.Build := build (nBB existsBoundaryModule_holds)
theorem greenberg_wiles_inequality : GreenbergWilesFormula := gw algebraicDualityBound_holds build' formAll objEx finHom recipNeg dualZ
end GaloisCohomology
end GaloisLiftingCohomology
end
section
open scoped NumberField Pointwise
open IsDedekindDomain TB9 TC9
namespace InducedEmbeddings
namespace B
lemma resolv_sum {K V : Type} [Field K] [AddCommGroup V] [Module K V] (u : ℕ → V) {c : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω c) (hc : 0 < c) :
    ∑ j ∈ Finset.range c, ∑ i ∈ Finset.range c, (ω ^ j) ^ i • u i = (c : K) • u 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [Nat.cast_smul_eq_nsmul]
  · intro i hi h0
    rw [← Finset.sum_smul]
    have h1 : ω ^ i ≠ 1 := hω.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.1 hi)
    have h2 := mul_geom_sum (ω ^ i) c
    rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero,
      or_iff_right (sub_ne_zero.2 h1)] at h2
    simp only [pow_right_comm ω _ i, h2, zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 hc) h
lemma resolv_eig {K V : Type} [Field K] [AddCommGroup V] [Module K V] (u : ℕ → V) {c : ℕ} {ζ : K}
    (f : V →+ V) (hζ : ζ ^ c = 1) (hu : u c = u 0) (hf : ∀ i, f (ζ ^ i • u i) = ζ ^ i • u (i + 1)) :
    ζ • f (∑ i ∈ Finset.range c, ζ ^ i • u i) = ∑ i ∈ Finset.range c, ζ ^ i • u i := by
  rw [map_sum, Finset.smul_sum]
  simp only [hf, smul_smul, ← pow_succ']
  have h1 := Finset.sum_range_succ' (fun i => ζ ^ i • u i) c
  rw [Finset.sum_range_succ, hζ, hu, pow_zero] at h1
  exact (add_right_cancel h1).symm
variable {P : Ideal AlgebraicIntegers₂} {p : ℕ}
lemma unit_form (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₂) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e ≠ 0 ∧ ∀ y ∈ N, y ≠ 0 → ∃ (k : ℤ) (A B : AlgebraicIntegers₂), A ∉ P ∧ B ∉ P ∧
      y ^ e / (p : Qb) ^ k * B = A := by
  have := nf N
  set v := placeUnderMaximalIdeal₂ N P
  have p0 : (p : N) ≠ 0 := by exact_mod_cast hp.ne_zero
  have vp : v.valuation N (p : N) ≠ 0 := by simpa using p0
  have lt : v.valuation N (p : N) < 1 := by
    have := (v.valuation_lt_one_iff_mem (K := N) (p : 𝓞 N)).2 ((nat_mem_under N P p).2 h)
    simpa using this
  have lt' : WithZero.log (v.valuation N (p : N)) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log vp]; simpa using lt
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 lt'.le)
  refine ⟨e, by omega, fun y hy y0 => ?_⟩
  let y' : N := ⟨y, hy⟩
  have vy : v.valuation N y' ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact fun a => y0 (congrArg Subtype.val a)
  set k := -WithZero.log (v.valuation N y') with hk
  have h1 : v.valuation N (y' ^ e / (p : N) ^ k) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, ← WithZero.exp_log vy, ← WithZero.exp_log vp,
      ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_sub, ← WithZero.exp_zero]
    congr 1
    simp only [nsmul_eq_mul, smul_eq_mul, ← he, hk]; ring
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := N) _ h1.le
  have hb : (b : 𝓞 N) ∉ v.asIdeal := b.2
  have ha : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := N), ← hab, map_mul, h1,
      (v.valuation_eq_one_iff_notMem (K := N)).2 hb, mul_one]
  refine ⟨k, algebraMap _ AlgebraicIntegers₂ a, algebraMap _ AlgebraicIntegers₂ (b : 𝓞 N), ha, hb, ?_⟩
  have := congrArg (fun x : N => (x : Qb)) hab
  push_cast at this
  exact this
end B
end InducedEmbeddings
end
section
open scoped NumberField Pointwise
open TB9 TC9 ClassFieldAuxiliary
namespace InducedEmbeddings
namespace B
variable {P : Ideal AlgebraicIntegers₂} {k : Fld}
theorem _root_.ComplementsTheory.InducedEmbeddings.largeEx : T.LargeEx := by
  intro l _ k P hk
  let b := Module.finBasis ℚ k
  let S : Set (LadicAlgebraicClosure l) := ⋃ i, (minpoly ℚ (b i)).rootSet (LadicAlgebraicClosure l)
  have : Finite S := Set.finite_iUnion fun i => Polynomial.rootSet_finite _ _
  refine ⟨IntermediateField.adjoin ℚ_[l] S, IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x, fun j _ a ha => ?_⟩
  let f : k →ₐ[ℚ] LadicAlgebraicClosure l := (j.comp k.val.toRingHom).toRatAlgHom
  change f ⟨a, ha⟩ ∈ _
  rw [← b.sum_repr ⟨a, ha⟩, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_rat_smul, Rat.smul_def]
  refine mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨i, ?_⟩))
  rw [Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
end B
end InducedEmbeddings
end
section
open scoped NumberField Pointwise
open TB9 TC9 ClassFieldAuxiliary
namespace InducedEmbeddings
namespace B
variable {P : Ideal AlgebraicIntegers₂} {k : Fld} {p : ℕ} [Fact p.Prime]
lemma norm_p : ‖(p : LadicAlgebraicClosure p)‖ < 1 := by
  have : (p : LadicAlgebraicClosure p) = ((p : ℚ_[p]) : LadicAlgebraicClosure p) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
lemma p_ne : (p : LadicAlgebraicClosure p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
lemma norm_int (j : Qb →+* LadicAlgebraicClosure p) (x : AlgebraicIntegers₂) : ‖j x‖ ≤ 1 := by
  have h : IsIntegral ℤ (j x) := map_isIntegral_int j x.2
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := LadicClosureIntegers p) (K := LadicAlgebraicClosure p)
    (IsIntegral.tower_top h)
  exact mem_ladicClosureIntegers_iff.1 (ha ▸ a.2)
lemma exists_j (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₂) ∈ P) : ∃ j : Qb →+* LadicAlgebraicClosure p, Induces j P := by
  let j₀ : Qb →ₐ[ℚ] LadicAlgebraicClosure p := IsAlgClosed.lift
  let j : Qb →+* LadicAlgebraicClosure p := j₀
  let P₀ : Ideal AlgebraicIntegers₂ :=
    { carrier := {x | ‖j x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact mul_lt_one_of_nonneg_of_lt_one_right (norm_int j c) (norm_nonneg _) hx }
  have m : ∀ x, x ∈ P₀ ↔ ‖j x‖ < 1 := fun _ => Iff.rfl
  have pr : P₀.IsPrime := ⟨by rw [Ne, Ideal.eq_top_iff_one, m]; simp, fun {a b} hab => by
    by_contra! c
    simp only [m, map_mul, norm_mul, not_lt] at hab c
    exact absurd hab (not_lt.2 (one_le_mul_of_one_le_of_one_le c.1 c.2))⟩
  have hp : (p : AlgebraicIntegers₂) ∈ P₀ := by rw [m]; simpa using norm_p
  have mx : P₀.IsMaximal := by
    refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) _ ?_
    refine (Ideal.IsPrime.comap _).isMaximal fun c => ?_
    have : (p : ℤ) ∈ P₀.comap (algebraMap ℤ AlgebraicIntegers₂) := by simpa using hp
    rw [c] at this
    exact (Fact.out : p.Prime).ne_zero (by simpa using this)
  obtain ⟨g, rfl⟩ := same_bot Fact.out mx hP hp h
  exact ⟨j.comp (g⁻¹ : G), fun x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, m]; rfl⟩
variable {j : Qb →+* LadicAlgebraicClosure p}
lemma norm_unit (hj : Induces j P) {x : AlgebraicIntegers₂} (hx : x ∉ P) : ‖j x‖ = 1 :=
  le_antisymm (norm_int j x) (not_lt.1 fun c => hx ((hj x).2 c))
lemma norm_dec (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₂) ∈ P) (hj : Induces j P) {g : G} (hg : g ∈ Dec P)
    (y : Qb) : ‖j (g y)‖ = ‖j y‖ := by
  by_cases y0 : y = 0
  · simp [y0]
  have := fd_adjoin y
  obtain ⟨e, e0, H⟩ := unit_form hP Fact.out h (IntermediateField.adjoin ℚ {y})
  obtain ⟨m, A, B, hA, hB, e1⟩ := H y (IntermediateField.mem_adjoin_simple_self ℚ y) y0
  have e2 := congrArg (fun x => ‖j (g x)‖) e1
  have e3 := congrArg (fun x => ‖j x‖) e1
  have a := norm_unit hj (mt (smul_mem_iff_of_Dec hg A).1 hA)
  have b := norm_unit hj (mt (smul_mem_iff_of_Dec hg B).1 hB)
  rw [coe_smul] at a b
  simp only [map_mul, map_div₀, map_pow, map_zpow₀, map_natCast, norm_mul, norm_div, norm_pow,
    norm_zpow, a, b, norm_unit hj hA, norm_unit hj hB, mul_one] at e2 e3
  have : ‖(p : LadicAlgebraicClosure p)‖ ^ m ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.2 p_ne)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) e0).1
    ((div_left_inj' this).1 (e2.trans e3.symm))
lemma norm_gal (g : LadicAlgebraicClosure p ≃ₐ[ℚ_[p]] LadicAlgebraicClosure p) (x : LadicAlgebraicClosure p) : ‖g x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv g x).symm
lemma mem_large (hj : Induces j P) {E : PadicCoefficientField₂ p} (hE : ∀ a ∈ k, j a ∈ E) {x : Qb}
    (hx : ∀ g ∈ loc k P, g x = x) : j x ∈ E := by
  have : IsGalois ℚ_[p] (LadicAlgebraicClosure p) := IsAlgClosure.isGalois _ _
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro γ hγ
  let _ := j.toAlgebra
  let g : G := (γ.restrictScalars ℚ).restrictNormal Qb
  have hg : ∀ x, j (g x) = γ (j x) := AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb
  rw [← hg, hx g ⟨mem_Dec_of fun y => by rw [hj, hj, coe_smul, hg, norm_gal],
    mem_Gal.2 fun a ha => j.injective (by
      rw [hg]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ _ (hE a ha))⟩]
lemma root_gap (j : Qb →+* LadicAlgebraicClosure p) {l : ℕ} (hl : 0 < l) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ μ : Qb, μ ^ l = 1 → ‖j μ - 1‖ < r → μ = 1 := by
  classical
  have hf : {z : Qb | z ^ l = 1 ∧ z ≠ 1}.Finite :=
    (Polynomial.nthRoots l (1 : Qb)).toFinset.finite_toSet.subset fun z hz => by
      simpa [Polynomial.mem_nthRoots hl] using hz.1
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (hf.image j).isClosed.isOpen_compl 1 (by
    rintro ⟨z, hz, e⟩; exact hz.2 (j.injective (by simpa using e)))
  refine ⟨min r 1, by positivity, min_le_right _ _, fun μ h1 h2 => by_contra fun c => ?_⟩
  exact hr (a := j μ) (by rw [mem_ball_iff_norm]; exact h2.trans_le (min_le_left _ _))
    ⟨μ, ⟨h1, c⟩, rfl⟩
lemma near_pow (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₂) ∈ P) (hj : Induces j P) {l : ℕ} (hl : 0 < l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Qb, ‖j w - 1‖ < δ →
      ∃ y : Qb, y ^ l = w ∧ ∀ g ∈ Dec P, g w = w → g y = y := by
  obtain ⟨r, r0, r1, hr⟩ := root_gap j hl
  refine ⟨r ^ l, by positivity, fun w hw => ?_⟩
  have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq w hl
  have e := congrArg (fun f => ‖j (Polynomial.eval 1 f)‖) (X_pow_sub_C_eq_prod hζ hl hy₀)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow,
    Polynomial.eval_prod, map_prod, norm_prod, map_sub, map_one] at e
  obtain ⟨i, hi⟩ : ∃ i, ‖1 - j (ζ ^ i * y₀)‖ < r := by
    by_contra! c
    have := Finset.prod_le_prod₀ (s := Finset.range l) (f := fun _ => r) (fun _ _ => r0.le)
      fun i _ => c i
    rw [← e, norm_sub_rev, Finset.prod_const, Finset.card_range] at this
    exact absurd hw (not_lt.2 this)
  have hy : (ζ ^ i * y₀) ^ l = w := by rw [mul_pow, pow_right_comm, hζ.pow_eq_one, hy₀]; simp
  generalize ζ ^ i * y₀ = y at hi hy
  refine ⟨y, hy, fun g hg hw' => ?_⟩
  have n1 : ‖j y‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : LadicAlgebraicClosure p)) (y := -(1 - j y))
      (by rw [norm_neg, norm_one]; exact (hi.trans_le r1).ne')
    rw [norm_neg, norm_one, max_eq_left (hi.trans_le r1).le] at this
    simpa using this
  have y0 : y ≠ 0 := by rintro rfl; simp at n1
  have w0 : w ≠ 0 := hy ▸ pow_ne_zero _ y0
  have h2 : ‖1 - j (g y)‖ < r := by
    have := norm_dec hP h hj hg (1 - y)
    simp only [map_sub, map_one] at this
    exact this ▸ hi
  have := hr (g y / y) (by rw [div_pow, ← map_pow, hy, hw', div_self w0]) (by
    have j0 : j y ≠ 0 := by simpa using y0
    rw [map_div₀, div_sub_one j0, norm_div, n1, div_one,
      show j (g y) - j y = (1 - j y) + -(1 - j (g y)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hi (by rwa [norm_neg])))
  exact (div_eq_one_iff_eq y0).1 this
end B
end InducedEmbeddings
end
section
open scoped NumberField Pointwise
open TB9 TC9 ClassFieldAuxiliary
namespace InducedEmbeddings
namespace B
variable {P : Ideal AlgebraicIntegers₂} {k : Fld}
lemma kummer_fin (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {l : ℕ} (hl : 0 < l)
    (hz : loc k P ≤ Gal (TC9.cyc l)) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ a : Qb,
      (∀ g ∈ loc k P, g (a ^ l) = a ^ l) → ∀ g ∈ loc k P, g ∈ Gal N → g a = a := by
  obtain ⟨p, hp, h⟩ := exists_prime_under P
  have := Fact.mk hp
  obtain ⟨j, hj⟩ := exists_j hP h
  obtain ⟨E, fE, hE⟩ := largeEx p k P hk
  obtain ⟨δ, δ0, hδ⟩ := near_pow hP h hj hl
  have p0 : 0 < ‖(p : LadicAlgebraicClosure p)‖ ^ l := pow_pos (norm_pos_iff.2 p_ne) l
  have p1 : ‖(p : LadicAlgebraicClosure p)‖ ^ l < 1 := pow_lt_one₀ (norm_nonneg _) norm_p hl.ne'
  let A : Set Qb := {x | (∀ g ∈ loc k P, g x = x) ∧ ‖(p : LadicAlgebraicClosure p)‖ ^ l ≤ ‖j x‖ ∧ ‖j x‖ ≤ 1}
  have tb : TotallyBounded (j '' A) := by
    have : FiniteDimensional ℚ_[p] E.toSubmodule := fE
    have := FiniteDimensional.proper ℚ_[p] E.toSubmodule
    refine ((isCompact_closedBall (0 : E.toSubmodule) 1).image
      continuous_subtype_val).totallyBounded.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨j x, mem_large hj (hE j hj) hx.1⟩, by simpa using hx.2.2, rfl⟩
  obtain ⟨t, ht, ft, hc⟩ := Metric.finite_approx_of_totallyBounded tb (δ * ‖(p : LadicAlgebraicClosure p)‖ ^ l)
    (by positivity)
  have fs : {b : Qb | j (b ^ l) ∈ t}.Finite := by
    classical
    refine ((ft.preimage j.injective.injOn).biUnion fun x _ =>
      (Polynomial.nthRoots l x).toFinset.finite_toSet).subset fun b hb => ?_
    exact Set.mem_biUnion (x := b ^ l) hb (by simp [Polynomial.mem_nthRoots hl])
  have := fs.to_subtype
  refine ⟨IntermediateField.adjoin ℚ {b : Qb | j (b ^ l) ∈ t},
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun a ha g hg hN => ?_⟩
  by_cases a0 : a = 0
  · simp [a0]
  have pq : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨m, m1, m2⟩ := exists_mem_Ioc_zpow (x := ‖j (a ^ l)‖) (y := (‖(p : LadicAlgebraicClosure p)‖ ^ l)⁻¹)
    (by simpa using pow_pos (norm_pos_iff.2 (by simpa using a0)) l) ((one_lt_inv₀ p0).2 p1)
  suffices H : g (a * p ^ (m + 1)) = a * p ^ (m + 1) by
    rw [map_mul, map_zpow₀, map_natCast] at H
    exact mul_right_cancel₀ (zpow_ne_zero _ pq) H
  have e : ‖j ((a * p ^ (m + 1)) ^ l)‖ = ‖j (a ^ l)‖ * (‖(p : LadicAlgebraicClosure p)‖ ^ l) ^ (m + 1) := by
    rw [mul_pow, map_mul, norm_mul, ← zpow_natCast (_ ^ _), ← zpow_mul, mul_comm (m + 1), zpow_mul]
    simp
  have hA : (a * p ^ (m + 1)) ^ l ∈ A := by
    refine ⟨fun g hg => by rw [mul_pow, map_mul, ha g hg]; simp, ?_, ?_⟩
    · rw [e]; rw [inv_zpow] at m1
      rw [zpow_add₀ p0.ne', zpow_one, ← mul_assoc]
      refine le_mul_of_one_le_left p0.le ?_
      have := zpow_pos p0 m
      exact ((inv_lt_iff_one_lt_mul₀ this).1 m1).le
    · rw [e]; rw [inv_zpow] at m2
      exact (mul_le_mul_of_nonneg_right m2 (zpow_pos p0 _).le).trans_eq
        (inv_mul_cancel₀ (zpow_pos p0 _).ne')
  generalize a * p ^ (m + 1) = c at hA
  obtain ⟨z, hz1, hz2⟩ := Set.mem_iUnion₂.1 (hc ⟨_, hA, rfl⟩)
  obtain ⟨x, hx, rfl⟩ := ht hz1
  have jx : 0 < ‖j x‖ := p0.trans_le hx.2.1
  have x0 : j x ≠ 0 := norm_pos_iff.1 jx
  obtain ⟨y, hy, hy'⟩ := hδ (c ^ l / x) (by
    rw [map_div₀, div_sub_one x0, norm_div, div_lt_iff₀ jx]
    exact (mem_ball_iff_norm.1 hz2).trans_le (by gcongr; exact hx.2.1))
  have x0' : x ≠ 0 := by simpa using x0
  by_cases y0 : y = 0
  · have : c = 0 := by
      rw [y0, zero_pow hl.ne', eq_comm, div_eq_zero_iff] at hy
      exact pow_eq_zero_iff hl.ne' |>.1 (hy.resolve_right x0')
    simp [this]
  have h1 : g y = y := hy' g hg.1 (by rw [map_div₀, hA.1 g hg, hx.1 g hg])
  have h2 : g (c / y) = c / y := mem_Gal.1 hN _ (IntermediateField.subset_adjoin _ _ (by
    have c0 : c ^ l ≠ 0 := fun c0 => pow_ne_zero l y0 (by rw [hy, c0, zero_div])
    show j _ ∈ t
    rw [div_pow, hy, div_div_cancel₀ c0]; exact hz1))
  rw [map_div₀, h1] at h2
  exact (div_left_inj' y0).1 h2
lemma index_fin (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {l : ℕ} (hl : l.Prime) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (U : Subgroup G) (s : G), IsClosed (U : Set G) →
      U ≤ loc k P → s ∈ loc k P → s ^ l ∈ U → (∀ u ∈ U, s⁻¹ * u * s ∈ U) →
      (∀ g ∈ loc k P, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) → loc k P ≤ Gal (TC9.cyc l) →
      ∀ g ∈ loc k P, g ∈ Gal N → g ∈ U := by
  by_cases hz : loc k P ≤ Gal (TC9.cyc l)
  swap
  · exact ⟨k, hk, fun _ _ _ _ _ _ _ _ h => absurd h hz⟩
  obtain ⟨N, fN, hN⟩ := kummer_fin hk hP hl.pos hz
  refine ⟨N, fN, fun U s c hU hs hsl hn hg _ g g1 g2 => ?_⟩
  by_cases sU : s ∈ U
  · obtain ⟨i, u, hu, rfl⟩ := hg g g1; exact mul_mem (pow_mem sU _) hu
  have e := InfiniteGalois.fixingSubgroup_fixedField (k := ℚ) (K := Qb) ⟨U, c⟩
  obtain ⟨y, y1, y2⟩ : ∃ y, (∀ u ∈ U, u y = y) ∧ s y ≠ y := by
    by_contra! H
    exact sU (e.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
      H y ((IntermediateField.mem_fixedField_iff _ _).1 hy)))
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have fz : ∀ g ∈ loc k P, ∀ z : Qb, z ^ l = 1 → g z = z := fun g hg => mem_Gal_cyc.1 (hz hg)
  have fu : ∀ i, ∀ u ∈ U, u ((s ^ i) y) = (s ^ i) y := fun i => by
    induction i with
    | zero => simpa using y1
    | succ i ih =>
      intro u hu
      have := congrArg s (ih _ (hn u hu))
      simpa [pow_succ', AlgEquiv.mul_apply] using this
  let R : ℕ → Qb := fun j => ∑ i ∈ Finset.range l, (ζ ^ j) ^ i • (s ^ i) y
  have z1 : ∀ j : ℕ, (ζ ^ j) ^ l = 1 := fun j => by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have eig : ∀ j, ζ ^ j * s (R j) = R j := fun j =>
    resolv_eig (K := Qb) (fun i => (s ^ i) y) (s : Qb →+* Qb).toAddMonoidHom (z1 j)
      (by simpa using y1 _ hsl) fun i => by
        simp [pow_succ', AlgEquiv.mul_apply, fz s hs ζ hζ.pow_eq_one]
  have fR : ∀ j, ∀ u ∈ U, u (R j) = R j := fun j u hu => by
    simp only [R, map_sum, smul_eq_mul, map_mul, map_pow, fu _ u hu, fz u (hU hu) ζ hζ.pow_eq_one]
  obtain ⟨j, j1, j0, hj⟩ : ∃ j < l, j ≠ 0 ∧ R j ≠ 0 := by
    by_contra! H
    have h1 := resolv_sum (K := Qb) (fun i => (s ^ i) y) hζ hl.pos
    rw [Finset.sum_eq_single 0 (fun j hj j0 => H j (Finset.mem_range.1 hj) j0)
      (by simp [hl.ne_zero])] at h1
    have h2 := eig 0
    change R 0 = _ at h1
    rw [h1] at h2
    exact y2 (by simpa [hl.ne_zero] using h2)
  have pw : ∀ i : ℕ, (ζ ^ j) ^ i * (s ^ i) (R j) = R j := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := congrArg s ih
      rw [map_mul, map_pow, fz s hs _ (z1 j)] at this
      rw [pow_succ', pow_succ' s, AlgEquiv.mul_apply, mul_assoc, this, eig]
  have h3 := hN (R j) (fun g hg' => by
    obtain ⟨i, u, hu, rfl⟩ := hg g hg'
    have := congrArg (· ^ l) (pw i)
    simp only [mul_pow, pow_right_comm _ i l, z1, one_pow, one_mul] at this
    rw [map_pow, AlgEquiv.mul_apply, fR j u hu, this]) g g1 g2
  obtain ⟨i, u, hu, rfl⟩ := hg g g1
  have h4 := pw i
  rw [AlgEquiv.mul_apply, fR j u hu] at h3
  rw [h3, mul_eq_right₀ hj, ← pow_mul] at h4
  obtain ⟨m, rfl⟩ := ((Nat.Prime.dvd_mul hl).1 (hζ.dvd_of_pow_eq_one _ h4)).resolve_left
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero j0) j1)
  rw [pow_mul]; exact mul_mem (pow_mem hsl _) hu
end B
end InducedEmbeddings
end
section
open scoped NumberField Pointwise
open TB9 TC9 ClassFieldAuxiliary
namespace InducedEmbeddings
namespace B
variable {P : Ideal AlgebraicIntegers₂} {k : Fld}
lemma closed_of_open {S : Set G} {H : Subgroup G} (hH : IsClosed (H : Set G)) (hS : S ⊆ H)
    (N : G → Fld) (hN : ∀ g, FiniteDimensional ℚ (N g))
    (h : ∀ g ∈ H, ∀ u ∈ H, u ∈ Gal (N g) → g * u ∈ S → g ∈ S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  by_cases gH : g ∈ H
  · have := hN g
    have o := (isOpen_Gal (N g)).preimage (continuous_const_mul g⁻¹)
    refine Filter.mem_of_superset (o.mem_nhds (by simp)) fun a ha hq =>
      hg (h g gH (g⁻¹ * a) (mul_mem (inv_mem gH) (hS hq)) ha (by simpa using hq))
  · exact Filter.mem_of_superset (hH.isOpen_compl.mem_nhds gH) fun a ha hq => ha (hS hq)
lemma closed_loc (k : Fld) (P : Ideal AlgebraicIntegers₂) : IsClosed (loc k P : Set G) := by
  refine IsClosed.inter ?_ (isClosed_Gal k)
  have : (Dec P : Set G) = ⋂ x : AlgebraicIntegers₂, {g : G | g • x ∈ P ↔ x ∈ P} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => smul_mem_iff_of_Dec h, mem_Dec_of⟩
  change IsClosed (Dec P : Set G)
  rw [this]
  refine isClosed_iInter fun x => closed_of_open (H := ⊤) (by simp) (by simp)
    (fun _ => IntermediateField.adjoin ℚ {(x : Qb)}) (fun _ => fd_adjoin _) fun g _ u _ hu h => ?_
  have : u • x = x := NumberField.RingOfIntegers.ext (mem_Gal_adjoin.1 hu)
  simpa [mul_smul, this] using h
end B
end InducedEmbeddings
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AdelicNorms
namespace AdeleRingInstances
open AdelicPlaces Red
open AdelicSymplecticBasics (Pl LocalCompletion₂ toV)
variable {K : Type} [Field K] [NumberField K]
abbrev ArchimedeanProduct (K : Type) [Field K] := (AdelicPlaces.RealPlaceSubtype K → ℝ) × (ComplexPlace₂ K → ℂ)
theorem nonempty_realPlace_or_complexPlace (K : Type) [Field K] [NumberField K] : Nonempty (AdelicPlaces.RealPlaceSubtype K) ∨ Nonempty (ComplexPlace₂ K) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  exact w.isReal_or_isComplex.imp (fun h => ⟨⟨w, h⟩⟩) fun h => ⟨⟨w, h⟩⟩
local instance normOneClass_archimedeanRing : NormOneClass (ArchimedeanProduct K) := ⟨by
  have a : ‖(1 : AdelicPlaces.RealPlaceSubtype K → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
  have b : ‖(1 : ComplexPlace₂ K → ℂ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
  rw [Prod.norm_def, Prod.fst_one, Prod.snd_one]
  rcases nonempty_realPlace_or_complexPlace K with h | h
  · rw [norm_one, max_eq_left b]
  · rw [norm_one (α := ComplexPlace₂ K → ℂ), max_eq_right a]⟩
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.AdelicNorms.AdeleRingInstances.normOneClass_archimedeanRing
local instance nontrivial_archimedeanRing : Nontrivial (ArchimedeanProduct K) := NormOneClass.nontrivial
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.AdelicNorms.AdeleRingInstances.nontrivial_archimedeanRing
abbrev ExplicitAdeleRing (K : Type) [Field K] [NumberField K] := ArchimedeanProduct K × FiniteAdeles₂ K
variable (K) in
def φK : K →+* ExplicitAdeleRing K := ((RingHom.pi reE).prod (RingHom.pi coE)).prod (algebraMap K (FiniteAdeles₂ K))
def eC (w : ComplexPlace₂ K) : ExplicitAdeleRing K →+* ℂ := (Pi.evalRingHom _ w).comp ((RingHom.snd _ _).comp (RingHom.fst _ _))
end AdeleRingInstances
end AdelicNorms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicConjugation
open AdelicSymplecticBasics (Pl LocalCompletion₂ toV)
open TA
open AdelicNorms.AdeleRingInstances (ExplicitAdeleRing ArchimedeanProduct φK eC)
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
def cA : TC9.AdConj E := Classical.choice (TC9.adConjExists E)
local instance starRing_finiteAdeles : StarRing (AdelicPlaces.FiniteAdeles₂ E) where
  star := (cA E).c
  star_involutive := (cA E).invol
  star_mul x y := (map_mul _ x y).trans (mul_comm _ _)
  star_add := map_add _
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.AdelicConjugation.starRing_finiteAdeles
variable {E}
abbrev conjugatePlace₃ (w : Pl E) : Pl E := TC9.cPl E w
local instance invertible_two_adeles : Invertible (2 : ExplicitAdeleRing E) := by
  rw [← map_ofNat (φK E) 2]; exact (invertibleOfNonzero two_ne_zero).map _
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.AdelicConjugation.invertible_two_adeles
end AdelicConjugation
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace SchemeEtaleSite
abbrev SmallScheme : Type 1 := Scheme.{0}
attribute [scoped instance 2000] CategoryTheory.Abelian.toPreadditive
attribute [scoped instance 2000] CategoryTheory.Preadditive.preadditiveHasZeroMorphisms
variable {X Y Z : SmallScheme}
lemma e_comp_left {U V W : X.Etale} (a : U ⟶ V) (b : V ⟶ W) : (a ≫ b).left = a.left ≫ b.left := rfl
scoped[ComplementsTheory] attribute [simp] ComplementsTheory.SchemeEtaleSite.e_comp_left
lemma e_id_left (U : X.Etale) : (𝟙 U : U ⟶ U).left = 𝟙 U.left := rfl
scoped[ComplementsTheory] attribute [simp] ComplementsTheory.SchemeEtaleSite.e_id_left
local instance hasFiniteLimits_smallEtale (X : SmallScheme) : HasFiniteLimits X.Etale := inferInstance
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.SchemeEtaleSite.hasFiniteLimits_smallEtale
end SchemeEtaleSite
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace SchemeEtaleSite
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme}
class SH (A : Type) [CommRing A] : Prop extends HenselianLocalRing A where
  sep : IsSepClosed (IsLocalRing.ResidueField A)
end SchemeEtaleSite
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace SchemeEtaleSite
local instance sh_of_sepClosed (K : Type) [Field K] [IsSepClosed K] : SH K where
  sep := by
    have : Algebra.IsIntegral K (IsLocalRing.ResidueField K) :=
      Algebra.IsIntegral.of_surjective (Algebra.ofId K _) IsLocalRing.residue_surjective
    exact Algebra.IsAlgebraic.isSepClosed (F := K)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.SchemeEtaleSite.sh_of_sepClosed
local instance sh_sepClosed (A : Type) [CommRing A] [SH A] : IsSepClosed (IsLocalRing.ResidueField A) := SH.sep
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.SchemeEtaleSite.sh_sepClosed
end SchemeEtaleSite
end
end
section
open CategoryTheory AlgebraicGeometry TB9 TC9 AuxiliaryResultsFirst NumberField IsDedekindDomain AuxiliaryResultsSecond
namespace NumberFieldInstance
namespace Z
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local instance nf (k : Fld) [FiniteDimensional ℚ k] : NumberField k := {}
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.NumberFieldInstance.Z.nf
end
end Z
end NumberFieldInstance
end
end ComplementsTheory
